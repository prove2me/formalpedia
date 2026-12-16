-- Prove2me | Definitions.hex_50.hex_5b.Def_OAIQ844VE183
-- name    : OAIQ844VE183
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:06:02.200703+00:00
-- url     : https://prove2.me/theorems/505bce00-6d87-545d-8b54-b824dde45249
-- title:
--   Definitions bundle OAIQ844VE183 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 50 declarations of OpenAI's Lean: 11 definitions, 2 instances and 37 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_5525_1_31`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_5525_1_36`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_5525_1_43`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_5525_1_52`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_5525_1_59`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_5525_1_64`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_5525_1_66`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_5525_1_74`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_5525_1_83`, `OAI.NumberTheory.EffectiveVojta.Transfer.Rational.fullBoundIntegral`, `OAI.NumberTheory.EffectiveVojta.Transfer.rationalLogJacobianBound`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ObstructionOfNetworks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ObstructionOfNetworks.lean), [`EffectiveVojta_Transfer_IntegralGainBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/IntegralGainBound.lean), [`EffectiveVojta_Transfer_RationalJacobianBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/RationalJacobianBound.lean), [`Transcendence_Geo_Cx_Tower`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Geo/Cx/Tower.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE142`, `OAIQ844VE161`, `OAIQ844VE163` and `OAIQ844VE164` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE200` and `OAIQ844VE363`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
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
import Mathlib.Algebra.Ring.NegOnePow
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
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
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
import Definitions.hex_77.hex_bb.Def_OAIQ844VE142
import Definitions.hex_02.hex_43.Def_OAIQ844VE161
import Definitions.hex_86.hex_50.Def_OAIQ844VE163
import Definitions.hex_93.hex_9d.Def_OAIQ844VE164

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ObstructionOfNetworks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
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

section

variable {W : PacketSys (G P.s ℤ)} {z : Fin P.σ.N → Fin P.σ.n → ℤ} (net : Network P T W z)

theorem ec91635_5525_1_16 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec91635_5525_1_3 P))) (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec91635_5525_1_3 P)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Nat.cast.{0} Real Real.instNatCast (ec91635_5525_1_3 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec91635_5525_1_3 P)

theorem ec91635_5525_1_23 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec91635_5525_1_3 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_5525_1_16 P).1

theorem ec91635_5525_1_25 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv.{0} Real Real.instInv (ec91635_5525_1_11 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_11 P)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_11 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec91635_5525_1_11 P))) (And (@LT.lt.{0} Real Real.instLT (ec91635_5525_1_11 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec91635_5525_1_11 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_11 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec91635_5525_1_11 P))) (@LE.le.{0} Real Real.instLE (ec91635_5525_1_11 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec91635_5525_1_11 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec91635_5525_1_11 P)

@[reducible] noncomputable def ec91635_5525_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_27

@[reducible] noncomputable def ec91635_5525_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_27

@[reducible] noncomputable def ec91635_5525_1_43 :
    Nat :=
  ec91635_5525_1_36 (nat_lit 1)

theorem ec91635_5525_1_51 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_35 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec91635_5525_1_35 P))) (And (@LT.lt.{0} Real Real.instLT (ec91635_5525_1_35 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec91635_5525_1_35 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_35 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec91635_5525_1_35 P))) (@LE.le.{0} Real Real.instLE (ec91635_5525_1_35 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec91635_5525_1_35 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec91635_5525_1_35 P)).2

@[reducible] noncomputable def ec91635_5525_1_52 :
    Nat :=
  ec91635_5525_1_31 ec91635_5525_1_7

@[reducible] noncomputable def ec91635_5525_1_59 :
    Nat :=
  ec91635_5525_1_36 ec91635_5525_1_7

theorem ec91635_5525_1_61 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_5525_1_58 P) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_58 P) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec91635_5525_1_58 P)

@[reducible] noncomputable def ec91635_5525_1_64 :
    Nat :=
  Nat.add (nat_lit 0) ec91635_5525_1_59

@[reducible] noncomputable def ec91635_5525_1_66 :
    Nat :=
  Nat.mul (nat_lit 4) ec91635_5525_1_52

@[reducible] noncomputable def ec91635_5525_1_74 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec91635_5525_1_64

theorem ec91635_5525_1_75 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec91635_5525_1_35 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_5525_1_51 P).2.2.1 (ec91635_5525_1_23 P)

@[reducible] noncomputable def ec91635_5525_1_83 :
    Nat :=
  Nat.add ec91635_5525_1_66 ec91635_5525_1_43

theorem ec91635_5525_1_122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec91635_5525_1_87 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec91635_5525_1_34 P))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91635_5525_1_87 P) (ec91635_5525_1_34 P) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91635_5525_1_38 (ec91635_5525_1_34 P) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

theorem ec91635_5525_1_148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_5525_1_146 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_5525_1_146 P))) (ec91635_5525_1_146 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_5525_1_146 P)

theorem ec91635_5525_1_154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_5525_1_146 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_5525_1_148 P).1

theorem ec91635_5525_1_169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_130 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_130 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_130 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_130 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_130 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_130 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_71 P T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_130 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_71 P T))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T)).2.2.2.2.2

theorem ec91635_5525_1_183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_151 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_151 P) → @LT.lt.{0} Real Real.instLT (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91635_5525_1_151 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91635_5525_1_151 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_151 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_151 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_151 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_151 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_151 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_151 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_151 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_71 P T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_151 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_71 P T)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)

theorem ec91635_5525_1_186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_151 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_151 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_151 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_151 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_151 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_151 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_151 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_71 P T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_151 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_71 P T)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ (ec91635_5525_1_183 P T).2.2.2.2

theorem ec91635_5525_1_204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_192 P T) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_58 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_192 P T) → @LT.lt.{0} Real Real.instLT (ec91635_5525_1_58 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91635_5525_1_192 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_58 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91635_5525_1_192 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec91635_5525_1_58 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_192 P T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_58 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_192 P T) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_58 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_192 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_58 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_192 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_58 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_192 P T) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_192 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_58 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_58 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_192 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_58 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_192 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_58 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)

theorem ec91635_5525_1_205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_82 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_175 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_175 P T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_175 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_82 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_175 P T) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_175 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_82 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_175 P T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_82 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_175 P T))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T)).2.2.2.2.2

theorem ec91635_5525_1_208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_192 P T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_58 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_192 P T) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_58 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_192 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_58 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_192 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_58 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_192 P T) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_192 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_58 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_58 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_192 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_58 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_192 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_58 P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ (ec91635_5525_1_204 P T).2.2.2.2

theorem ec91635_5525_1_246 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_245 P T) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_245 P T) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec91635_5525_1_245 P T)

theorem ec91635_5525_1_260 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_210 P T) ec91635_5525_1_95) (ec91635_5525_1_210 P T) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec91635_5525_1_210 P T) ec91635_5525_1_95 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec91635_5525_1_88 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))

theorem ec91635_5525_1_310 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_27 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T)

theorem ec91635_5525_1_311 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T) ec91635_5525_1_27 (ec91635_5525_1_309 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T)

theorem ec91635_5525_1_313 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_27 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T)

theorem ec91635_5525_1_346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T) ec91635_5525_1_7 (ec91635_5525_1_243 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T) ec91635_5525_1_7 (ec91635_5525_1_255 P T) (ec91635_5525_1_243 P T) (ec91635_5525_1_311 P T)

theorem ec91635_5525_1_379 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91635_5525_1_377 P T)

theorem ec91635_5525_1_382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91635_5525_1_377 P T)

theorem ec91635_5525_1_386 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91635_5525_1_377 P T)

theorem ec91635_5525_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_27 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_313 P T

theorem ec91635_5525_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_192 P T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_58 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_192 P T) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_58 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_192 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_58 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_192 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_58 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_192 P T) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_192 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_58 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_58 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_192 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_58 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_192 P T) (ec91635_5525_1_58 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_192 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_58 P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_208 P T

theorem ec91635_5525_1_640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_245 P T) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_245 P T) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_246 P T

theorem ec91635_5525_1_647 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T) ec91635_5525_1_7 (ec91635_5525_1_243 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_346 P T

theorem ec91635_5525_1_648 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T) ec91635_5525_1_27 (ec91635_5525_1_309 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_311 P T

theorem ec91635_5525_1_649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_27 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_310 P T

theorem ec91635_5525_1_651 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_82 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_175 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_175 P T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_175 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_82 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_82 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_175 P T) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_175 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_82 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_175 P T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_82 P) (ec91635_5525_1_175 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_82 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_175 P T))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_205 P T

theorem ec91635_5525_1_654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_210 P T) ec91635_5525_1_95) (ec91635_5525_1_210 P T) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_260 P T

theorem ec91635_5525_1_658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_151 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_151 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_151 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_151 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_151 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_151 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_151 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_71 P T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_151 P) (ec91635_5525_1_71 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_151 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_71 P T)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_186 P T

theorem ec91635_5525_1_659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_130 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_130 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_130 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_130 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_130 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_71 P T) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_71 P T) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_130 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_71 P T)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_130 P) (ec91635_5525_1_71 P T))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_130 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_71 P T))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_169 P T

theorem ec91635_5525_1_660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), Not (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T)) → @LT.lt.{0} Real Real.instLT (ec91635_5525_1_212 P T) (ec91635_5525_1_254 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T) h

theorem ec91635_5525_1_661 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), Not (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_5525_1_644 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_5525_1_643 P T) (ec91635_5525_1_644 P T) ((ec91635_5525_1_639 P T).1 ((ec91635_5525_1_658 P T).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_5525_1_151 P) (ec91635_5525_1_154 P)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91635_5525_1_19 T) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules T).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (ec91635_5525_1_45 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_5525_1_45 P)).1 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H_lo P))))) (ec91635_5525_1_75 P)) (ec91635_5525_1_660 P T h)

theorem ec91635_5525_1_662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), Not (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_5525_1_641 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (h : Not (@LE.le.{0} Real Real.instLE (ec91635_5525_1_254 P T) (ec91635_5525_1_212 P T))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec91635_5525_1_641 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91635_5525_1_641 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec91635_5525_1_656 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91635_5525_1_58 P) (ec91635_5525_1_641 P T)).2.2.2.2.2.1 (ec91635_5525_1_75 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec91635_5525_1_27 (ec91635_5525_1_309 P T) (Nat.add ec91635_5525_1_74 ec91635_5525_1_83) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_5525_1_656 P T) (nat_lit 0) (ec91635_5525_1_31 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91635_5525_1_642 P T)) (ec91635_5525_1_636 P T (nat_lit 1) (ec91635_5525_1_656 P T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec91635_5525_1_647 P T)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91635_5525_1_642 P T) ec91635_5525_1_74 ec91635_5525_1_83 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91635_5525_1_642 P T) ec91635_5525_1_64 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91635_5525_1_642 P T) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_5525_1_644 P T) (nat_lit 0) ec91635_5525_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91635_5525_1_642 P T)) (ec91635_5525_1_649 P T ec91635_5525_1_7 (ec91635_5525_1_644 P T) (ec91635_5525_1_653 P T) (ec91635_5525_1_648 P T)) (ec91635_5525_1_661 P T h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91635_5525_1_642 P T) (ec91635_5525_1_655 P T) (ec91635_5525_1_656 P T) ec91635_5525_1_66 ec91635_5525_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91635_5525_1_642 P T) (ec91635_5525_1_644 P T) ec91635_5525_1_52 (nat_lit 4) (ec91635_5525_1_636 P T ec91635_5525_1_7 (ec91635_5525_1_644 P T) (ec91635_5525_1_653 P T) (ec91635_5525_1_648 P T))) (ec91635_5525_1_649 P T (nat_lit 1) (ec91635_5525_1_656 P T) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec91635_5525_1_647 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec91635_5525_1_58 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec91635_5525_1_652 P T)) (ec91635_5525_1_641 P T) (ec91635_5525_1_655 P T) (ec91635_5525_1_656 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec91635_5525_1_58 P) (nat_lit 4) (ec91635_5525_1_652 P T) (ec91635_5525_1_644 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec91635_5525_1_78 P (ec91635_5525_1_652 P T)) (ec91635_5525_1_644 P T) (ec91635_5525_1_637 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec91635_5525_1_58 P) (ec91635_5525_1_652 P T) (ec91635_5525_1_97 P) (ec91635_5525_1_646 P T) (ec91635_5525_1_637 P T) (ec91635_5525_1_61 P) (ec91635_5525_1_640 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec91635_5525_1_58 P) ec91635_5525_1_38 (ec91635_5525_1_646 P T) (ec91635_5525_1_646 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec91635_5525_1_646 P T)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec91635_5525_1_652 P T) (ec91635_5525_1_58 P) (ec91635_5525_1_646 P T) (ec91635_5525_1_97 P) (ec91635_5525_1_637 P T) (ec91635_5525_1_640 P T) (ec91635_5525_1_61 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec91635_5525_1_58 P) (ec91635_5525_1_646 P T) ec91635_5525_1_38 (ec91635_5525_1_646 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec91635_5525_1_646 P T)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec91635_5525_1_656 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91635_5525_1_652 P T) (ec91635_5525_1_641 P T) Bool.false (nat_lit 1) (nat_lit 3) (ec91635_5525_1_654 P T)))))))

open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

end

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_IntegralGainBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def fullBoundIntegral (hg : Jacobian.IntegerJacobianBound) : Event (fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory .rat] [AuxiliaryLaws M] {H : M.R} (h : Unlimited H), FullBound h True) := by
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3 ec_h4 ec_h5 ec_h6 ec_h7 ec_h8 ec_h9; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat C)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst] {H : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M} (h : @OAI.NumberTheory.EffectiveVojta.Unlimited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLT) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instNatCast) H), @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullBound C M inst inst_1 H h True) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.packing C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat C))
  (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec C)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat C) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst] {H : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M} (h : @OAI.NumberTheory.EffectiveVojta.Unlimited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLT) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instNatCast) H), @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullBound C M inst inst_1 H h True) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.packing C (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec C))
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec C) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat C) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst] {H : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M} (h : @OAI.NumberTheory.EffectiveVojta.Unlimited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLT) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instNatCast) H), @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullBound C M inst inst_1 H h True) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.packing C (@OAI.NumberTheory.EffectiveVojta.Fam.rat C))
      (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullLaws C M inst) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec C) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat C) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst] {H : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M} (h : @OAI.NumberTheory.EffectiveVojta.Unlimited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLT) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instNatCast) H), @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullBound C M inst inst_1 H h True) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.fullLaws C)
        (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.TowerLaws C M) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullLaws C M inst) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec C) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat C) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst] {H : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M} (h : @OAI.NumberTheory.EffectiveVojta.Unlimited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLT) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instNatCast) H), @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullBound C M inst inst_1 H h True) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.towerLaws C)
          (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws C M) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.TowerLaws C M → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullLaws C M inst) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec C) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat C) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst] {H : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M} (h : @OAI.NumberTheory.EffectiveVojta.Unlimited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLT) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instNatCast) H), @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullBound C M inst inst_1 H h True) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.detLaws C)
            (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules C M) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws C M → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.TowerLaws C M → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullLaws C M inst) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec C) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat C) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst] {H : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M} (h : @OAI.NumberTheory.EffectiveVojta.Unlimited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLT) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instNatCast) H), @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullBound C M inst inst_1 H h True) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.rules C)
              (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Estimate C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.T C M)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules C M → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws C M → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.TowerLaws C M → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullLaws C M inst) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec C) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat C) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst] {H : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M} (h : @OAI.NumberTheory.EffectiveVojta.Unlimited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLT) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instNatCast) H), @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullBound C M inst inst_1 H h True) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.estimate C fun {I A : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Nonempty I] [inst_3 : Fintype A] [inst_4 : Nonempty A] ↦ @hg I A inst inst_1 inst_2 inst_3 inst_4)
                (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Estimate C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.T C M) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules C M → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws C M → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.TowerLaws C M → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullLaws C M inst) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec C) → @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat C) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst] {H : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M} (h : @OAI.NumberTheory.EffectiveVojta.Unlimited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLT) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instNatCast) H), @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullBound C M inst inst_1 H h True) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) (he : @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Estimate C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.T C M)) (hr : @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Rules C M) (hd : @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.DetLaws C M) (ht : @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.TowerLaws C M) (hf : ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullLaws C M inst) (hp₁ : @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C)) (hp₂ : @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.vec C)) (hp₃ : @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Packing C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.mat C)) [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [inst_2 : @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst] {H : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M} (h : @OAI.NumberTheory.EffectiveVojta.Unlimited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLT) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instNatCast) H) {I A : Type} [inst_3 : Fintype I] [inst_4 : DecidableEq I] [inst_5 : Fintype A] ↦
                  have this := @hf inst;
                  fun (P : @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Menu C M inst inst_1 H h I A inst_3 inst_4) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.fullBound_integral C M inst inst_1 H inst_2 hr hd ht this hp₁ hp₂ hp₃ he h I A inst_3 inst_4 inst_5 P))))))))))

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_RationalJacobianBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- The rational logarithmic Jacobian bound, as a model event,
from the effective integer estimate. -/
def rationalLogJacobianBound (hg : Jacobian.IntegerJacobianBound) :
    Event (fun M : ManySortedModel C => ∀ [M.Basic] [M.NumberFieldTheory .rat], RationalLogJacobianBound M) := by
  exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] {x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M}, @OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (fun (c : C) ↦ Real.instIntCast) x) → @Exists Int fun (z : Int) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) x (@Int.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@AddGroupWithOne.toIntCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@CommRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ C M inst)))) z)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_1) (OAI.NumberTheory.EffectiveVojta.ManySortedModel.exists_intCast_of_limited C)
  (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] (r : Real), @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq Real (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] {x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M}, @OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (fun (c : C) ↦ Real.instIntCast) x) → @Exists Int fun (z : Int) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) x (@Int.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@AddGroupWithOne.toIntCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@CommRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ C M inst)))) z)) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_1) (OAI.NumberTheory.EffectiveVojta.ManySortedModel.exists_st C)
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] (r : Real), @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq Real (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] {x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M}, @OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (fun (c : C) ↦ Real.instIntCast) x) → @Exists Int fun (z : Int) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) x (@Int.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@AddGroupWithOne.toIntCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@CommRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ C M inst)))) z)) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_1) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.auxiliaryLaws C)
      (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst] {H : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M} (h : @OAI.NumberTheory.EffectiveVojta.Unlimited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLT) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instNatCast) H), @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullBound C M inst inst_1 H h True) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] (r : Real), @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq Real (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] {x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M}, @OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (fun (c : C) ↦ Real.instIntCast) x) → @Exists Int fun (z : Int) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) x (@Int.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@AddGroupWithOne.toIntCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@CommRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ C M inst)))) z)) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_1) (@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.fullBoundIntegral C fun {I A : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Nonempty I] [inst_3 : Fintype A] [inst_4 : Nonempty A] ↦ @hg I A inst inst_1 inst_2 inst_3 inst_4)
        (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst] {H : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M} (h : @OAI.NumberTheory.EffectiveVojta.Unlimited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLT) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instNatCast) H), @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullBound C M inst inst_1 H h True) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] (r : Real), @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq Real (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] {x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M}, @OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (fun (c : C) ↦ Real.instIntCast) x) → @Exists Int fun (z : Int) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) x (@Int.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@AddGroupWithOne.toIntCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@CommRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ C M inst)))) z)) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField], @OAI.NumberTheory.EffectiveVojta.Transfer.RationalLogJacobianBound C M inst inst_1) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) (hb : ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] [@OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst] {H : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M} (h : @OAI.NumberTheory.EffectiveVojta.Unlimited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLT) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instNatCast) H), @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.FullBound C M inst inst_1 H h True) (ha : ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M], @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.AuxiliaryLaws C M inst) (hr : ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] (r : Real), @Exists (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) fun (x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) (@Eq Real (@OAI.NumberTheory.EffectiveVojta.st (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) x) r)) (hz : ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] {x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M}, @OAI.NumberTheory.EffectiveVojta.Limited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR C M inst) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ofInt C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) (fun (c : C) ↦ Real.instIntCast) x) → @Exists Int fun (z : Int) ↦ @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) x (@Int.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@AddGroupWithOne.toIntCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@CommRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ C M inst)))) z)) [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat C) (fun (c : C) ↦ Rat.instField) fun (c : C) ↦ Rat.numberField] ↦
          have this :=
            let __AuxiliaryLaws := @ha inst;
            @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.Finishing.mk C M inst __AuxiliaryLaws (@hr inst) fun {x : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z C M} ↦ @hz inst x;
          @OAI.NumberTheory.EffectiveVojta.Transfer.Rational.of_integral C M inst inst_1 this fun {H : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M} (h : @OAI.NumberTheory.EffectiveVojta.Unlimited (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLTTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instLT) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy C M (@OAI.NumberTheory.EffectiveVojta.Fam.real C) fun (c : C) ↦ Real.instNatCast) H) {I A : Type} [inst_2 : Fintype I] [inst_3 : DecidableEq I] [inst_4 : Fintype A] ↦ @hb inst inst_1 (@ha inst) H h I A inst_2 inst_3 inst_4)))))

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Tower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal towers and product totalization

`Tower X`: horizontal differential on `X : ℕ → Cx`.
`T.tot`: product total with differential `d_horiz + sign p * d_vert`.
* `X p`, `T.d p`: columns and horizontal differential
* `Tower.eval p`: component at p (vertical degree i-p)
* `Tower.Hom.tot` functoriality; scalar with `[∀ p, (X p).Scalar R] [T.IsLinear R]`
* `T.π` edge projection, `T.aug` from augmentation of row

See `TowerExact` for vanishing, edge sequences, quasi-isomorphisms.
-/

section
noncomputable section

universe u v w

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

namespace Tower

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}} {Z₁ : ℕ → Cx.{w}}
  {T : Tower X} {U : Tower Y} {V : Tower Z₁}
  {i j k : ℤ} {p q : ℕ} {R S : Type*} [Ring R] [Ring S]

/-! ## Total -/

instance smulCommTot [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (X p).Scalar S] [T.IsLinear S]
    [∀ p, SMulCommClass R S ((X p).E (vdeg i p))] :
    SMulCommClass R S (T.tot.E i) := (inferInstance : SMulCommClass R S (T.Entries i))

instance isScalarTowerTot [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (X p).Scalar S] [T.IsLinear S] [SMul R S]
    [∀ p, IsScalarTower R S ((X p).E (vdeg i p))] :
    IsScalarTower R S (T.tot.E i) := (inferInstance : IsScalarTower R S (T.Entries i))

/-! ## Mapping -/

/-! ## Edge -/

/-! ## Fiber -/

end Tower
end OAI.NumberTheory.Transcendence.Cx
end
end
end


