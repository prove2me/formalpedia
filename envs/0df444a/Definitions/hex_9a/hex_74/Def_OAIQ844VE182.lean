-- Prove2me | Definitions.hex_9a.hex_74.Def_OAIQ844VE182
-- name    : OAIQ844VE182
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:05:47.025834+00:00
-- url     : https://prove2.me/theorems/9a745639-6d06-5d78-9990-b1886cccbb24
-- title:
--   Definitions bundle OAIQ844VE182 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 726 declarations of OpenAI's Lean: 333 definitions and 393 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1005`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1006`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1012`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1013`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1018`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1019`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1026`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1032`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1033`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1036`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1039`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1045`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1046`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1052`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1053`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1062`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1065`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1083`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1085`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1089`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1093`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1095`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1099`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1100`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1101`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1102`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1104`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1106`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1108`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1111`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1142`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1145`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1149`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1150`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1154`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1156`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1157`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1163`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1164`, `OAI.NumberTheory.EffectiveVojta.Obstruction.ec91635_4426_1_1167` and 293 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ObstructionOfNetworks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ObstructionOfNetworks.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE161`, `OAIQ844VE162` and `OAIQ844VE163` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE200`.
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
import Definitions.hex_02.hex_43.Def_OAIQ844VE161
import Definitions.hex_e0.hex_97.Def_OAIQ844VE162
import Definitions.hex_86.hex_50.Def_OAIQ844VE163

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ObstructionOfNetworks
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

theorem ec91635_4282_1_110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_4282_1_18 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_4282_1_43 P).1 ((ec91635_4282_1_12 P).2.1 (ec91635_4282_1_60 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4282_1_41 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H P) (ec91635_4282_1_42 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.H_lo P))

theorem ec91635_4282_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) ec91635_4282_1_39 ec91635_4282_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_52 P) ec91635_4282_1_39) (Nat.add ec91635_4282_1_109 ec91635_4282_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_263 P (ec91635_4282_1_52 P) ec91635_4282_1_39 ec91635_4282_1_109 ec91635_4282_1_104 (ec91635_4282_1_364 P)

theorem ec91635_4282_1_406 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_202 ec91635_4282_1_116) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_405 P ((ec91635_4282_1_43 P).2.2.2.2.2.2.2.2.2.2.1 (ec91635_4282_1_110 P))

theorem ec91635_4282_1_407 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec91635_4282_1_219) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_258 P ec91635_4282_1_219 Bool.false (nat_lit 65535) (ec91635_4282_1_406 P)

theorem ec91635_4282_1_411 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) ec91635_4282_1_196 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_220 ec91635_4282_1_196) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_259 P ec91635_4282_1_220 ec91635_4282_1_196 Bool.false Bool.true (ec91635_4282_1_407 P)

theorem ec91635_4282_1_442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4282_1_253 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_52 P) ec91635_4282_1_39) (Nat.add ec91635_4282_1_109 ec91635_4282_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_375 P (ec91635_4282_1_385 P)

theorem ec91635_4282_1_465 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4282_1_55 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4282_1_52 P) ec91635_4282_1_39) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_119 ec91635_4282_1_163) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_369 P (ec91635_4282_1_442 P)

theorem ec91635_4282_1_466 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_119 ec91635_4282_1_163) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_465 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_4282_1_52 P)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_4282_1_52 P) (ec91635_4282_1_110 P)))

theorem ec91635_4282_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_220 ec91635_4282_1_196) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_411 P (ec91635_4282_1_466 P)

theorem ec91635_4282_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_235 ec91635_4282_1_230) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_472 P (ec91635_4282_1_473 P)

theorem ec91635_4282_1_485 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_243 ec91635_4282_1_249) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_480 P (ec91635_4282_1_484 P)

theorem ec91635_4282_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4282_1_253 P) (Nat.add ec91635_4282_1_252 ec91635_4282_1_268) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4282_1_482 P (ec91635_4282_1_485 P)

theorem ec91635_4282_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec91635_4282_1_99 P) (ec91635_4282_1_83 P)) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec91635_4282_1_99 P) (ec91635_4282_1_83 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3169126500783440103298247262604093554704) ec91635_4282_1_94 (ec91635_4282_1_251 P) (Nat.add ec91635_4282_1_269 ec91635_4282_1_270) (ec91635_4282_1_259 P ec91635_4282_1_269 ec91635_4282_1_270 Bool.true Bool.true (ec91635_4282_1_259 P ec91635_4282_1_247 ec91635_4282_1_267 Bool.true Bool.false (ec91635_4282_1_478 P (ec91635_4282_1_419 P (ec91635_4282_1_413 P (ec91635_4282_1_401 P (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec91635_4282_1_99 P) (ec91635_4282_1_83 P) h))))) (ec91635_4282_1_483 P)) (ec91635_4282_1_486 P)) (@Eq.refl.{1} Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem exp_target : P.σ.n + 2 * P.H / P.K ≤ 3 * P.H / P.K := by
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec91635_4282_1_99 P) (ec91635_4282_1_83 P)) (ec91635_4282_1_487 P))

@[reducible] noncomputable def ec91635_4426_1_590 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582

@[reducible] noncomputable def ec91635_4426_1_591 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582

@[reducible] noncomputable def ec91635_4426_1_595 :
    Nat :=
  ec91635_4426_1_591 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_606 :
    Nat :=
  ec91635_4426_1_590 (nat_lit 1)

@[reducible] noncomputable def ec91635_4426_1_619 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec91635_4426_1_595

@[reducible] noncomputable def ec91635_4426_1_627 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_27

@[reducible] noncomputable def ec91635_4426_1_628 :
    Nat :=
  Nat.add (nat_lit 0) ec91635_4426_1_606

@[reducible] noncomputable def ec91635_4426_1_631 :
    Nat :=
  Nat.mul (nat_lit 70) ec91635_4426_1_606

@[reducible] noncomputable def ec91635_4426_1_636 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_27

@[reducible] noncomputable def ec91635_4426_1_637 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec91635_4426_1_606

@[reducible] noncomputable def ec91635_4426_1_656 :
    Nat :=
  Nat.mul (nat_lit 948) ec91635_4426_1_627

@[reducible] noncomputable def ec91635_4426_1_658 :
    Nat :=
  Nat.mul (nat_lit 100) ec91635_4426_1_636

@[reducible] noncomputable def ec91635_4426_1_661 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_84

@[reducible] noncomputable def ec91635_4426_1_663 :
    Nat :=
  Nat.mul (nat_lit 406) ec91635_4426_1_627

@[reducible] noncomputable def ec91635_4426_1_666 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_84

@[reducible] noncomputable def ec91635_4426_1_667 :
    Nat :=
  Nat.mul (nat_lit 595) ec91635_4426_1_627

@[reducible] noncomputable def ec91635_4426_1_669 :
    Nat :=
  Nat.mul (nat_lit 8) ec91635_4426_1_627

@[reducible] noncomputable def ec91635_4426_1_671 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 69688765363011569384353149017188186318213119)) ec91635_4426_1_628

@[reducible] noncomputable def ec91635_4426_1_678 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_137

@[reducible] noncomputable def ec91635_4426_1_681 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_4426_1_666

@[reducible] noncomputable def ec91635_4426_1_682 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_137

@[reducible] noncomputable def ec91635_4426_1_691 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_206

@[reducible] noncomputable def ec91635_4426_1_694 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_206

@[reducible] noncomputable def ec91635_4426_1_704 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_235

@[reducible] noncomputable def ec91635_4426_1_712 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_235

@[reducible] noncomputable def ec91635_4426_1_720 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_286

@[reducible] noncomputable def ec91635_4426_1_727 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_286

@[reducible] noncomputable def ec91635_4426_1_734 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_300

@[reducible] noncomputable def ec91635_4426_1_736 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_300

@[reducible] noncomputable def ec91635_4426_1_741 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4426_1_736

@[reducible] noncomputable def ec91635_4426_1_742 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_326

@[reducible] noncomputable def ec91635_4426_1_747 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_326

@[reducible] noncomputable def ec91635_4426_1_751 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_345

@[reducible] noncomputable def ec91635_4426_1_756 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_345

@[reducible] noncomputable def ec91635_4426_1_777 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_369

@[reducible] noncomputable def ec91635_4426_1_778 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4426_1_756

@[reducible] noncomputable def ec91635_4426_1_782 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_369

@[reducible] noncomputable def ec91635_4426_1_789 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_390

@[reducible] noncomputable def ec91635_4426_1_791 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4426_1_782

@[reducible] noncomputable def ec91635_4426_1_795 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_390

@[reducible] noncomputable def ec91635_4426_1_804 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_409

@[reducible] noncomputable def ec91635_4426_1_818 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_426

@[reducible] noncomputable def ec91635_4426_1_819 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_426

@[reducible] noncomputable def ec91635_4426_1_822 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_440

@[reducible] noncomputable def ec91635_4426_1_823 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_440

@[reducible] noncomputable def ec91635_4426_1_827 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_4426_1_819

@[reducible] noncomputable def ec91635_4426_1_834 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_458

@[reducible] noncomputable def ec91635_4426_1_840 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_458

@[reducible] noncomputable def ec91635_4426_1_846 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_469

@[reducible] noncomputable def ec91635_4426_1_847 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4426_1_840

@[reducible] noncomputable def ec91635_4426_1_848 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_469

@[reducible] noncomputable def ec91635_4426_1_851 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_482

@[reducible] noncomputable def ec91635_4426_1_856 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_482

@[reducible] noncomputable def ec91635_4426_1_859 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_4426_1_856

@[reducible] noncomputable def ec91635_4426_1_862 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_494

@[reducible] noncomputable def ec91635_4426_1_863 :
    Nat :=
  Nat.mul (nat_lit 200) ec91635_4426_1_851

@[reducible] noncomputable def ec91635_4426_1_864 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_494

@[reducible] noncomputable def ec91635_4426_1_873 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_506

@[reducible] noncomputable def ec91635_4426_1_874 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_506

@[reducible] noncomputable def ec91635_4426_1_886 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_516

@[reducible] noncomputable def ec91635_4426_1_889 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_516

@[reducible] noncomputable def ec91635_4426_1_891 :
    Nat :=
  Nat.mul (nat_lit 1) ec91635_4426_1_886

@[reducible] noncomputable def ec91635_4426_1_895 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_521

@[reducible] noncomputable def ec91635_4426_1_897 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_521

@[reducible] noncomputable def ec91635_4426_1_898 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_533

@[reducible] noncomputable def ec91635_4426_1_899 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_533

@[reducible] noncomputable def ec91635_4426_1_901 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_4426_1_899

@[reducible] noncomputable def ec91635_4426_1_902 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_542

@[reducible] noncomputable def ec91635_4426_1_903 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_542

@[reducible] noncomputable def ec91635_4426_1_904 :
    Nat :=
  Nat.mul (nat_lit 1) ec91635_4426_1_898

@[reducible] noncomputable def ec91635_4426_1_906 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_549

@[reducible] noncomputable def ec91635_4426_1_908 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_4426_1_903

@[reducible] noncomputable def ec91635_4426_1_909 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_549

@[reducible] noncomputable def ec91635_4426_1_910 :
    Nat :=
  Nat.mul (nat_lit 1) ec91635_4426_1_902

@[reducible] noncomputable def ec91635_4426_1_911 :
    Nat :=
  ec91635_4426_1_590 ec91635_4426_1_561

@[reducible] noncomputable def ec91635_4426_1_912 :
    Nat :=
  ec91635_4426_1_591 ec91635_4426_1_561

@[reducible] noncomputable def ec91635_4426_1_913 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_4426_1_912

@[reducible] noncomputable def ec91635_4426_1_927 :
    Nat :=
  Nat.add ec91635_4426_1_658 ec91635_4426_1_631

@[reducible] noncomputable def ec91635_4426_1_928 :
    Nat :=
  Nat.add ec91635_4426_1_661 ec91635_4426_1_637

@[reducible] noncomputable def ec91635_4426_1_934 :
    Nat :=
  Nat.add ec91635_4426_1_678 ec91635_4426_1_637

@[reducible] noncomputable def ec91635_4426_1_935 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8710143)) ec91635_4426_1_927

@[reducible] noncomputable def ec91635_4426_1_939 :
    Nat :=
  Nat.add ec91635_4426_1_704 ec91635_4426_1_637

@[reducible] noncomputable def ec91635_4426_1_943 :
    Nat :=
  Nat.add ec91635_4426_1_682 ec91635_4426_1_691

@[reducible] noncomputable def ec91635_4426_1_944 :
    Nat :=
  Nat.add ec91635_4426_1_727 ec91635_4426_1_637

@[reducible] noncomputable def ec91635_4426_1_948 :
    Nat :=
  ec91635_4426_1_21 ec91635_4426_1_943

@[reducible] noncomputable def ec91635_4426_1_950 :
    Nat :=
  Nat.add ec91635_4426_1_747 ec91635_4426_1_637

@[reducible] noncomputable def ec91635_4426_1_956 :
    Nat :=
  Nat.add ec91635_4426_1_712 ec91635_4426_1_727

@[reducible] noncomputable def ec91635_4426_1_961 :
    Nat :=
  ec91635_4426_1_48 ec91635_4426_1_956

@[reducible] noncomputable def ec91635_4426_1_964 :
    Nat :=
  Nat.add ec91635_4426_1_694 ec91635_4426_1_751

@[reducible] noncomputable def ec91635_4426_1_970 :
    Nat :=
  Nat.add ec91635_4426_1_619 ec91635_4426_1_818

@[reducible] noncomputable def ec91635_4426_1_971 :
    Nat :=
  ec91635_4426_1_21 ec91635_4426_1_964

@[reducible] noncomputable def ec91635_4426_1_973 :
    Nat :=
  Nat.add ec91635_4426_1_742 ec91635_4426_1_734

@[reducible] noncomputable def ec91635_4426_1_977 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3777835540220485828607374)) ec91635_4426_1_970

@[reducible] noncomputable def ec91635_4426_1_981 :
    Nat :=
  Nat.add ec91635_4426_1_681 ec91635_4426_1_818

@[reducible] noncomputable def ec91635_4426_1_983 :
    Nat :=
  ec91635_4426_1_6 ec91635_4426_1_973

@[reducible] noncomputable def ec91635_4426_1_988 :
    Nat :=
  ec91635_4426_1_35 ec91635_4426_1_981

@[reducible] noncomputable def ec91635_4426_1_989 :
    Nat :=
  Nat.add ec91635_4426_1_720 ec91635_4426_1_804

@[reducible] noncomputable def ec91635_4426_1_997 :
    Nat :=
  ec91635_4426_1_7 ec91635_4426_1_989

@[reducible] noncomputable def ec91635_4426_1_1005 :
    Nat :=
  Nat.add ec91635_4426_1_795 ec91635_4426_1_777

@[reducible] noncomputable def ec91635_4426_1_1006 :
    Nat :=
  Nat.add ec91635_4426_1_889 ec91635_4426_1_627

@[reducible] noncomputable def ec91635_4426_1_1012 :
    Nat :=
  ec91635_4426_1_7 ec91635_4426_1_1006

@[reducible] noncomputable def ec91635_4426_1_1013 :
    Nat :=
  ec91635_4426_1_10 ec91635_4426_1_1005

@[reducible] noncomputable def ec91635_4426_1_1018 :
    Nat :=
  Nat.add ec91635_4426_1_901 ec91635_4426_1_667

@[reducible] noncomputable def ec91635_4426_1_1019 :
    Nat :=
  Nat.add ec91635_4426_1_827 ec91635_4426_1_789

@[reducible] noncomputable def ec91635_4426_1_1026 :
    Nat :=
  Nat.add ec91635_4426_1_908 ec91635_4426_1_663

@[reducible] noncomputable def ec91635_4426_1_1032 :
    Nat :=
  ec91635_4426_1_10 ec91635_4426_1_1019

@[reducible] noncomputable def ec91635_4426_1_1033 :
    Nat :=
  ec91635_4426_1_20 ec91635_4426_1_1018

@[reducible] noncomputable def ec91635_4426_1_1036 :
    Nat :=
  ec91635_4426_1_20 ec91635_4426_1_1026

@[reducible] noncomputable def ec91635_4426_1_1039 :
    Nat :=
  Nat.add ec91635_4426_1_913 ec91635_4426_1_656

@[reducible] noncomputable def ec91635_4426_1_1045 :
    Nat :=
  ec91635_4426_1_20 ec91635_4426_1_1039

@[reducible] noncomputable def ec91635_4426_1_1046 :
    Nat :=
  Nat.add ec91635_4426_1_834 ec91635_4426_1_848

@[reducible] noncomputable def ec91635_4426_1_1052 :
    Nat :=
  Nat.add ec91635_4426_1_822 ec91635_4426_1_874

@[reducible] noncomputable def ec91635_4426_1_1053 :
    Nat :=
  Nat.add ec91635_4426_1_846 ec91635_4426_1_863

@[reducible] noncomputable def ec91635_4426_1_1062 :
    Nat :=
  Nat.add ec91635_4426_1_671 ec91635_4426_1_935

@[reducible] noncomputable def ec91635_4426_1_1065 :
    Nat :=
  ec91635_4426_1_7 ec91635_4426_1_1053

@[reducible] noncomputable def ec91635_4426_1_1083 :
    Nat :=
  Nat.add ec91635_4426_1_741 ec91635_4426_1_934

@[reducible] noncomputable def ec91635_4426_1_1085 :
    Nat :=
  ec91635_4426_1_21 ec91635_4426_1_1083

@[reducible] noncomputable def ec91635_4426_1_1089 :
    Nat :=
  Nat.add ec91635_4426_1_891 ec91635_4426_1_895

@[reducible] noncomputable def ec91635_4426_1_1093 :
    Nat :=
  Nat.add ec91635_4426_1_778 ec91635_4426_1_939

@[reducible] noncomputable def ec91635_4426_1_1095 :
    Nat :=
  ec91635_4426_1_48 ec91635_4426_1_1093

@[reducible] noncomputable def ec91635_4426_1_1099 :
    Nat :=
  Nat.add ec91635_4426_1_910 ec91635_4426_1_909

@[reducible] noncomputable def ec91635_4426_1_1100 :
    Nat :=
  Nat.add ec91635_4426_1_791 ec91635_4426_1_950

@[reducible] noncomputable def ec91635_4426_1_1101 :
    Nat :=
  Nat.add ec91635_4426_1_904 ec91635_4426_1_911

@[reducible] noncomputable def ec91635_4426_1_1102 :
    Nat :=
  Nat.add ec91635_4426_1_859 ec91635_4426_1_928

@[reducible] noncomputable def ec91635_4426_1_1104 :
    Nat :=
  ec91635_4426_1_6 ec91635_4426_1_1100

@[reducible] noncomputable def ec91635_4426_1_1106 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 159999)) ec91635_4426_1_1102

@[reducible] noncomputable def ec91635_4426_1_1108 :
    Nat :=
  Nat.add ec91635_4426_1_847 ec91635_4426_1_944

@[reducible] noncomputable def ec91635_4426_1_1111 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 799)) ec91635_4426_1_1108

@[reducible] noncomputable def ec91635_4426_1_1142 :
    Nat :=
  Nat.add ec91635_4426_1_823 ec91635_4426_1_1046

@[reducible] noncomputable def ec91635_4426_1_1145 :
    Nat :=
  ec91635_4426_1_7 ec91635_4426_1_1142

@[reducible] noncomputable def ec91635_4426_1_1149 :
    Nat :=
  Nat.add ec91635_4426_1_864 ec91635_4426_1_1052

@[reducible] noncomputable def ec91635_4426_1_1150 :
    Nat :=
  ec91635_4426_1_7 ec91635_4426_1_1149

@[reducible] noncomputable def ec91635_4426_1_1154 :
    Nat :=
  Nat.add ec91635_4426_1_961 ec91635_4426_1_983

@[reducible] noncomputable def ec91635_4426_1_1156 :
    Nat :=
  Nat.add ec91635_4426_1_873 ec91635_4426_1_1089

@[reducible] noncomputable def ec91635_4426_1_1157 :
    Nat :=
  ec91635_4426_1_7 ec91635_4426_1_1156

@[reducible] noncomputable def ec91635_4426_1_1163 :
    Nat :=
  Nat.add ec91635_4426_1_897 ec91635_4426_1_1099

@[reducible] noncomputable def ec91635_4426_1_1164 :
    Nat :=
  Nat.add ec91635_4426_1_1013 ec91635_4426_1_997

@[reducible] noncomputable def ec91635_4426_1_1167 :
    Nat :=
  ec91635_4426_1_7 ec91635_4426_1_1163

@[reducible] noncomputable def ec91635_4426_1_1170 :
    Nat :=
  Nat.add ec91635_4426_1_1032 ec91635_4426_1_988

@[reducible] noncomputable def ec91635_4426_1_1171 :
    Nat :=
  Nat.add ec91635_4426_1_906 ec91635_4426_1_1101

@[reducible] noncomputable def ec91635_4426_1_1172 :
    Nat :=
  ec91635_4426_1_7 ec91635_4426_1_1171

@[reducible] noncomputable def ec91635_4426_1_1188 :
    Nat :=
  Nat.add ec91635_4426_1_1085 ec91635_4426_1_1095

@[reducible] noncomputable def ec91635_4426_1_1189 :
    Nat :=
  Nat.add ec91635_4426_1_1111 ec91635_4426_1_1062

@[reducible] noncomputable def ec91635_4426_1_1191 :
    Nat :=
  Nat.add ec91635_4426_1_948 ec91635_4426_1_1154

@[reducible] noncomputable def ec91635_4426_1_1195 :
    Nat :=
  Nat.add ec91635_4426_1_1150 ec91635_4426_1_977

@[reducible] noncomputable def ec91635_4426_1_1203 :
    Nat :=
  Nat.add ec91635_4426_1_971 ec91635_4426_1_1164

@[reducible] noncomputable def ec91635_4426_1_1205 :
    Nat :=
  Nat.add ec91635_4426_1_1012 ec91635_4426_1_1167

@[reducible] noncomputable def ec91635_4426_1_1207 :
    Nat :=
  Nat.add ec91635_4426_1_1106 ec91635_4426_1_1145

@[reducible] noncomputable def ec91635_4426_1_1208 :
    Nat :=
  Nat.add ec91635_4426_1_1065 ec91635_4426_1_1157

@[reducible] noncomputable def ec91635_4426_1_1211 :
    Nat :=
  Nat.add ec91635_4426_1_1036 ec91635_4426_1_1172

@[reducible] noncomputable def ec91635_4426_1_1226 :
    Nat :=
  Nat.add ec91635_4426_1_1045 ec91635_4426_1_1188

@[reducible] noncomputable def ec91635_4426_1_1237 :
    Nat :=
  Nat.add ec91635_4426_1_1033 ec91635_4426_1_1211

@[reducible] noncomputable def ec91635_4426_1_1241 :
    Nat :=
  Nat.add ec91635_4426_1_1104 ec91635_4426_1_1207

@[reducible] noncomputable def ec91635_4426_1_1244 :
    Nat :=
  Nat.add ec91635_4426_1_1195 ec91635_4426_1_1170

@[reducible] noncomputable def ec91635_4426_1_1250 :
    Nat :=
  Nat.add ec91635_4426_1_1189 ec91635_4426_1_1191

@[reducible] noncomputable def ec91635_4426_1_1260 :
    Nat :=
  Nat.add ec91635_4426_1_1208 ec91635_4426_1_1205

theorem ec91635_4426_1_1265 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)

theorem ec91635_4426_1_1267 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)

theorem ec91635_4426_1_1268 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_582 (ec91635_4426_1_1263 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)

theorem ec91635_4426_1_1269 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 278755061452046277553586470688294823917795200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 278755061452046277553586470688294823917795200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 278755061452046277553586470688294823917795200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)

theorem ec91635_4426_1_1270 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91635_4426_1_1266 P)

theorem ec91635_4426_1_1271 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91635_4426_1_1266 P)

theorem ec91635_4426_1_1272 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91635_4426_1_1266 P)

theorem ec91635_4426_1_1273 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91635_4426_1_1266 P)

theorem ec91635_4426_1_1274 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91635_4426_1_1266 P)

theorem ec91635_4426_1_1275 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91635_4426_1_1266 P)

theorem ec91635_4426_1_1276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91635_4426_1_1266 P)

theorem ec91635_4426_1_1277 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91635_4426_1_1266 P)

theorem ec91635_4426_1_1278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91635_4426_1_1266 P)

theorem ec91635_4426_1_1281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P) ec91635_4426_1_318 (ec91635_4426_1_1034 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1122 P ec91635_4426_1_318 ec91635_4426_1_58 (ec91635_4426_1_1034 P) (ec91635_4426_1_1239 P)

theorem ec91635_4426_1_1291 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1285 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91635_4426_1_1285 P)

theorem ec91635_4426_1_1299 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) ec91635_4426_1_97 ec91635_4426_1_606 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91635_4426_1_97) (Nat.mul n ec91635_4426_1_606) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1276 P ec91635_4426_1_97 ec91635_4426_1_606

theorem ec91635_4426_1_1301 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) ec91635_4426_1_371 ec91635_4426_1_627 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91635_4426_1_371) (Nat.mul n ec91635_4426_1_627) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1276 P ec91635_4426_1_371 ec91635_4426_1_627

@[reducible] noncomputable def ec91635_4426_1_1309 :
    Nat :=
  Nat.add ec91635_4426_1_1237 ec91635_4426_1_1226

@[reducible] noncomputable def ec91635_4426_1_1312 :
    Nat :=
  Nat.add ec91635_4426_1_1203 ec91635_4426_1_1260

@[reducible] noncomputable def ec91635_4426_1_1328 :
    Nat :=
  Nat.add ec91635_4426_1_1241 ec91635_4426_1_1244

theorem ec91635_4426_1_1330 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P) ec91635_4426_1_266 (ec91635_4426_1_920 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1122 P ec91635_4426_1_266 ec91635_4426_1_499 (ec91635_4426_1_920 P) (ec91635_4426_1_1281 P)

theorem ec91635_4426_1_1340 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P)) (ec91635_4426_1_73 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_353 ec91635_4426_1_233) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1120 P ec91635_4426_1_233 (ec91635_4426_1_73 P) (ec91635_4426_1_881 P) (ec91635_4426_1_1330 P)

theorem ec91635_4426_1_1341 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P) ec91635_4426_1_233 (ec91635_4426_1_881 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1122 P ec91635_4426_1_233 (ec91635_4426_1_73 P) (ec91635_4426_1_881 P) (ec91635_4426_1_1330 P)

theorem ec91635_4426_1_1346 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P) ec91635_4426_1_191 ec91635_4426_1_676 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1122 P ec91635_4426_1_191 (ec91635_4426_1_382 P) ec91635_4426_1_676 (ec91635_4426_1_1341 P)

@[reducible] noncomputable def ec91635_4426_1_1347 :
    Nat :=
  Nat.add ec91635_4426_1_1250 ec91635_4426_1_1312

theorem ec91635_4426_1_1349 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P) ec91635_4426_1_130 ec91635_4426_1_548 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1122 P ec91635_4426_1_130 ec91635_4426_1_59 ec91635_4426_1_548 (ec91635_4426_1_1346 P)

@[reducible] noncomputable def ec91635_4426_1_1350 :
    Nat :=
  Nat.add ec91635_4426_1_1309 ec91635_4426_1_1328

theorem ec91635_4426_1_1351 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P)) ec91635_4426_1_371 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_353 ec91635_4426_1_67) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1120 P ec91635_4426_1_67 ec91635_4426_1_371 ec91635_4426_1_361 (ec91635_4426_1_1349 P)

theorem ec91635_4426_1_1352 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_371) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_353 ec91635_4426_1_67) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1121 P ec91635_4426_1_67 ec91635_4426_1_371 ec91635_4426_1_361 (ec91635_4426_1_1349 P)

theorem ec91635_4426_1_1353 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P) ec91635_4426_1_67 ec91635_4426_1_361 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1122 P ec91635_4426_1_67 ec91635_4426_1_371 ec91635_4426_1_361 (ec91635_4426_1_1349 P)

theorem ec91635_4426_1_1354 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 408038988) ec91635_4426_1_353 (ec91635_4426_1_1103 P) ec91635_4426_1_45 ec91635_4426_1_194 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1122 P ec91635_4426_1_45 ec91635_4426_1_97 ec91635_4426_1_194 (ec91635_4426_1_1353 P)

theorem ec91635_4426_1_1355 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_561 (ec91635_4426_1_1258 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_561 ec91635_4426_1_52 (ec91635_4426_1_1258 P) (ec91635_4426_1_1268 P)

theorem ec91635_4426_1_1358 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_549 (ec91635_4426_1_1255 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_549 ec91635_4426_1_61 (ec91635_4426_1_1255 P) (ec91635_4426_1_1355 P)

theorem ec91635_4426_1_1361 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_542 (ec91635_4426_1_1252 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_542 ec91635_4426_1_57 (ec91635_4426_1_1252 P) (ec91635_4426_1_1358 P)

theorem ec91635_4426_1_1363 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_533 (ec91635_4426_1_1248 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_533 ec91635_4426_1_59 (ec91635_4426_1_1248 P) (ec91635_4426_1_1361 P)

theorem ec91635_4426_1_1366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec91635_4426_1_59) (Nat.mul (nat_lit 1) ec91635_4426_1_898) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1276 P ec91635_4426_1_59 ec91635_4426_1_898 (nat_lit 1) (ec91635_4426_1_1269 P ec91635_4426_1_533 ec91635_4426_1_59 (ec91635_4426_1_1248 P) (ec91635_4426_1_1361 P))

theorem ec91635_4426_1_1367 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91635_4426_1_59)) (Nat.mul (nat_lit 256) ec91635_4426_1_899) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1275 P ec91635_4426_1_59 ec91635_4426_1_899 (nat_lit 256) (ec91635_4426_1_1265 P ec91635_4426_1_533 ec91635_4426_1_59 (ec91635_4426_1_1248 P) (ec91635_4426_1_1361 P))

theorem ec91635_4426_1_1371 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.add ec91635_4426_1_674 ec91635_4426_1_428) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1128 P ec91635_4426_1_674 ec91635_4426_1_428 Bool.false Bool.true (ec91635_4426_1_1127 P ec91635_4426_1_616 Bool.false (nat_lit 49749) (ec91635_4426_1_1125 P ec91635_4426_1_388 ec91635_4426_1_96 ec91635_4426_1_421 ec91635_4426_1_443 (ec91635_4426_1_1131 P ec91635_4426_1_371 ec91635_4426_1_405 (nat_lit 594) (ec91635_4426_1_1352 P)) (ec91635_4426_1_1130 P ec91635_4426_1_59 ec91635_4426_1_423 (nat_lit 256) (ec91635_4426_1_1120 P ec91635_4426_1_130 ec91635_4426_1_59 ec91635_4426_1_548 (ec91635_4426_1_1346 P))) ec91635_4426_1_261)) (ec91635_4426_1_1127 P ec91635_4426_1_404 Bool.true (nat_lit 29143046) (ec91635_4426_1_1129 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_97 (nat_lit 0) ec91635_4426_1_396 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91635_4426_1_1124 P)) (ec91635_4426_1_1120 P ec91635_4426_1_45 ec91635_4426_1_97 ec91635_4426_1_194 (ec91635_4426_1_1353 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec91635_4426_1_1372 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) ec91635_4426_1_1081 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.add ec91635_4426_1_1048 ec91635_4426_1_1081) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1128 P ec91635_4426_1_1048 ec91635_4426_1_1081 Bool.false Bool.false (ec91635_4426_1_1128 P ec91635_4426_1_749 ec91635_4426_1_900 Bool.false Bool.false (ec91635_4426_1_1127 P ec91635_4426_1_732 Bool.false (nat_lit 1273599) (ec91635_4426_1_1126 P ec91635_4426_1_58 ec91635_4426_1_499 ec91635_4426_1_484 ec91635_4426_1_474 (ec91635_4426_1_1121 P ec91635_4426_1_318 ec91635_4426_1_58 (ec91635_4426_1_1034 P) (ec91635_4426_1_1239 P)) (ec91635_4426_1_1120 P ec91635_4426_1_266 ec91635_4426_1_499 (ec91635_4426_1_920 P) (ec91635_4426_1_1281 P)) ec91635_4426_1_740)) (ec91635_4426_1_1127 P ec91635_4426_1_893 Bool.false (nat_lit 1273599) (ec91635_4426_1_1126 P ec91635_4426_1_248 ec91635_4426_1_58 ec91635_4426_1_675 ec91635_4426_1_480 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91635_4426_1_1124 P) ec91635_4426_1_102 ec91635_4426_1_53 ec91635_4426_1_505 ec91635_4426_1_373 (ec91635_4426_1_1131 P ec91635_4426_1_62 ec91635_4426_1_492 (nat_lit 10) (ec91635_4426_1_1121 P ec91635_4426_1_339 ec91635_4426_1_62 (ec91635_4426_1_1078 P) (ec91635_4426_1_1123 P))) (ec91635_4426_1_1121 P (nat_lit 1) ec91635_4426_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 408038988)) (ec91635_4426_1_1354 P))) (ec91635_4426_1_1120 P ec91635_4426_1_318 ec91635_4426_1_58 (ec91635_4426_1_1034 P) (ec91635_4426_1_1239 P)) ec91635_4426_1_255)))

theorem ec91635_4426_1_1373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_521) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_521 ec91635_4426_1_55 (ec91635_4426_1_1245 P) (ec91635_4426_1_1363 P)

theorem ec91635_4426_1_1374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) ec91635_4426_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_521) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_521 ec91635_4426_1_55 (ec91635_4426_1_1245 P) (ec91635_4426_1_1363 P)

theorem ec91635_4426_1_1375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_521 (ec91635_4426_1_1245 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_521 ec91635_4426_1_55 (ec91635_4426_1_1245 P) (ec91635_4426_1_1363 P)

theorem ec91635_4426_1_1376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) ec91635_4426_1_940 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.add ec91635_4426_1_852 ec91635_4426_1_940) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1128 P ec91635_4426_1_852 ec91635_4426_1_940 Bool.true Bool.true (ec91635_4426_1_1371 P)

theorem ec91635_4426_1_1382 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec91635_4426_1_371) ec91635_4426_1_667 → @LE.le.{0} Real Real.instLE ec91635_4426_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec91635_4426_1_371) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_901 ec91635_4426_1_667) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1278 P ec91635_4426_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec91635_4426_1_371) ec91635_4426_1_901 ec91635_4426_1_667 (ec91635_4426_1_1367 P)

theorem ec91635_4426_1_1383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) ec91635_4426_1_52 ec91635_4426_1_911 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_111 ec91635_4426_1_52) (Nat.add ec91635_4426_1_904 ec91635_4426_1_911) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1272 P ec91635_4426_1_111 ec91635_4426_1_52 ec91635_4426_1_904 ec91635_4426_1_911 (ec91635_4426_1_1366 P)

theorem ec91635_4426_1_1390 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.add ec91635_4426_1_608 ec91635_4426_1_719) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1128 P ec91635_4426_1_608 ec91635_4426_1_719 Bool.true Bool.false (ec91635_4426_1_1127 P ec91635_4426_1_578 Bool.true (nat_lit 422362) (ec91635_4426_1_1129 P ec91635_4426_1_162 ec91635_4426_1_392 ec91635_4426_1_411 ec91635_4426_1_419 (ec91635_4426_1_1131 P ec91635_4426_1_97 ec91635_4426_1_385 (nat_lit 69) (ec91635_4426_1_1121 P ec91635_4426_1_45 ec91635_4426_1_97 ec91635_4426_1_194 (ec91635_4426_1_1353 P))) (ec91635_4426_1_1153 P (nat_lit 100) (ec91635_4426_1_1351 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec91635_4426_1_1127 P ec91635_4426_1_696 Bool.false (nat_lit 6399) (ec91635_4426_1_1126 P (ec91635_4426_1_124 P) (ec91635_4426_1_382 P) ec91635_4426_1_467 ec91635_4426_1_445 (ec91635_4426_1_1131 P (ec91635_4426_1_73 P) ec91635_4426_1_461 (nat_lit 200) (ec91635_4426_1_1121 P ec91635_4426_1_233 (ec91635_4426_1_73 P) (ec91635_4426_1_881 P) (ec91635_4426_1_1330 P))) (ec91635_4426_1_1120 P ec91635_4426_1_191 (ec91635_4426_1_382 P) ec91635_4426_1_676 (ec91635_4426_1_1341 P)) (ec91635_4426_1_296 P)))

theorem ec91635_4426_1_1393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_104 ec91635_4426_1_61) ec91635_4426_1_1099 → @Eq.{1} Real ec91635_4426_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_104 ec91635_4426_1_61) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_897 ec91635_4426_1_1099) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1271 P ec91635_4426_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_104 ec91635_4426_1_61) ec91635_4426_1_897 ec91635_4426_1_1099 (ec91635_4426_1_1373 P)

theorem ec91635_4426_1_1395 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_516 (ec91635_4426_1_1242 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_516 ec91635_4426_1_62 (ec91635_4426_1_1242 P) (ec91635_4426_1_1375 P)

theorem ec91635_4426_1_1396 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) ec91635_4426_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_516) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_516 ec91635_4426_1_62 (ec91635_4426_1_1242 P) (ec91635_4426_1_1375 P)

theorem ec91635_4426_1_1397 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_516) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_516 ec91635_4426_1_62 (ec91635_4426_1_1242 P) (ec91635_4426_1_1375 P)

theorem ec91635_4426_1_1403 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec91635_4426_1_62) (Nat.mul (nat_lit 1) ec91635_4426_1_886) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1276 P ec91635_4426_1_62 ec91635_4426_1_886 (nat_lit 1) (ec91635_4426_1_1396 P)

theorem ec91635_4426_1_1404 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) ec91635_4426_1_371 ec91635_4426_1_627 → @Eq.{1} Real ec91635_4426_1_62 ec91635_4426_1_371 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_889 ec91635_4426_1_627) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1271 P ec91635_4426_1_62 ec91635_4426_1_371 ec91635_4426_1_889 ec91635_4426_1_627 (ec91635_4426_1_1397 P)

theorem ec91635_4426_1_1408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_506 (ec91635_4426_1_1236 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_506 ec91635_4426_1_51 (ec91635_4426_1_1236 P) (ec91635_4426_1_1395 P)

theorem ec91635_4426_1_1409 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) ec91635_4426_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_506) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_506 ec91635_4426_1_51 (ec91635_4426_1_1236 P) (ec91635_4426_1_1395 P)

theorem ec91635_4426_1_1410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_506) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_506 ec91635_4426_1_51 (ec91635_4426_1_1236 P) (ec91635_4426_1_1395 P)

theorem ec91635_4426_1_1417 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_111 ec91635_4426_1_52) (Nat.add ec91635_4426_1_904 ec91635_4426_1_911) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1383 P (ec91635_4426_1_1269 P ec91635_4426_1_561 ec91635_4426_1_52 (ec91635_4426_1_1258 P) (ec91635_4426_1_1268 P))

theorem ec91635_4426_1_1418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_104 ec91635_4426_1_61) (Nat.add ec91635_4426_1_910 ec91635_4426_1_909) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1272 P ec91635_4426_1_104 ec91635_4426_1_61 ec91635_4426_1_910 ec91635_4426_1_909 (ec91635_4426_1_1276 P ec91635_4426_1_57 ec91635_4426_1_902 (nat_lit 1) (ec91635_4426_1_1269 P ec91635_4426_1_542 ec91635_4426_1_57 (ec91635_4426_1_1252 P) (ec91635_4426_1_1358 P))) (ec91635_4426_1_1269 P ec91635_4426_1_549 ec91635_4426_1_61 (ec91635_4426_1_1255 P) (ec91635_4426_1_1355 P))

theorem ec91635_4426_1_1419 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) ec91635_4426_1_55 ec91635_4426_1_895 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_100 ec91635_4426_1_55) (Nat.add ec91635_4426_1_891 ec91635_4426_1_895) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1272 P ec91635_4426_1_100 ec91635_4426_1_55 ec91635_4426_1_891 ec91635_4426_1_895 (ec91635_4426_1_1403 P)

theorem ec91635_4426_1_1424 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_100 ec91635_4426_1_55) ec91635_4426_1_1089 → @Eq.{1} Real ec91635_4426_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_100 ec91635_4426_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_873 ec91635_4426_1_1089) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1271 P ec91635_4426_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_100 ec91635_4426_1_55) ec91635_4426_1_873 ec91635_4426_1_1089 (ec91635_4426_1_1410 P)

theorem ec91635_4426_1_1427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_703 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_494) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_494 (ec91635_4426_1_703 P) (ec91635_4426_1_1222 P) (ec91635_4426_1_1408 P)

theorem ec91635_4426_1_1428 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_494 (ec91635_4426_1_1222 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_494 (ec91635_4426_1_703 P) (ec91635_4426_1_1222 P) (ec91635_4426_1_1408 P)

theorem ec91635_4426_1_1429 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_703 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_494) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_494 (ec91635_4426_1_703 P) (ec91635_4426_1_1222 P) (ec91635_4426_1_1408 P)

theorem ec91635_4426_1_1437 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) ec91635_4426_1_393 ec91635_4426_1_669 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_703 P) ec91635_4426_1_393) (Nat.add ec91635_4426_1_862 ec91635_4426_1_669) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1272 P (ec91635_4426_1_703 P) ec91635_4426_1_393 ec91635_4426_1_862 ec91635_4426_1_669 (ec91635_4426_1_1429 P)

theorem ec91635_4426_1_1438 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_478 P) ec91635_4426_1_51) ec91635_4426_1_1052 → @Eq.{1} Real (ec91635_4426_1_703 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_478 P) ec91635_4426_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_864 ec91635_4426_1_1052) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1271 P (ec91635_4426_1_703 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_478 P) ec91635_4426_1_51) ec91635_4426_1_864 ec91635_4426_1_1052 (ec91635_4426_1_1427 P)

theorem ec91635_4426_1_1440 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_73 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_482) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_482 (ec91635_4426_1_73 P) (ec91635_4426_1_1213 P) (ec91635_4426_1_1428 P)

theorem ec91635_4426_1_1441 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_73 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_482) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_482 (ec91635_4426_1_73 P) (ec91635_4426_1_1213 P) (ec91635_4426_1_1428 P)

theorem ec91635_4426_1_1442 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_482 (ec91635_4426_1_1213 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_482 (ec91635_4426_1_73 P) (ec91635_4426_1_1213 P) (ec91635_4426_1_1428 P)

theorem ec91635_4426_1_1453 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec91635_4426_1_73 P)) (Nat.mul (nat_lit 200) ec91635_4426_1_851) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1276 P (ec91635_4426_1_73 P) ec91635_4426_1_851 (nat_lit 200) (ec91635_4426_1_1440 P)

theorem ec91635_4426_1_1454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_73 P))) (Nat.mul (nat_lit 65536) ec91635_4426_1_856) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1275 P (ec91635_4426_1_73 P) ec91635_4426_1_856 (nat_lit 65536) (ec91635_4426_1_1441 P)

theorem ec91635_4426_1_1462 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_469 (ec91635_4426_1_1199 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_469 (ec91635_4426_1_382 P) (ec91635_4426_1_1199 P) (ec91635_4426_1_1442 P)

theorem ec91635_4426_1_1463 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_382 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_469) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_469 (ec91635_4426_1_382 P) (ec91635_4426_1_1199 P) (ec91635_4426_1_1442 P)

theorem ec91635_4426_1_1464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_382 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_469) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_469 (ec91635_4426_1_382 P) (ec91635_4426_1_1199 P) (ec91635_4426_1_1442 P)

theorem ec91635_4426_1_1471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_254 P) ec91635_4426_1_928 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_125 P) (ec91635_4426_1_254 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_859 ec91635_4426_1_928) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1274 P (ec91635_4426_1_125 P) (ec91635_4426_1_254 P) ec91635_4426_1_859 ec91635_4426_1_928 (ec91635_4426_1_1454 P)

theorem ec91635_4426_1_1472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_124 P) ec91635_4426_1_863 → @Eq.{1} Real (ec91635_4426_1_382 P) (ec91635_4426_1_124 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_846 ec91635_4426_1_863) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1271 P (ec91635_4426_1_382 P) (ec91635_4426_1_124 P) ec91635_4426_1_846 ec91635_4426_1_863 (ec91635_4426_1_1464 P)

theorem ec91635_4426_1_1476 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_151 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_458) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_458 (ec91635_4426_1_151 P) (ec91635_4426_1_1187 P) (ec91635_4426_1_1462 P)

theorem ec91635_4426_1_1477 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_151 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_458) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_458 (ec91635_4426_1_151 P) (ec91635_4426_1_1187 P) (ec91635_4426_1_1462 P)

theorem ec91635_4426_1_1478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_458 (ec91635_4426_1_1187 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_458 (ec91635_4426_1_151 P) (ec91635_4426_1_1187 P) (ec91635_4426_1_1462 P)

theorem ec91635_4426_1_1483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec91635_4426_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_111 ec91635_4426_1_52) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_906 ec91635_4426_1_1101) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1271 P ec91635_4426_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_111 ec91635_4426_1_52) ec91635_4426_1_906 ec91635_4426_1_1101 (ec91635_4426_1_1265 P ec91635_4426_1_549 ec91635_4426_1_61 (ec91635_4426_1_1255 P) (ec91635_4426_1_1355 P)) (ec91635_4426_1_1417 P)

theorem ec91635_4426_1_1484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_906 ec91635_4426_1_1101) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1483 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 65) (nat_lit 1) (nat_lit 5) (nat_lit 13) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec91635_4426_1_1490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_151 P))) (Nat.mul (nat_lit 65536) ec91635_4426_1_840) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1275 P (ec91635_4426_1_151 P) ec91635_4426_1_840 (nat_lit 65536) (ec91635_4426_1_1476 P)

theorem ec91635_4426_1_1491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_382 P) ec91635_4426_1_848 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_151 P) (ec91635_4426_1_382 P)) (Nat.add ec91635_4426_1_834 ec91635_4426_1_848) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1272 P (ec91635_4426_1_151 P) (ec91635_4426_1_382 P) ec91635_4426_1_834 ec91635_4426_1_848 (ec91635_4426_1_1477 P)

theorem ec91635_4426_1_1493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_478 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_440) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_440 (ec91635_4426_1_478 P) (ec91635_4426_1_1176 P) (ec91635_4426_1_1478 P)

theorem ec91635_4426_1_1494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_478 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_440) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_440 (ec91635_4426_1_478 P) (ec91635_4426_1_1176 P) (ec91635_4426_1_1478 P)

theorem ec91635_4426_1_1495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_440 (ec91635_4426_1_1176 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_440 (ec91635_4426_1_478 P) (ec91635_4426_1_1176 P) (ec91635_4426_1_1478 P)

theorem ec91635_4426_1_1499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 52428799)) ec91635_4426_1_1171) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1171 Bool.false (nat_lit 52428799) (ec91635_4426_1_1484 P)

theorem ec91635_4426_1_1504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.add ec91635_4426_1_852 ec91635_4426_1_940) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1376 P (ec91635_4426_1_1390 P)

theorem ec91635_4426_1_1507 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_121 P ec91635_4426_1_148) ec91635_4426_1_944 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_151 P)) (ec91635_4426_1_121 P ec91635_4426_1_148) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_847 ec91635_4426_1_944) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1274 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_151 P)) (ec91635_4426_1_121 P ec91635_4426_1_148) ec91635_4426_1_847 ec91635_4426_1_944 (ec91635_4426_1_1490 P)

theorem ec91635_4426_1_1512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) ec91635_4426_1_51 ec91635_4426_1_874 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_478 P) ec91635_4426_1_51) (Nat.add ec91635_4426_1_822 ec91635_4426_1_874) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1272 P (ec91635_4426_1_478 P) ec91635_4426_1_51 ec91635_4426_1_822 ec91635_4426_1_874 (ec91635_4426_1_1493 P)

theorem ec91635_4426_1_1513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_460 P) ec91635_4426_1_1046 → @Eq.{1} Real (ec91635_4426_1_478 P) (ec91635_4426_1_460 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_823 ec91635_4426_1_1046) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1271 P (ec91635_4426_1_478 P) (ec91635_4426_1_460 P) ec91635_4426_1_823 ec91635_4426_1_1046 (ec91635_4426_1_1494 P)

theorem ec91635_4426_1_1514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_364 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_426) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_426 (ec91635_4426_1_364 P) (ec91635_4426_1_1155 P) (ec91635_4426_1_1495 P)

theorem ec91635_4426_1_1515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_426 (ec91635_4426_1_1155 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_426 (ec91635_4426_1_364 P) (ec91635_4426_1_1155 P) (ec91635_4426_1_1495 P)

theorem ec91635_4426_1_1516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_364 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_426) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_426 (ec91635_4426_1_364 P) (ec91635_4426_1_1155 P) (ec91635_4426_1_1495 P)

theorem ec91635_4426_1_1518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) ec91635_4426_1_1183 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1124 P) (Nat.add ec91635_4426_1_1107 ec91635_4426_1_1183) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1128 P ec91635_4426_1_1107 ec91635_4426_1_1183 Bool.true Bool.false (ec91635_4426_1_1504 P)

theorem ec91635_4426_1_1524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec91635_4426_1_364 P))) (Nat.mul (nat_lit 256) ec91635_4426_1_819) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1275 P (ec91635_4426_1_364 P) ec91635_4426_1_819 (nat_lit 256) (ec91635_4426_1_1516 P)

theorem ec91635_4426_1_1525 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_170 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_409) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_409 (ec91635_4426_1_170 P) (ec91635_4426_1_1139 P) (ec91635_4426_1_1515 P)

theorem ec91635_4426_1_1526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_409 (ec91635_4426_1_1139 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_409 (ec91635_4426_1_170 P) (ec91635_4426_1_1139 P) (ec91635_4426_1_1515 P)

theorem ec91635_4426_1_1527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_170 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_409) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_409 (ec91635_4426_1_170 P) (ec91635_4426_1_1139 P) (ec91635_4426_1_1515 P)

theorem ec91635_4426_1_1539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_100 ec91635_4426_1_55) (Nat.add ec91635_4426_1_891 ec91635_4426_1_895) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1419 P (ec91635_4426_1_1374 P)

theorem ec91635_4426_1_1540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_56 P) ec91635_4426_1_789 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_381 P) (ec91635_4426_1_56 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_827 ec91635_4426_1_789) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1274 P (ec91635_4426_1_381 P) (ec91635_4426_1_56 P) ec91635_4426_1_827 ec91635_4426_1_789 (ec91635_4426_1_1524 P)

theorem ec91635_4426_1_1541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_56 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_390) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_390 (ec91635_4426_1_56 P) (ec91635_4426_1_1112 P) (ec91635_4426_1_1526 P)

theorem ec91635_4426_1_1542 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_390 (ec91635_4426_1_1112 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_390 (ec91635_4426_1_56 P) (ec91635_4426_1_1112 P) (ec91635_4426_1_1526 P)

theorem ec91635_4426_1_1543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_56 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_390) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_390 (ec91635_4426_1_56 P) (ec91635_4426_1_1112 P) (ec91635_4426_1_1526 P)

theorem ec91635_4426_1_1549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec91635_4426_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_104 ec91635_4426_1_61) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_897 ec91635_4426_1_1099) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1393 P (ec91635_4426_1_1418 P)

theorem ec91635_4426_1_1550 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_897 ec91635_4426_1_1099) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1549 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 195) (nat_lit 1) (nat_lit 3) (nat_lit 65) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec91635_4426_1_1553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_116 P) ec91635_4426_1_777 → @Eq.{1} Real (ec91635_4426_1_116 P) (ec91635_4426_1_56 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_795 ec91635_4426_1_777) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1273 P (ec91635_4426_1_56 P) (ec91635_4426_1_116 P) ec91635_4426_1_795 ec91635_4426_1_777 (ec91635_4426_1_1541 P)

theorem ec91635_4426_1_1554 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_369 (ec91635_4426_1_1079 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_369 (ec91635_4426_1_116 P) (ec91635_4426_1_1079 P) (ec91635_4426_1_1542 P)

theorem ec91635_4426_1_1555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_116 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_369) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_369 (ec91635_4426_1_116 P) (ec91635_4426_1_1079 P) (ec91635_4426_1_1542 P)

theorem ec91635_4426_1_1556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_116 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_369) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_369 (ec91635_4426_1_116 P) (ec91635_4426_1_1079 P) (ec91635_4426_1_1542 P)

theorem ec91635_4426_1_1566 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 52428799)) ec91635_4426_1_1163) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1163 Bool.false (nat_lit 52428799) (ec91635_4426_1_1550 P)

theorem ec91635_4426_1_1568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_116 P))) (Nat.mul (nat_lit 65536) ec91635_4426_1_782) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1275 P (ec91635_4426_1_116 P) ec91635_4426_1_782 (nat_lit 65536) (ec91635_4426_1_1556 P)

theorem ec91635_4426_1_1569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_89 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_345) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_345 (ec91635_4426_1_89 P) (ec91635_4426_1_1021 P) (ec91635_4426_1_1554 P)

theorem ec91635_4426_1_1570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_345 (ec91635_4426_1_1021 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_345 (ec91635_4426_1_89 P) (ec91635_4426_1_1021 P) (ec91635_4426_1_1554 P)

theorem ec91635_4426_1_1571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_89 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_345) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_345 (ec91635_4426_1_89 P) (ec91635_4426_1_1021 P) (ec91635_4426_1_1554 P)

theorem ec91635_4426_1_1581 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_89 P))) (Nat.mul (nat_lit 65536) ec91635_4426_1_756) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1275 P (ec91635_4426_1_89 P) ec91635_4426_1_756 (nat_lit 65536) (ec91635_4426_1_1569 P)

theorem ec91635_4426_1_1582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_295 P) ec91635_4426_1_950 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_189 P) (ec91635_4426_1_295 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_791 ec91635_4426_1_950) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1274 P (ec91635_4426_1_189 P) (ec91635_4426_1_295 P) ec91635_4426_1_791 ec91635_4426_1_950 (ec91635_4426_1_1568 P)

theorem ec91635_4426_1_1583 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_326 (ec91635_4426_1_963 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_326 (ec91635_4426_1_90 P) (ec91635_4426_1_963 P) (ec91635_4426_1_1570 P)

theorem ec91635_4426_1_1584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_90 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_326) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_326 (ec91635_4426_1_90 P) (ec91635_4426_1_963 P) (ec91635_4426_1_1570 P)

theorem ec91635_4426_1_1585 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_90 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_326) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_326 (ec91635_4426_1_90 P) (ec91635_4426_1_963 P) (ec91635_4426_1_1570 P)

theorem ec91635_4426_1_1594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_153 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_300) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_300 (ec91635_4426_1_153 P) (ec91635_4426_1_922 P) (ec91635_4426_1_1583 P)

theorem ec91635_4426_1_1595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_153 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_300) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_300 (ec91635_4426_1_153 P) (ec91635_4426_1_922 P) (ec91635_4426_1_1583 P)

theorem ec91635_4426_1_1596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_300 (ec91635_4426_1_922 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_300 (ec91635_4426_1_153 P) (ec91635_4426_1_922 P) (ec91635_4426_1_1583 P)

theorem ec91635_4426_1_1597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_257 P) ec91635_4426_1_939 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_139 P) (ec91635_4426_1_257 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_778 ec91635_4426_1_939) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1274 P (ec91635_4426_1_139 P) (ec91635_4426_1_257 P) ec91635_4426_1_778 ec91635_4426_1_939 (ec91635_4426_1_1581 P)

theorem ec91635_4426_1_1598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) ec91635_4426_1_148 ec91635_4426_1_637 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_90 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_747 ec91635_4426_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1272 P (ec91635_4426_1_90 P) ec91635_4426_1_148 ec91635_4426_1_747 ec91635_4426_1_637 (ec91635_4426_1_1584 P)

theorem ec91635_4426_1_1599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_153 P) ec91635_4426_1_734 → @Eq.{1} Real (ec91635_4426_1_153 P) (ec91635_4426_1_90 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_742 ec91635_4426_1_734) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1273 P (ec91635_4426_1_90 P) (ec91635_4426_1_153 P) ec91635_4426_1_742 ec91635_4426_1_734 (ec91635_4426_1_1585 P)

theorem ec91635_4426_1_1611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_153 P))) (Nat.mul (nat_lit 65536) ec91635_4426_1_736) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1275 P (ec91635_4426_1_153 P) ec91635_4426_1_736 (nat_lit 65536) (ec91635_4426_1_1595 P)

theorem ec91635_4426_1_1612 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_105 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_286) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_286 (ec91635_4426_1_105 P) (ec91635_4426_1_865 P) (ec91635_4426_1_1596 P)

theorem ec91635_4426_1_1613 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_105 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_286) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_286 (ec91635_4426_1_105 P) (ec91635_4426_1_865 P) (ec91635_4426_1_1596 P)

theorem ec91635_4426_1_1614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_286 (ec91635_4426_1_865 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_286 (ec91635_4426_1_105 P) (ec91635_4426_1_865 P) (ec91635_4426_1_1596 P)

theorem ec91635_4426_1_1627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_29 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_235 (ec91635_4426_1_29 P) (ec91635_4426_1_776 P) (ec91635_4426_1_1614 P)

theorem ec91635_4426_1_1628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_235 (ec91635_4426_1_776 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_235 (ec91635_4426_1_29 P) (ec91635_4426_1_776 P) (ec91635_4426_1_1614 P)

theorem ec91635_4426_1_1629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_29 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_235 (ec91635_4426_1_29 P) (ec91635_4426_1_776 P) (ec91635_4426_1_1614 P)

theorem ec91635_4426_1_1630 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) ec91635_4426_1_148 ec91635_4426_1_637 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_105 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_727 ec91635_4426_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1272 P (ec91635_4426_1_105 P) ec91635_4426_1_148 ec91635_4426_1_727 ec91635_4426_1_637 (ec91635_4426_1_1613 P)

theorem ec91635_4426_1_1631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_170 P) ec91635_4426_1_804 → @Eq.{1} Real (ec91635_4426_1_170 P) (ec91635_4426_1_105 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_720 ec91635_4426_1_804) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1273 P (ec91635_4426_1_105 P) (ec91635_4426_1_170 P) ec91635_4426_1_720 ec91635_4426_1_804 (ec91635_4426_1_1612 P)

theorem ec91635_4426_1_1632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_314 P) ec91635_4426_1_934 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_210 P) (ec91635_4426_1_314 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_741 ec91635_4426_1_934) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1274 P (ec91635_4426_1_210 P) (ec91635_4426_1_314 P) ec91635_4426_1_741 ec91635_4426_1_934 (ec91635_4426_1_1611 P)

theorem ec91635_4426_1_1635 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_206) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_206 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_684 P) (ec91635_4426_1_1628 P)

theorem ec91635_4426_1_1636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_206 (ec91635_4426_1_684 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_206 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_684 P) (ec91635_4426_1_1628 P)

theorem ec91635_4426_1_1637 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_206) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_206 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_684 P) (ec91635_4426_1_1628 P)

theorem ec91635_4426_1_1640 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) ec91635_4426_1_148 ec91635_4426_1_637 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_29 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_704 ec91635_4426_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1272 P (ec91635_4426_1_29 P) ec91635_4426_1_148 ec91635_4426_1_704 ec91635_4426_1_637 (ec91635_4426_1_1627 P)

theorem ec91635_4426_1_1643 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_105 P) ec91635_4426_1_727 → @LE.le.{0} Real Real.instLE (ec91635_4426_1_29 P) (ec91635_4426_1_105 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_712 ec91635_4426_1_727) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1278 P (ec91635_4426_1_29 P) (ec91635_4426_1_105 P) ec91635_4426_1_712 ec91635_4426_1_727 (ec91635_4426_1_1629 P)

theorem ec91635_4426_1_1653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_98 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_137) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_137 (ec91635_4426_1_98 P) (ec91635_4426_1_539 P) (ec91635_4426_1_1636 P)

theorem ec91635_4426_1_1654 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_137 (ec91635_4426_1_539 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_137 (ec91635_4426_1_98 P) (ec91635_4426_1_539 P) (ec91635_4426_1_1636 P)

theorem ec91635_4426_1_1655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_98 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_137) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_137 (ec91635_4426_1_98 P) (ec91635_4426_1_539 P) (ec91635_4426_1_1636 P)

theorem ec91635_4426_1_1656 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_89 P) ec91635_4426_1_751 → @Eq.{1} Real (ec91635_4426_1_89 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_694 ec91635_4426_1_751) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1273 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) (ec91635_4426_1_89 P) ec91635_4426_1_694 ec91635_4426_1_751 (ec91635_4426_1_1635 P)

theorem ec91635_4426_1_1662 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_37 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_84 (ec91635_4426_1_37 P) ec91635_4426_1_495 (ec91635_4426_1_1654 P)

theorem ec91635_4426_1_1663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (ec91635_4426_1_37 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_84 (ec91635_4426_1_37 P) ec91635_4426_1_495 (ec91635_4426_1_1654 P)

theorem ec91635_4426_1_1664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_84 ec91635_4426_1_495 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_84 (ec91635_4426_1_37 P) ec91635_4426_1_495 (ec91635_4426_1_1654 P)

theorem ec91635_4426_1_1665 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) ec91635_4426_1_148 ec91635_4426_1_637 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_98 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_678 ec91635_4426_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1272 P (ec91635_4426_1_98 P) ec91635_4426_1_148 ec91635_4426_1_678 ec91635_4426_1_637 (ec91635_4426_1_1653 P)

theorem ec91635_4426_1_1666 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec91635_4426_1_691 → @LE.le.{0} Real Real.instLE (ec91635_4426_1_98 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_682 ec91635_4426_1_691) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1278 P (ec91635_4426_1_98 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) ec91635_4426_1_682 ec91635_4426_1_691 (ec91635_4426_1_1655 P)

theorem ec91635_4426_1_1677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_478 P) ec91635_4426_1_51) (Nat.add ec91635_4426_1_822 ec91635_4426_1_874) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1512 P (ec91635_4426_1_1409 P)

theorem ec91635_4426_1_1678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) ec91635_4426_1_27 ec91635_4426_1_246 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1267 P ec91635_4426_1_27 ec91635_4426_1_371 ec91635_4426_1_246 (ec91635_4426_1_1664 P)

theorem ec91635_4426_1_1679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) ec91635_4426_1_371 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 ec91635_4426_1_27) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P ec91635_4426_1_27 ec91635_4426_1_371 ec91635_4426_1_246 (ec91635_4426_1_1664 P)

theorem ec91635_4426_1_1680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_371) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 ec91635_4426_1_27) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P ec91635_4426_1_27 ec91635_4426_1_371 ec91635_4426_1_246 (ec91635_4426_1_1664 P)

theorem ec91635_4426_1_1681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec91635_4426_1_37 P))) (Nat.mul (nat_lit 256) ec91635_4426_1_666) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1275 P (ec91635_4426_1_37 P) ec91635_4426_1_666 (nat_lit 256) (ec91635_4426_1_1662 P)

theorem ec91635_4426_1_1684 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) ec91635_4426_1_148 ec91635_4426_1_637 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_37 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_661 ec91635_4426_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1272 P (ec91635_4426_1_37 P) ec91635_4426_1_148 ec91635_4426_1_661 ec91635_4426_1_637 (ec91635_4426_1_1663 P)

theorem ec91635_4426_1_1694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) ec91635_4426_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_582 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1269 P (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 278755061452046277553586470688294823917795200)) (ec91635_4426_1_1678 P)

theorem ec91635_4426_1_1695 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91635_4426_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_4426_1_582 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1265 P (nat_lit 1) ec91635_4426_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 278755061452046277553586470688294823917795200)) (ec91635_4426_1_1678 P)

theorem ec91635_4426_1_1696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 948) ec91635_4426_1_371) (Nat.mul (nat_lit 948) ec91635_4426_1_627) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1301 P (nat_lit 948) (ec91635_4426_1_1679 P)

theorem ec91635_4426_1_1697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec91635_4426_1_371) (Nat.mul (nat_lit 8) ec91635_4426_1_627) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1301 P (nat_lit 8) (ec91635_4426_1_1679 P)

theorem ec91635_4426_1_1698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec91635_4426_1_371) (Nat.mul (nat_lit 595) ec91635_4426_1_627) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1301 P (nat_lit 595) (ec91635_4426_1_1679 P)

theorem ec91635_4426_1_1699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91635_4426_1_371)) (Nat.mul (nat_lit 100) ec91635_4426_1_636) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1275 P ec91635_4426_1_371 ec91635_4426_1_636 (nat_lit 100) (ec91635_4426_1_1680 P)

theorem ec91635_4426_1_1700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec91635_4426_1_371) (Nat.mul (nat_lit 406) ec91635_4426_1_627) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1301 P (nat_lit 406) (ec91635_4426_1_1679 P)

theorem ec91635_4426_1_1701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_364 P) ec91635_4426_1_818 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_80 P) (ec91635_4426_1_364 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_681 ec91635_4426_1_818) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1274 P (ec91635_4426_1_80 P) (ec91635_4426_1_364 P) ec91635_4426_1_681 ec91635_4426_1_818 (ec91635_4426_1_1681 P)

theorem ec91635_4426_1_1705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_382 P) (ec91635_4426_1_124 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_846 ec91635_4426_1_863) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1472 P (ec91635_4426_1_1453 P)

theorem ec91635_4426_1_1706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_846 ec91635_4426_1_863) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1705 P (ec91635_4426_1_296 P)

theorem ec91635_4426_1_1718 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec91635_4426_1_97) (Nat.mul (nat_lit 70) ec91635_4426_1_606) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1299 P (nat_lit 70) (ec91635_4426_1_1694 P)

theorem ec91635_4426_1_1719 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec91635_4426_1_97)) (Nat.mul (nat_lit 18446744073709551616) ec91635_4426_1_595) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1275 P ec91635_4426_1_97 ec91635_4426_1_595 (nat_lit 18446744073709551616) (ec91635_4426_1_1695 P)

theorem ec91635_4426_1_1720 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91635_4426_1_97) (Nat.mul (nat_lit 1048576) ec91635_4426_1_606) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1299 P (nat_lit 1048576) (ec91635_4426_1_1694 P)

theorem ec91635_4426_1_1725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) ec91635_4426_1_146 ec91635_4426_1_631 → @LT.lt.{0} Real Real.instLT ec91635_4426_1_392 ec91635_4426_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_658 ec91635_4426_1_631) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1274 P ec91635_4426_1_392 ec91635_4426_1_146 ec91635_4426_1_658 ec91635_4426_1_631 (ec91635_4426_1_1699 P)

theorem ec91635_4426_1_1727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 52428799)) ec91635_4426_1_1053) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1053 Bool.false (nat_lit 52428799) (ec91635_4426_1_1706 P)

theorem ec91635_4426_1_1730 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_97 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add (nat_lit 0) ec91635_4426_1_606) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1274 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_4426_1_97 (nat_lit 0) ec91635_4426_1_606 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91635_4426_1_1266 P)) (ec91635_4426_1_1694 P)

theorem ec91635_4426_1_1731 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add (nat_lit 0) ec91635_4426_1_606) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1730 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec91635_4426_1_1732 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_151 P) (ec91635_4426_1_382 P)) (Nat.add ec91635_4426_1_834 ec91635_4426_1_848) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1491 P (ec91635_4426_1_1463 P)

theorem ec91635_4426_1_1734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (ec91635_4426_1_364 P) ec91635_4426_1_818 → @LT.lt.{0} Real Real.instLT ec91635_4426_1_144 (ec91635_4426_1_364 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_619 ec91635_4426_1_818) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1274 P ec91635_4426_1_144 (ec91635_4426_1_364 P) ec91635_4426_1_619 ec91635_4426_1_818 (ec91635_4426_1_1719 P)

theorem ec91635_4426_1_1735 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec91635_4426_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec91635_4426_1_100 ec91635_4426_1_55) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_873 ec91635_4426_1_1089) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1424 P (ec91635_4426_1_1539 P)

theorem ec91635_4426_1_1736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_873 ec91635_4426_1_1089) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1735 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 390) (nat_lit 1) (nat_lit 2) (nat_lit 195) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

theorem ec91635_4426_1_1744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1157 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1065 ec91635_4426_1_1157) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1065 ec91635_4426_1_1157 Bool.false Bool.false (ec91635_4426_1_1727 P)

theorem ec91635_4426_1_1745 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 69688765363011569384353149017188186318213119)) ec91635_4426_1_628) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_628 Bool.true (nat_lit 69688765363011569384353149017188186318213119) (ec91635_4426_1_1731 P)

theorem ec91635_4426_1_1747 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 52428799)) ec91635_4426_1_1156) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1156 Bool.false (nat_lit 52428799) (ec91635_4426_1_1736 P)

theorem ec91635_4426_1_1753 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_935 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_671 ec91635_4426_1_935) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_671 ec91635_4426_1_935 Bool.true Bool.true (ec91635_4426_1_1745 P)

theorem ec91635_4426_1_1756 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91635_4426_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 948) ec91635_4426_1_371) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_913 ec91635_4426_1_656) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1278 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91635_4426_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 948) ec91635_4426_1_371) ec91635_4426_1_913 ec91635_4426_1_656 (ec91635_4426_1_1275 P ec91635_4426_1_52 ec91635_4426_1_912 (nat_lit 256) (ec91635_4426_1_1265 P ec91635_4426_1_561 ec91635_4426_1_52 (ec91635_4426_1_1258 P) (ec91635_4426_1_1268 P))) (ec91635_4426_1_1696 P)

theorem ec91635_4426_1_1757 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_913 ec91635_4426_1_656) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1756 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 13) (nat_lit 256) (nat_lit 947) (nat_lit 948) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).2

theorem ec91635_4426_1_1768 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 204799)) ec91635_4426_1_1039) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1039 Bool.false (nat_lit 204799) (ec91635_4426_1_1757 P)

theorem ec91635_4426_1_1771 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 75407026172770413035079308209041454827065068762164) ec91635_4426_1_551 (ec91635_4426_1_1311 P)) (ec91635_4426_1_685 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_4426_1_551 ec91635_4426_1_68) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1314 P ec91635_4426_1_68 (ec91635_4426_1_685 P) (ec91635_4426_1_554 P) (ec91635_4426_1_1762 P)

theorem ec91635_4426_1_1779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1188 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1045 ec91635_4426_1_1188) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1045 ec91635_4426_1_1188 Bool.false Bool.true (ec91635_4426_1_1768 P)

theorem ec91635_4426_1_1785 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_685 P))) ec91635_4426_1_600 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1325 P (ec91635_4426_1_685 P) ec91635_4426_1_600 (ec91635_4426_1_1771 P)

theorem ec91635_4426_1_1788 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91635_4426_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec91635_4426_1_371) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_908 ec91635_4426_1_663) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1278 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec91635_4426_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec91635_4426_1_371) ec91635_4426_1_908 ec91635_4426_1_663 (ec91635_4426_1_1275 P ec91635_4426_1_57 ec91635_4426_1_903 (nat_lit 256) (ec91635_4426_1_1265 P ec91635_4426_1_542 ec91635_4426_1_57 (ec91635_4426_1_1252 P) (ec91635_4426_1_1358 P))) (ec91635_4426_1_1700 P)

theorem ec91635_4426_1_1789 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_908 ec91635_4426_1_663) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1788 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).2

theorem ec91635_4426_1_1799 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec91635_4426_1_695 P))) (Nat.mul (nat_lit 256) ec91635_4426_1_600) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1324 P (ec91635_4426_1_695 P) ec91635_4426_1_600 (nat_lit 256) (ec91635_4426_1_1785 P)

theorem ec91635_4426_1_1801 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 204799)) ec91635_4426_1_1026) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1026 Bool.false (nat_lit 204799) (ec91635_4426_1_1789 P)

theorem ec91635_4426_1_1804 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE ec91635_4426_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec91635_4426_1_371) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_901 ec91635_4426_1_667) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1382 P (ec91635_4426_1_1698 P)

theorem ec91635_4426_1_1806 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_901 ec91635_4426_1_667) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1804 P ec91635_4426_1_258.2

theorem ec91635_4426_1_1813 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1313 P) (ec91635_4426_1_119 P) ec91635_4426_1_820 → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_715 P) (ec91635_4426_1_119 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1313 P) (Nat.add ec91635_4426_1_621 ec91635_4426_1_820) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1326 P (ec91635_4426_1_715 P) (ec91635_4426_1_119 P) ec91635_4426_1_621 ec91635_4426_1_820 (ec91635_4426_1_1799 P)

theorem ec91635_4426_1_1816 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1172 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1036 ec91635_4426_1_1172) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1036 ec91635_4426_1_1172 Bool.false Bool.false (ec91635_4426_1_1801 P)

theorem ec91635_4426_1_1817 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 204799)) ec91635_4426_1_1018) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1018 Bool.false (nat_lit 204799) (ec91635_4426_1_1806 P)

theorem ec91635_4426_1_1818 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real ec91635_4426_1_62 ec91635_4426_1_371 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_889 ec91635_4426_1_627) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1404 P (ec91635_4426_1_1679 P)

theorem ec91635_4426_1_1819 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_889 ec91635_4426_1_627) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1818 P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

theorem ec91635_4426_1_1824 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_381 P) (ec91635_4426_1_56 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_827 ec91635_4426_1_789) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1540 P (ec91635_4426_1_1543 P)

theorem ec91635_4426_1_1831 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 52428799)) ec91635_4426_1_1006) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1006 Bool.false (nat_lit 52428799) (ec91635_4426_1_1819 P)

theorem ec91635_4426_1_1833 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1211 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1033 ec91635_4426_1_1211) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1033 ec91635_4426_1_1211 Bool.false Bool.false (ec91635_4426_1_1817 P)

theorem ec91635_4426_1_1842 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1167 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1012 ec91635_4426_1_1167) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1012 ec91635_4426_1_1167 Bool.false Bool.false (ec91635_4426_1_1831 P)

theorem ec91635_4426_1_1845 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_116 P) (ec91635_4426_1_56 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_795 ec91635_4426_1_777) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1553 P (ec91635_4426_1_1555 P)

theorem ec91635_4426_1_1846 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_795 ec91635_4426_1_777) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1845 P (ec91635_4426_1_91 P)

theorem ec91635_4426_1_1847 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_703 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_478 P) ec91635_4426_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_864 ec91635_4426_1_1052) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1438 P (ec91635_4426_1_1677 P)

theorem ec91635_4426_1_1850 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 14757170078986272767999)) ec91635_4426_1_1005) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1005 Bool.false (nat_lit 14757170078986272767999) (ec91635_4426_1_1846 P)

theorem ec91635_4426_1_1851 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_703 P) ec91635_4426_1_393) (Nat.add ec91635_4426_1_862 ec91635_4426_1_669) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1437 P (ec91635_4426_1_1697 P)

theorem ec91635_4426_1_1856 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_997 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1013 ec91635_4426_1_997) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1013 ec91635_4426_1_997 Bool.false Bool.false (ec91635_4426_1_1850 P)

theorem ec91635_4426_1_1860 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_170 P) (ec91635_4426_1_105 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_720 ec91635_4426_1_804) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1631 P (ec91635_4426_1_1525 P)

theorem ec91635_4426_1_1861 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_720 ec91635_4426_1_804) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1860 P (ec91635_4426_1_142 P)

theorem ec91635_4426_1_1864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 52428799)) ec91635_4426_1_989) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_989 Bool.false (nat_lit 52428799) (ec91635_4426_1_1861 P)

theorem ec91635_4426_1_1878 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_153 P) (ec91635_4426_1_90 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_742 ec91635_4426_1_734) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1599 P (ec91635_4426_1_1594 P)

theorem ec91635_4426_1_1879 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_742 ec91635_4426_1_734) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1878 P (ec91635_4426_1_113 P)

theorem ec91635_4426_1_1883 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_4426_1_170 P)) (ec91635_4426_1_591 ec91635_4426_1_409) → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (Nat.add (Nat.add ec91635_4426_1_1347 ec91635_4426_1_1350) (Nat.mul (Nat.succ n) (Nat.add (ec91635_4426_1_591 ec91635_4426_1_409) (Nat.add ec91635_4426_1_862 ec91635_4426_1_669))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (Nat.add ec91635_4426_1_1347 ec91635_4426_1_1350) Bool.true → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_849 P) (ec91635_4426_1_170 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P) (Nat.add ec91635_4426_1_1347 ec91635_4426_1_1350) (ec91635_4426_1_849 P) (ec91635_4426_1_170 P) (Nat.add ec91635_4426_1_862 ec91635_4426_1_669) (ec91635_4426_1_591 ec91635_4426_1_409) (ec91635_4426_1_1851 P)

theorem ec91635_4426_1_1884 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_80 P) (ec91635_4426_1_364 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_681 ec91635_4426_1_818) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1701 P (ec91635_4426_1_1514 P)

theorem ec91635_4426_1_1888 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 225176545394687999)) ec91635_4426_1_973) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_973 Bool.false (nat_lit 225176545394687999) (ec91635_4426_1_1879 P)

theorem ec91635_4426_1_1891 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_89 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_694 ec91635_4426_1_751) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1656 P (ec91635_4426_1_1571 P)

theorem ec91635_4426_1_1892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_694 ec91635_4426_1_751) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1891 P (ec91635_4426_1_49 P)

theorem ec91635_4426_1_1893 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (ec91635_4426_1_478 P) (ec91635_4426_1_460 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_823 ec91635_4426_1_1046) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1513 P (ec91635_4426_1_1732 P)

theorem ec91635_4426_1_1894 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91635_4426_1_144 (ec91635_4426_1_364 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_619 ec91635_4426_1_818) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1734 P (ec91635_4426_1_1514 P)

theorem ec91635_4426_1_1895 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 3435921407999)) ec91635_4426_1_964) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_964 Bool.false (nat_lit 3435921407999) (ec91635_4426_1_1892 P)

theorem ec91635_4426_1_1899 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91635_4426_1_29 P) (ec91635_4426_1_105 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_712 ec91635_4426_1_727) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1643 P (ec91635_4426_1_1613 P)

theorem ec91635_4426_1_1900 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_712 ec91635_4426_1_727) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1899 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.n_lo P)

theorem ec91635_4426_1_1901 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1164 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_971 ec91635_4426_1_1164) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_971 ec91635_4426_1_1164 Bool.false Bool.false (ec91635_4426_1_1895 P)

theorem ec91635_4426_1_1903 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 52427999)) ec91635_4426_1_956) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_956 Bool.false (nat_lit 52427999) (ec91635_4426_1_1900 P)

theorem ec91635_4426_1_1906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_983 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_961 ec91635_4426_1_983) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_961 ec91635_4426_1_983 Bool.false Bool.false (ec91635_4426_1_1903 P)

theorem ec91635_4426_1_1911 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_90 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_747 ec91635_4426_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1598 P (ec91635_4426_1_1720 P)

theorem ec91635_4426_1_1912 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91635_4426_1_98 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_682 ec91635_4426_1_691) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1666 P (ec91635_4426_1_1637 P)

theorem ec91635_4426_1_1913 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_682 ec91635_4426_1_691) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1912 P (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K_lo P)

theorem ec91635_4426_1_1915 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 3435921407999)) ec91635_4426_1_943) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_943 Bool.false (nat_lit 3435921407999) (ec91635_4426_1_1913 P)

theorem ec91635_4426_1_1920 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_105 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_727 ec91635_4426_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1630 P (ec91635_4426_1_1720 P)

theorem ec91635_4426_1_1921 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1036 ec91635_4426_1_1172) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1816 P (ec91635_4426_1_1499 P)

theorem ec91635_4426_1_1923 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1154 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_948 ec91635_4426_1_1154) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_948 ec91635_4426_1_1154 Bool.false Bool.false (ec91635_4426_1_1915 P)

theorem ec91635_4426_1_1927 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_29 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_704 ec91635_4426_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1640 P (ec91635_4426_1_1720 P)

theorem ec91635_4426_1_1930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_98 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_678 ec91635_4426_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1665 P (ec91635_4426_1_1720 P)

theorem ec91635_4426_1_1931 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_4426_1_1266 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_4426_1_37 P) ec91635_4426_1_148) (Nat.add ec91635_4426_1_661 ec91635_4426_1_637) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1684 P (ec91635_4426_1_1720 P)

theorem ec91635_4426_1_1935 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91635_4426_1_392 ec91635_4426_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_658 ec91635_4426_1_631) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1725 P (ec91635_4426_1_1718 P)

theorem ec91635_4426_1_1936 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_658 ec91635_4426_1_631) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1935 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

theorem ec91635_4426_1_1938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 8710143)) ec91635_4426_1_927) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_927 Bool.true (nat_lit 8710143) (ec91635_4426_1_1936 P)

theorem ec91635_4426_1_1941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1012 ec91635_4426_1_1167) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1842 P (ec91635_4426_1_1566 P)

theorem ec91635_4426_1_1946 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1065 ec91635_4426_1_1157) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1744 P (ec91635_4426_1_1747 P)

theorem ec91635_4426_1_1950 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1205 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1208 ec91635_4426_1_1205) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1208 ec91635_4426_1_1205 Bool.false Bool.false (ec91635_4426_1_1946 P)

theorem ec91635_4426_1_1952 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (Nat.add (Nat.add ec91635_4426_1_1347 ec91635_4426_1_1350) (Nat.mul (Nat.succ n) (Nat.add (ec91635_4426_1_591 ec91635_4426_1_409) (Nat.add ec91635_4426_1_862 ec91635_4426_1_669))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (Nat.add ec91635_4426_1_1347 ec91635_4426_1_1350) Bool.true → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_849 P) (ec91635_4426_1_170 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1883 P (ec91635_4426_1_1527 P)

theorem ec91635_4426_1_1953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (Nat.add (Nat.add ec91635_4426_1_1347 ec91635_4426_1_1350) (Nat.mul (Nat.succ (nat_lit 52428799)) (Nat.add (ec91635_4426_1_591 ec91635_4426_1_409) (Nat.add ec91635_4426_1_862 ec91635_4426_1_669))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (Nat.add ec91635_4426_1_1347 ec91635_4426_1_1350) Bool.true → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_849 P) (ec91635_4426_1_170 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1952 P (nat_lit 52428799)

theorem ec91635_4426_1_1954 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 278755061452046277553586470688294823917795200) ec91635_4426_1_582 (ec91635_4426_1_1263 P)) (Nat.add ec91635_4426_1_1347 ec91635_4426_1_1350) Bool.true → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_849 P) (ec91635_4426_1_170 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1953 P (@Eq.refl.{1} Bool Bool.true)

theorem ec91635_4426_1_1980 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91635_4426_1_151 P)) (ec91635_4426_1_121 P ec91635_4426_1_148) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_847 ec91635_4426_1_944) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1507 P (ec91635_4426_1_1920 P)

theorem ec91635_4426_1_1981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_847 ec91635_4426_1_944) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1980 P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91635_4426_1_105 P)).2.1 (ec91635_4426_1_64 P))

theorem ec91635_4426_1_1984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.mul (Nat.succ (nat_lit 799)) ec91635_4426_1_1108) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1277 P ec91635_4426_1_1108 Bool.true (nat_lit 799) (ec91635_4426_1_1981 P)

theorem ec91635_4426_1_1986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_125 P) (ec91635_4426_1_254 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_859 ec91635_4426_1_928) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1471 P (ec91635_4426_1_1931 P)

theorem ec91635_4426_1_1991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1062 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1111 ec91635_4426_1_1062) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1111 ec91635_4426_1_1062 Bool.true Bool.true (ec91635_4426_1_1984 P)

theorem ec91635_4426_1_1996 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_189 P) (ec91635_4426_1_295 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_791 ec91635_4426_1_950) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1582 P (ec91635_4426_1_1911 P)

theorem ec91635_4426_1_2002 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_139 P) (ec91635_4426_1_257 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_778 ec91635_4426_1_939) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1597 P (ec91635_4426_1_1927 P)

theorem ec91635_4426_1_2005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91635_4426_1_210 P) (ec91635_4426_1_314 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_741 ec91635_4426_1_934) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1632 P (ec91635_4426_1_1930 P)

theorem ec91635_4426_1_2016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1013 ec91635_4426_1_997) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1856 P (ec91635_4426_1_1864 P)

theorem ec91635_4426_1_2021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_671 ec91635_4426_1_935) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1753 P (ec91635_4426_1_1938 P)

theorem ec91635_4426_1_2025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1033 ec91635_4426_1_1211) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1833 P (ec91635_4426_1_1921 P)

theorem ec91635_4426_1_2030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1226 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1237 ec91635_4426_1_1226) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1237 ec91635_4426_1_1226 Bool.false Bool.true (ec91635_4426_1_2025 P)

theorem ec91635_4426_1_2033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_961 ec91635_4426_1_983) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1906 P (ec91635_4426_1_1888 P)

theorem ec91635_4426_1_2043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1208 ec91635_4426_1_1205) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1950 P (ec91635_4426_1_1941 P)

theorem ec91635_4426_1_2051 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_971 ec91635_4426_1_1164) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1901 P (ec91635_4426_1_2016 P)

theorem ec91635_4426_1_2053 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1260 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1203 ec91635_4426_1_1260) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1203 ec91635_4426_1_1260 Bool.false Bool.false (ec91635_4426_1_2051 P)

theorem ec91635_4426_1_2054 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_948 ec91635_4426_1_1154) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1923 P (ec91635_4426_1_2033 P)

theorem ec91635_4426_1_2060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1111 ec91635_4426_1_1062) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1991 P (ec91635_4426_1_2021 P)

theorem ec91635_4426_1_2063 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1191 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1189 ec91635_4426_1_1191) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1189 ec91635_4426_1_1191 Bool.true Bool.false (ec91635_4426_1_2060 P)

theorem ec91635_4426_1_2078 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1203 ec91635_4426_1_1260) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2053 P (ec91635_4426_1_2043 P)

theorem ec91635_4426_1_2082 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1189 ec91635_4426_1_1191) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2063 P (ec91635_4426_1_2054 P)

theorem ec91635_4426_1_2083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1312 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1250 ec91635_4426_1_1312) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1250 ec91635_4426_1_1312 Bool.true Bool.false (ec91635_4426_1_2082 P)

theorem ec91635_4426_1_2090 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1250 ec91635_4426_1_1312) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_2083 P (ec91635_4426_1_2078 P)

theorem ec91635_4426_1_2091 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) ec91635_4426_1_1350 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_4426_1_1266 P) (Nat.add ec91635_4426_1_1347 ec91635_4426_1_1350) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91635_4426_1_1270 P ec91635_4426_1_1347 ec91635_4426_1_1350 Bool.true Bool.true (ec91635_4426_1_2090 P)

theorem ec91635_4426_1_2110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), Not (@LE.le.{0} Real Real.instLE (ec91635_4426_1_836 P) (ec91635_4426_1_748 P)) → @LT.lt.{0} Real Real.instLT (ec91635_4426_1_748 P) (ec91635_4426_1_836 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (h : Not (@LE.le.{0} Real Real.instLE (ec91635_4426_1_836 P) (ec91635_4426_1_748 P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec91635_4426_1_836 P) (ec91635_4426_1_748 P) h

section

variable {W : PacketSys (G P.s ℤ)} {z : Fin P.σ.N → Fin P.σ.n → ℤ} (net : Network P T W z)

theorem R_small (i j y x) :
    |(R net i j y x : ℝ)| ≤ exp (P.σ.zeta * height P T i / 4 / P.σ.n) :=
  (((net.leg_good i j).row.mul (net.via_good i).row).mono (by apply le_of_eq; ring)).entry_le y x

theorem ec91635_5525_1_2 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.ABC.Scale.hS (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.σ P)

@[reducible] noncomputable def ec91635_5525_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_26

@[reducible] noncomputable def ec91635_5525_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_26

@[reducible] noncomputable def ec91635_5525_1_39 :
    Nat :=
  ec91635_5525_1_33 (nat_lit 1)

@[reducible] noncomputable def ec91635_5525_1_40 :
    Nat :=
  ec91635_5525_1_37 (nat_lit 1)

@[reducible] noncomputable def ec91635_5525_1_53 :
    Nat :=
  Nat.add (nat_lit 0) ec91635_5525_1_39

@[reducible] noncomputable def ec91635_5525_1_55 :
    Nat :=
  ec91635_5525_1_33 ec91635_5525_1_4

@[reducible] noncomputable def ec91635_5525_1_57 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec91635_5525_1_40

@[reducible] noncomputable def ec91635_5525_1_69 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999999999)) ec91635_5525_1_53

theorem ec91635_5525_1_73 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_11 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91635_5525_1_11 P) ec91635_5525_1_24)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91635_5525_1_11 P) ec91635_5525_1_24)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec91635_5525_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_11 P)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_11 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_11 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91635_5525_1_11 P) ec91635_5525_1_24) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec91635_5525_1_11 P) ec91635_5525_1_24 (@Eq.refl.{1} Bool Bool.true)).2

theorem ec91635_5525_1_79 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_5525_1_35 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)) (ec91635_5525_1_35 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.K P)).1 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.n_lo P)

@[reducible] noncomputable def ec91635_5525_1_85 :
    Nat :=
  Nat.add ec91635_5525_1_57 ec91635_5525_1_55

theorem ec91635_5525_1_102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_35 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_90 P) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_35 P) → @LT.lt.{0} Real Real.instLT (ec91635_5525_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91635_5525_1_35 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_90 P) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec91635_5525_1_35 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec91635_5525_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_35 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_90 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_35 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_35 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_90 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_35 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_35 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_35 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_90 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_35 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_90 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_35 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_90 P)))))))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)

theorem ec91635_5525_1_106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_35 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_90 P) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_35 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_35 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_90 P) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec91635_5525_1_35 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_35 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_35 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91635_5525_1_90 P) → @LE.le.{0} Real Real.instLE (ec91635_5525_1_90 P) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_35 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_90 P)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec91635_5525_1_35 P) (ec91635_5525_1_90 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_35 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91635_5525_1_90 P)))))))))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91635_5525_1_102 P).2.2.2.2

theorem ec91635_5525_1_128 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91635_5525_1_126 P))) (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91635_5525_1_126 P))) (ec91635_5525_1_126 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91635_5525_1_126 P)

theorem ec91635_5525_1_138 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec91635_5525_1_26 ec91635_5525_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec91635_5525_1_26 ec91635_5525_1_129) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40000000004) ec91635_5525_1_26 ec91635_5525_1_129

theorem ec91635_5525_1_139 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec91635_5525_1_26 ec91635_5525_1_129 ec91635_5525_1_26 ec91635_5525_1_129 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40000000004) ec91635_5525_1_26 ec91635_5525_1_129

theorem ec91635_5525_1_140 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec91635_5525_1_26 ec91635_5525_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec91635_5525_1_26 ec91635_5525_1_129) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_26 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40000000004) ec91635_5525_1_26 ec91635_5525_1_129

@[reducible] noncomputable def ec91635_5525_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137

@[reducible] noncomputable def ec91635_5525_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137

@[reducible] noncomputable def ec91635_5525_1_144 :
    Nat :=
  ec91635_5525_1_142 (nat_lit 1)

@[reducible] noncomputable def ec91635_5525_1_145 :
    Nat :=
  ec91635_5525_1_143 (nat_lit 1)

@[reducible] noncomputable def ec91635_5525_1_147 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec91635_5525_1_144

@[reducible] noncomputable def ec91635_5525_1_149 :
    Nat :=
  Nat.add (nat_lit 0) ec91635_5525_1_144

@[reducible] noncomputable def ec91635_5525_1_150 :
    Nat :=
  Nat.mul (nat_lit 69) ec91635_5525_1_145

@[reducible] noncomputable def ec91635_5525_1_152 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_1

@[reducible] noncomputable def ec91635_5525_1_153 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_1

@[reducible] noncomputable def ec91635_5525_1_155 :
    Nat :=
  Nat.add (nat_lit 0) ec91635_5525_1_152

@[reducible] noncomputable def ec91635_5525_1_157 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_29

@[reducible] noncomputable def ec91635_5525_1_158 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_29

@[reducible] noncomputable def ec91635_5525_1_159 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 95756615835456)) ec91635_5525_1_149

@[reducible] noncomputable def ec91635_5525_1_161 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_44

@[reducible] noncomputable def ec91635_5525_1_162 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_44

@[reducible] noncomputable def ec91635_5525_1_163 :
    Nat :=
  ec91635_5525_1_10 ec91635_5525_1_155

@[reducible] noncomputable def ec91635_5525_1_165 :
    Nat :=
  Nat.mul (nat_lit 256) ec91635_5525_1_161

@[reducible] noncomputable def ec91635_5525_1_166 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_54

@[reducible] noncomputable def ec91635_5525_1_167 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_54

@[reducible] noncomputable def ec91635_5525_1_168 :
    Nat :=
  Nat.mul (nat_lit 10) ec91635_5525_1_162

@[reducible] noncomputable def ec91635_5525_1_170 :
    Nat :=
  Nat.mul (nat_lit 594) ec91635_5525_1_167

@[reducible] noncomputable def ec91635_5525_1_171 :
    Nat :=
  Nat.mul (nat_lit 100) ec91635_5525_1_166

@[reducible] noncomputable def ec91635_5525_1_172 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_62

@[reducible] noncomputable def ec91635_5525_1_173 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_62

@[reducible] noncomputable def ec91635_5525_1_176 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_72

@[reducible] noncomputable def ec91635_5525_1_177 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_72

@[reducible] noncomputable def ec91635_5525_1_179 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_77

@[reducible] noncomputable def ec91635_5525_1_180 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_77

@[reducible] noncomputable def ec91635_5525_1_181 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_80

@[reducible] noncomputable def ec91635_5525_1_182 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_80

@[reducible] noncomputable def ec91635_5525_1_184 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_84

@[reducible] noncomputable def ec91635_5525_1_185 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_84

@[reducible] noncomputable def ec91635_5525_1_188 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_91

@[reducible] noncomputable def ec91635_5525_1_189 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_91

@[reducible] noncomputable def ec91635_5525_1_190 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_98

@[reducible] noncomputable def ec91635_5525_1_191 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_98

@[reducible] noncomputable def ec91635_5525_1_193 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_100

@[reducible] noncomputable def ec91635_5525_1_195 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_100

@[reducible] noncomputable def ec91635_5525_1_196 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_101

@[reducible] noncomputable def ec91635_5525_1_197 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_101

@[reducible] noncomputable def ec91635_5525_1_198 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_105

@[reducible] noncomputable def ec91635_5525_1_199 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_105

@[reducible] noncomputable def ec91635_5525_1_200 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_107

@[reducible] noncomputable def ec91635_5525_1_201 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_107

@[reducible] noncomputable def ec91635_5525_1_202 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_108

@[reducible] noncomputable def ec91635_5525_1_203 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_108

@[reducible] noncomputable def ec91635_5525_1_206 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_112

@[reducible] noncomputable def ec91635_5525_1_207 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_112

@[reducible] noncomputable def ec91635_5525_1_209 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_115

@[reducible] noncomputable def ec91635_5525_1_211 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_115

@[reducible] noncomputable def ec91635_5525_1_213 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_117

@[reducible] noncomputable def ec91635_5525_1_214 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_117

@[reducible] noncomputable def ec91635_5525_1_217 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_118

@[reducible] noncomputable def ec91635_5525_1_218 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_118

@[reducible] noncomputable def ec91635_5525_1_220 :
    Nat :=
  Nat.mul (nat_lit 160) ec91635_5525_1_213

@[reducible] noncomputable def ec91635_5525_1_221 :
    Nat :=
  Nat.mul (nat_lit 210) ec91635_5525_1_214

@[reducible] noncomputable def ec91635_5525_1_222 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_120

@[reducible] noncomputable def ec91635_5525_1_223 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_120

@[reducible] noncomputable def ec91635_5525_1_224 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_121

@[reducible] noncomputable def ec91635_5525_1_225 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_121

@[reducible] noncomputable def ec91635_5525_1_226 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_123

@[reducible] noncomputable def ec91635_5525_1_227 :
    Nat :=
  Nat.mul (nat_lit 10) ec91635_5525_1_224

@[reducible] noncomputable def ec91635_5525_1_228 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_123

@[reducible] noncomputable def ec91635_5525_1_229 :
    Nat :=
  Nat.mul (nat_lit 2) ec91635_5525_1_224

@[reducible] noncomputable def ec91635_5525_1_230 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_125

@[reducible] noncomputable def ec91635_5525_1_231 :
    Nat :=
  Nat.mul (nat_lit 65536) ec91635_5525_1_228

@[reducible] noncomputable def ec91635_5525_1_232 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_125

@[reducible] noncomputable def ec91635_5525_1_233 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_127

@[reducible] noncomputable def ec91635_5525_1_234 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_127

@[reducible] noncomputable def ec91635_5525_1_236 :
    Nat :=
  Nat.mul (nat_lit 200) ec91635_5525_1_234

@[reducible] noncomputable def ec91635_5525_1_237 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_131

@[reducible] noncomputable def ec91635_5525_1_238 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_131

@[reducible] noncomputable def ec91635_5525_1_239 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_133

@[reducible] noncomputable def ec91635_5525_1_240 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_133

@[reducible] noncomputable def ec91635_5525_1_241 :
    Nat :=
  ec91635_5525_1_143 ec91635_5525_1_134

@[reducible] noncomputable def ec91635_5525_1_242 :
    Nat :=
  ec91635_5525_1_142 ec91635_5525_1_134

@[reducible] noncomputable def ec91635_5525_1_248 :
    Nat :=
  Nat.add ec91635_5525_1_159 ec91635_5525_1_163

@[reducible] noncomputable def ec91635_5525_1_249 :
    Nat :=
  Nat.add ec91635_5525_1_150 ec91635_5525_1_171

@[reducible] noncomputable def ec91635_5525_1_250 :
    Nat :=
  Nat.add ec91635_5525_1_168 ec91635_5525_1_158

@[reducible] noncomputable def ec91635_5525_1_251 :
    Nat :=
  ec91635_5525_1_5 ec91635_5525_1_250

@[reducible] noncomputable def ec91635_5525_1_252 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1392640002252)) ec91635_5525_1_249

@[reducible] noncomputable def ec91635_5525_1_256 :
    Nat :=
  Nat.add ec91635_5525_1_170 ec91635_5525_1_165

@[reducible] noncomputable def ec91635_5525_1_259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 163840000249)) ec91635_5525_1_256

@[reducible] noncomputable def ec91635_5525_1_261 :
    Nat :=
  Nat.add ec91635_5525_1_173 ec91635_5525_1_182

@[reducible] noncomputable def ec91635_5525_1_262 :
    Nat :=
  Nat.add ec91635_5525_1_153 ec91635_5525_1_195

@[reducible] noncomputable def ec91635_5525_1_263 :
    Nat :=
  Nat.add ec91635_5525_1_176 ec91635_5525_1_180

@[reducible] noncomputable def ec91635_5525_1_264 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_261

@[reducible] noncomputable def ec91635_5525_1_265 :
    Nat :=
  ec91635_5525_1_10 ec91635_5525_1_262

@[reducible] noncomputable def ec91635_5525_1_266 :
    Nat :=
  Nat.add ec91635_5525_1_185 ec91635_5525_1_179

@[reducible] noncomputable def ec91635_5525_1_268 :
    Nat :=
  Nat.add ec91635_5525_1_213 ec91635_5525_1_147

@[reducible] noncomputable def ec91635_5525_1_269 :
    Nat :=
  Nat.add ec91635_5525_1_188 ec91635_5525_1_190

theorem ec91635_5525_1_270 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec91635_5525_1_26 ec91635_5525_1_129 ec91635_5525_1_4 ec91635_5525_1_63 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40000000004) ec91635_5525_1_26 ec91635_5525_1_129 ec91635_5525_1_4 ec91635_5525_1_114 ec91635_5525_1_63 ec91635_5525_1_139

@[reducible] noncomputable def ec91635_5525_1_271 :
    Nat :=
  Nat.add ec91635_5525_1_201 ec91635_5525_1_189

@[reducible] noncomputable def ec91635_5525_1_272 :
    Nat :=
  Nat.add ec91635_5525_1_227 ec91635_5525_1_157

@[reducible] noncomputable def ec91635_5525_1_273 :
    Nat :=
  Nat.add ec91635_5525_1_167 ec91635_5525_1_225

@[reducible] noncomputable def ec91635_5525_1_274 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_271

@[reducible] noncomputable def ec91635_5525_1_275 :
    Nat :=
  Nat.add ec91635_5525_1_197 ec91635_5525_1_198

@[reducible] noncomputable def ec91635_5525_1_276 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 41943040076799)) ec91635_5525_1_273

@[reducible] noncomputable def ec91635_5525_1_277 :
    Nat :=
  Nat.add ec91635_5525_1_217 ec91635_5525_1_191

@[reducible] noncomputable def ec91635_5525_1_278 :
    Nat :=
  Nat.add ec91635_5525_1_199 ec91635_5525_1_209

@[reducible] noncomputable def ec91635_5525_1_279 :
    Nat :=
  Nat.add ec91635_5525_1_202 ec91635_5525_1_207

@[reducible] noncomputable def ec91635_5525_1_280 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_278

@[reducible] noncomputable def ec91635_5525_1_281 :
    Nat :=
  Nat.add ec91635_5525_1_220 ec91635_5525_1_200

@[reducible] noncomputable def ec91635_5525_1_283 :
    Nat :=
  Nat.add ec91635_5525_1_193 ec91635_5525_1_232

@[reducible] noncomputable def ec91635_5525_1_284 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_281

@[reducible] noncomputable def ec91635_5525_1_285 :
    Nat :=
  Nat.add ec91635_5525_1_203 ec91635_5525_1_222

@[reducible] noncomputable def ec91635_5525_1_286 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_285

@[reducible] noncomputable def ec91635_5525_1_287 :
    Nat :=
  Nat.add ec91635_5525_1_229 ec91635_5525_1_211

@[reducible] noncomputable def ec91635_5525_1_288 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_287

@[reducible] noncomputable def ec91635_5525_1_289 :
    Nat :=
  Nat.add ec91635_5525_1_238 ec91635_5525_1_221

@[reducible] noncomputable def ec91635_5525_1_290 :
    Nat :=
  Nat.add ec91635_5525_1_218 ec91635_5525_1_237

@[reducible] noncomputable def ec91635_5525_1_291 :
    Nat :=
  Nat.add ec91635_5525_1_223 ec91635_5525_1_234

@[reducible] noncomputable def ec91635_5525_1_292 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_291

@[reducible] noncomputable def ec91635_5525_1_293 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_290

@[reducible] noncomputable def ec91635_5525_1_294 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_289

@[reducible] noncomputable def ec91635_5525_1_295 :
    Nat :=
  Nat.add ec91635_5525_1_263 ec91635_5525_1_172

@[reducible] noncomputable def ec91635_5525_1_296 :
    Nat :=
  Nat.add ec91635_5525_1_236 ec91635_5525_1_230

@[reducible] noncomputable def ec91635_5525_1_297 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_295

@[reducible] noncomputable def ec91635_5525_1_298 :
    Nat :=
  ec91635_5525_1_10 ec91635_5525_1_296

@[reducible] noncomputable def ec91635_5525_1_299 :
    Nat :=
  Nat.add ec91635_5525_1_240 ec91635_5525_1_233

@[reducible] noncomputable def ec91635_5525_1_300 :
    Nat :=
  ec91635_5525_1_5 ec91635_5525_1_299

@[reducible] noncomputable def ec91635_5525_1_301 :
    Nat :=
  Nat.add ec91635_5525_1_181 ec91635_5525_1_266

@[reducible] noncomputable def ec91635_5525_1_302 :
    Nat :=
  Nat.add ec91635_5525_1_241 ec91635_5525_1_239

@[reducible] noncomputable def ec91635_5525_1_303 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_301

@[reducible] noncomputable def ec91635_5525_1_304 :
    Nat :=
  ec91635_5525_1_5 ec91635_5525_1_302

@[reducible] noncomputable def ec91635_5525_1_305 :
    Nat :=
  Nat.add ec91635_5525_1_269 ec91635_5525_1_177

@[reducible] noncomputable def ec91635_5525_1_306 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_305

@[reducible] noncomputable def ec91635_5525_1_307 :
    Nat :=
  Nat.add ec91635_5525_1_184 ec91635_5525_1_275

@[reducible] noncomputable def ec91635_5525_1_308 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_307

@[reducible] noncomputable def ec91635_5525_1_314 :
    Nat :=
  Nat.add ec91635_5525_1_231 ec91635_5525_1_268

@[reducible] noncomputable def ec91635_5525_1_315 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 319999)) ec91635_5525_1_314

@[reducible] noncomputable def ec91635_5525_1_316 :
    Nat :=
  Nat.add ec91635_5525_1_196 ec91635_5525_1_279

@[reducible] noncomputable def ec91635_5525_1_317 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_316

@[reducible] noncomputable def ec91635_5525_1_318 :
    Nat :=
  Nat.add ec91635_5525_1_206 ec91635_5525_1_277

@[reducible] noncomputable def ec91635_5525_1_319 :
    Nat :=
  ec91635_5525_1_12 ec91635_5525_1_318

@[reducible] noncomputable def ec91635_5525_1_320 :
    Nat :=
  Nat.add ec91635_5525_1_272 ec91635_5525_1_242

@[reducible] noncomputable def ec91635_5525_1_322 :
    Nat :=
  ec91635_5525_1_5 ec91635_5525_1_320

@[reducible] noncomputable def ec91635_5525_1_323 :
    Nat :=
  Nat.add ec91635_5525_1_283 ec91635_5525_1_226

@[reducible] noncomputable def ec91635_5525_1_324 :
    Nat :=
  ec91635_5525_1_10 ec91635_5525_1_323

@[reducible] noncomputable def ec91635_5525_1_325 :
    Nat :=
  Nat.add ec91635_5525_1_252 ec91635_5525_1_274

@[reducible] noncomputable def ec91635_5525_1_327 :
    Nat :=
  Nat.add ec91635_5525_1_297 ec91635_5525_1_248

@[reducible] noncomputable def ec91635_5525_1_328 :
    Nat :=
  Nat.add ec91635_5525_1_259 ec91635_5525_1_300

@[reducible] noncomputable def ec91635_5525_1_329 :
    Nat :=
  Nat.add ec91635_5525_1_280 ec91635_5525_1_284

@[reducible] noncomputable def ec91635_5525_1_330 :
    Nat :=
  Nat.add ec91635_5525_1_306 ec91635_5525_1_264

@[reducible] noncomputable def ec91635_5525_1_331 :
    Nat :=
  Nat.add ec91635_5525_1_293 ec91635_5525_1_276

@[reducible] noncomputable def ec91635_5525_1_332 :
    Nat :=
  Nat.add ec91635_5525_1_288 ec91635_5525_1_292

@[reducible] noncomputable def ec91635_5525_1_333 :
    Nat :=
  Nat.add ec91635_5525_1_315 ec91635_5525_1_265

@[reducible] noncomputable def ec91635_5525_1_334 :
    Nat :=
  Nat.add ec91635_5525_1_322 ec91635_5525_1_251

@[reducible] noncomputable def ec91635_5525_1_335 :
    Nat :=
  Nat.add ec91635_5525_1_298 ec91635_5525_1_294

@[reducible] noncomputable def ec91635_5525_1_337 :
    Nat :=
  Nat.add ec91635_5525_1_303 ec91635_5525_1_308

@[reducible] noncomputable def ec91635_5525_1_338 :
    Nat :=
  Nat.add ec91635_5525_1_317 ec91635_5525_1_319

@[reducible] noncomputable def ec91635_5525_1_339 :
    Nat :=
  Nat.add ec91635_5525_1_286 ec91635_5525_1_332

@[reducible] noncomputable def ec91635_5525_1_341 :
    Nat :=
  Nat.add ec91635_5525_1_304 ec91635_5525_1_334

@[reducible] noncomputable def ec91635_5525_1_342 :
    Nat :=
  Nat.add ec91635_5525_1_325 ec91635_5525_1_329

@[reducible] noncomputable def ec91635_5525_1_347 :
    Nat :=
  Nat.add ec91635_5525_1_324 ec91635_5525_1_337

@[reducible] noncomputable def ec91635_5525_1_348 :
    Nat :=
  Nat.add ec91635_5525_1_328 ec91635_5525_1_333

@[reducible] noncomputable def ec91635_5525_1_349 :
    Nat :=
  Nat.add ec91635_5525_1_331 ec91635_5525_1_335

@[reducible] noncomputable def ec91635_5525_1_352 :
    Nat :=
  Nat.add ec91635_5525_1_338 ec91635_5525_1_330

@[reducible] noncomputable def ec91635_5525_1_354 :
    Nat :=
  Nat.add ec91635_5525_1_327 ec91635_5525_1_342

@[reducible] noncomputable def ec91635_5525_1_360 :
    Nat :=
  Nat.add ec91635_5525_1_339 ec91635_5525_1_349

@[reducible] noncomputable def ec91635_5525_1_361 :
    Nat :=
  Nat.add ec91635_5525_1_341 ec91635_5525_1_348

theorem ec91635_5525_1_364 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_5525_1_114 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40000000004) ec91635_5525_1_26 ec91635_5525_1_129 (Nat.add ec91635_5525_1_69 ec91635_5525_1_85) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_5525_1_114 (nat_lit 0) (ec91635_5525_1_37 ec91635_5525_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec91635_5525_1_141) (ec91635_5525_1_140 ec91635_5525_1_4 ec91635_5525_1_114 ec91635_5525_1_63 ec91635_5525_1_139) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec91635_5525_1_141 ec91635_5525_1_69 ec91635_5525_1_85 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec91635_5525_1_141 ec91635_5525_1_53 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec91635_5525_1_141 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_5525_1_38 (nat_lit 0) ec91635_5525_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec91635_5525_1_141) (ec91635_5525_1_138 (nat_lit 1) ec91635_5525_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec91635_5525_1_270) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec91635_5525_1_141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec91635_5525_1_38) ec91635_5525_1_114 ec91635_5525_1_57 ec91635_5525_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec91635_5525_1_141 ec91635_5525_1_38 ec91635_5525_1_40 (nat_lit 10000000000) (ec91635_5525_1_140 (nat_lit 1) ec91635_5525_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec91635_5525_1_270)) (ec91635_5525_1_138 ec91635_5525_1_4 ec91635_5525_1_114 ec91635_5525_1_63 ec91635_5525_1_139) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec91635_5525_1_114 ec91635_5525_1_38 Bool.false (nat_lit 10000000000) (nat_lit 0) ec91635_5525_1_103)))

theorem ec91635_5525_1_366 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91635_5525_1_11 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_5525_1_114 (ec91635_5525_1_11 P) ec91635_5525_1_364 (ec91635_5525_1_2 P)

@[reducible] noncomputable def ec91635_5525_1_369 :
    Nat :=
  Nat.add ec91635_5525_1_347 ec91635_5525_1_352

theorem ec91635_5525_1_373 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)

theorem ec91635_5525_1_374 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_137 (ec91635_5525_1_372 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)

theorem ec91635_5525_1_375 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 d) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)

theorem ec91635_5525_1_376 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1344413376294228) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1344413376294228) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1344413376294228) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) d t :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)

theorem ec91635_5525_1_378 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91635_5525_1_377 P T)

theorem ec91635_5525_1_380 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91635_5525_1_377 P T)

theorem ec91635_5525_1_381 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add k l) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91635_5525_1_377 P T)

theorem ec91635_5525_1_383 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91635_5525_1_377 P T)

theorem ec91635_5525_1_384 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91635_5525_1_377 P T)

theorem ec91635_5525_1_385 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91635_5525_1_377 P T)

theorem ec91635_5525_1_387 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add k l) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91635_5525_1_377 P T)

theorem ec91635_5525_1_388 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91635_5525_1_377 P T)

@[reducible] noncomputable def ec91635_5525_1_390 :
    Nat :=
  Nat.add ec91635_5525_1_354 ec91635_5525_1_360

@[reducible] noncomputable def ec91635_5525_1_391 :
    Nat :=
  Nat.add ec91635_5525_1_361 ec91635_5525_1_369

theorem ec91635_5525_1_392 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_134 (ec91635_5525_1_371 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_134 ec91635_5525_1_22 (ec91635_5525_1_371 P T) (ec91635_5525_1_374 P T)

theorem ec91635_5525_1_393 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_133 (ec91635_5525_1_370 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_133 ec91635_5525_1_116 (ec91635_5525_1_370 P T) (ec91635_5525_1_392 P T)

theorem ec91635_5525_1_398 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_131 (ec91635_5525_1_368 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_131 (ec91635_5525_1_126 P) (ec91635_5525_1_368 P T) (ec91635_5525_1_393 P T)

theorem ec91635_5525_1_402 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_127 (ec91635_5525_1_367 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_127 (ec91635_5525_1_28 P) (ec91635_5525_1_367 P T) (ec91635_5525_1_398 P T)

theorem ec91635_5525_1_408 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_96 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_125) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_125 (ec91635_5525_1_96 P) (ec91635_5525_1_365 P T) (ec91635_5525_1_402 P T)

theorem ec91635_5525_1_410 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_125 (ec91635_5525_1_365 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_125 (ec91635_5525_1_96 P) (ec91635_5525_1_365 P T) (ec91635_5525_1_402 P T)

theorem ec91635_5525_1_413 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_111 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_123) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_123 (ec91635_5525_1_111 P) (ec91635_5525_1_363 P T) (ec91635_5525_1_410 P T)

theorem ec91635_5525_1_414 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_123 (ec91635_5525_1_363 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_123 (ec91635_5525_1_111 P) (ec91635_5525_1_363 P T) (ec91635_5525_1_410 P T)

theorem ec91635_5525_1_418 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_121 (ec91635_5525_1_362 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_121 ec91635_5525_1_18 (ec91635_5525_1_362 P T) (ec91635_5525_1_414 P T)

theorem ec91635_5525_1_427 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_120 (ec91635_5525_1_359 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_120 (ec91635_5525_1_50 P) (ec91635_5525_1_359 P T) (ec91635_5525_1_418 P T)

theorem ec91635_5525_1_432 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_132 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_118) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_118 (ec91635_5525_1_132 P) (ec91635_5525_1_358 P T) (ec91635_5525_1_427 P T)

theorem ec91635_5525_1_433 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_118 (ec91635_5525_1_358 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_118 (ec91635_5525_1_132 P) (ec91635_5525_1_358 P T) (ec91635_5525_1_427 P T)

theorem ec91635_5525_1_435 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (ec91635_5525_1_76 P T) ec91635_5525_1_191 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_132 P) (ec91635_5525_1_76 P T)) (Nat.add ec91635_5525_1_217 ec91635_5525_1_191) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_384 P T (ec91635_5525_1_132 P) (ec91635_5525_1_76 P T) ec91635_5525_1_217 ec91635_5525_1_191 (ec91635_5525_1_432 P T)

theorem ec91635_5525_1_439 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_117 (ec91635_5525_1_357 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_117 (ec91635_5525_1_109 P) (ec91635_5525_1_357 P T) (ec91635_5525_1_433 P T)

theorem ec91635_5525_1_444 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_115 (ec91635_5525_1_356 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_115 ec91635_5525_1_20 (ec91635_5525_1_356 P T) (ec91635_5525_1_439 P T)

theorem ec91635_5525_1_449 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_112 (ec91635_5525_1_355 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_112 (ec91635_5525_1_178 P T) (ec91635_5525_1_355 P T) (ec91635_5525_1_444 P T)

theorem ec91635_5525_1_450 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_178 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_112 (ec91635_5525_1_178 P T) (ec91635_5525_1_355 P T) (ec91635_5525_1_444 P T)

theorem ec91635_5525_1_451 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_178 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_112) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_112 (ec91635_5525_1_178 P T) (ec91635_5525_1_355 P T) (ec91635_5525_1_444 P T)

theorem ec91635_5525_1_454 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_132 P) (ec91635_5525_1_76 P T)) ec91635_5525_1_277 → @Eq.{1} Real (ec91635_5525_1_178 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_132 P) (ec91635_5525_1_76 P T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_206 ec91635_5525_1_277) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_383 P T (ec91635_5525_1_178 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_132 P) (ec91635_5525_1_76 P T)) ec91635_5525_1_206 ec91635_5525_1_277 (ec91635_5525_1_451 P T)

theorem ec91635_5525_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_108 (ec91635_5525_1_353 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_108 (ec91635_5525_1_93 P) (ec91635_5525_1_353 P T) (ec91635_5525_1_449 P T)

theorem ec91635_5525_1_458 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_93 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_108) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_108 (ec91635_5525_1_93 P) (ec91635_5525_1_353 P T) (ec91635_5525_1_449 P T)

theorem ec91635_5525_1_460 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (ec91635_5525_1_178 P T) ec91635_5525_1_207 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_93 P) (ec91635_5525_1_178 P T)) (Nat.add ec91635_5525_1_202 ec91635_5525_1_207) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_384 P T (ec91635_5525_1_93 P) (ec91635_5525_1_178 P T) ec91635_5525_1_202 ec91635_5525_1_207 (ec91635_5525_1_458 P T)

theorem ec91635_5525_1_461 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_107 (ec91635_5525_1_351 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_107 (ec91635_5525_1_146 P) (ec91635_5525_1_351 P T) (ec91635_5525_1_457 P T)

theorem ec91635_5525_1_472 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_105 (ec91635_5525_1_350 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_105 ec91635_5525_1_14 (ec91635_5525_1_350 P T) (ec91635_5525_1_461 P T)

theorem ec91635_5525_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) ec91635_5525_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_105) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_105 ec91635_5525_1_14 (ec91635_5525_1_350 P T) (ec91635_5525_1_461 P T)

theorem ec91635_5525_1_478 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_101 (ec91635_5525_1_345 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_101 (ec91635_5525_1_216 P T) (ec91635_5525_1_345 P T) (ec91635_5525_1_472 P T)

theorem ec91635_5525_1_479 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_216 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_101) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_101 (ec91635_5525_1_216 P T) (ec91635_5525_1_345 P T) (ec91635_5525_1_472 P T)

theorem ec91635_5525_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_216 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_101) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_101 (ec91635_5525_1_216 P T) (ec91635_5525_1_345 P T) (ec91635_5525_1_472 P T)

theorem ec91635_5525_1_482 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) ec91635_5525_1_14 ec91635_5525_1_198 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_216 P T) ec91635_5525_1_14) (Nat.add ec91635_5525_1_197 ec91635_5525_1_198) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_384 P T (ec91635_5525_1_216 P T) ec91635_5525_1_14 ec91635_5525_1_197 ec91635_5525_1_198 (ec91635_5525_1_480 P T)

theorem ec91635_5525_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_93 P) (ec91635_5525_1_178 P T)) ec91635_5525_1_279 → @Eq.{1} Real (ec91635_5525_1_216 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_93 P) (ec91635_5525_1_178 P T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_196 ec91635_5525_1_279) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_383 P T (ec91635_5525_1_216 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_93 P) (ec91635_5525_1_178 P T)) ec91635_5525_1_196 ec91635_5525_1_279 (ec91635_5525_1_479 P T)

theorem ec91635_5525_1_484 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_49 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_100) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_100 (ec91635_5525_1_49 P) (ec91635_5525_1_344 P T) (ec91635_5525_1_478 P T)

theorem ec91635_5525_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_100 (ec91635_5525_1_344 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_100 (ec91635_5525_1_49 P) (ec91635_5525_1_344 P T) (ec91635_5525_1_478 P T)

theorem ec91635_5525_1_487 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_96 P)) ec91635_5525_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_49 P) (ec91635_5525_1_96 P))) (Nat.add ec91635_5525_1_193 ec91635_5525_1_232) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_388 P T (ec91635_5525_1_49 P) (ec91635_5525_1_96 P) ec91635_5525_1_193 ec91635_5525_1_232 (ec91635_5525_1_484 P T)

theorem ec91635_5525_1_488 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_98 (ec91635_5525_1_343 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_98 (ec91635_5525_1_76 P T) (ec91635_5525_1_343 P T) (ec91635_5525_1_486 P T)

theorem ec91635_5525_1_489 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_76 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_98 (ec91635_5525_1_76 P T) (ec91635_5525_1_343 P T) (ec91635_5525_1_486 P T)

theorem ec91635_5525_1_490 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_76 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_98) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_98 (ec91635_5525_1_76 P T) (ec91635_5525_1_343 P T) (ec91635_5525_1_486 P T)

theorem ec91635_5525_1_491 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_156 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_91 (ec91635_5525_1_156 P) (ec91635_5525_1_340 P T) (ec91635_5525_1_488 P T)

theorem ec91635_5525_1_492 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_91 (ec91635_5525_1_340 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_91 (ec91635_5525_1_156 P) (ec91635_5525_1_340 P T) (ec91635_5525_1_488 P T)

theorem ec91635_5525_1_494 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_76 P T)) ec91635_5525_1_190 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_156 P) (ec91635_5525_1_76 P T))) (Nat.add ec91635_5525_1_188 ec91635_5525_1_190) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_388 P T (ec91635_5525_1_156 P) (ec91635_5525_1_76 P T) ec91635_5525_1_188 ec91635_5525_1_190 (ec91635_5525_1_491 P T)

theorem ec91635_5525_1_495 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_247 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_84 (ec91635_5525_1_247 P T) (ec91635_5525_1_336 P T) (ec91635_5525_1_492 P T)

theorem ec91635_5525_1_496 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_84 (ec91635_5525_1_336 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_84 (ec91635_5525_1_247 P T) (ec91635_5525_1_336 P T) (ec91635_5525_1_492 P T)

theorem ec91635_5525_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_247 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_84) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_84 (ec91635_5525_1_247 P T) (ec91635_5525_1_336 P T) (ec91635_5525_1_492 P T)

theorem ec91635_5525_1_498 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (ec91635_5525_1_65 P) ec91635_5525_1_179 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_247 P T) (ec91635_5525_1_65 P)) (Nat.add ec91635_5525_1_185 ec91635_5525_1_179) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_384 P T (ec91635_5525_1_247 P T) (ec91635_5525_1_65 P) ec91635_5525_1_185 ec91635_5525_1_179 (ec91635_5525_1_495 P T)

theorem ec91635_5525_1_499 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_257 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_80 (ec91635_5525_1_257 P T) (ec91635_5525_1_326 P T) (ec91635_5525_1_496 P T)

theorem ec91635_5525_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_80 (ec91635_5525_1_326 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_80 (ec91635_5525_1_257 P T) (ec91635_5525_1_326 P T) (ec91635_5525_1_496 P T)

theorem ec91635_5525_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_257 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_80) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_80 (ec91635_5525_1_257 P T) (ec91635_5525_1_326 P T) (ec91635_5525_1_496 P T)

theorem ec91635_5525_1_502 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_216 P T) ec91635_5525_1_14) ec91635_5525_1_275 → @Eq.{1} Real (ec91635_5525_1_247 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_216 P T) ec91635_5525_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_184 ec91635_5525_1_275) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_383 P T (ec91635_5525_1_247 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_216 P T) ec91635_5525_1_14) ec91635_5525_1_184 ec91635_5525_1_275 (ec91635_5525_1_497 P T)

theorem ec91635_5525_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_77 (ec91635_5525_1_321 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_77 (ec91635_5525_1_65 P) (ec91635_5525_1_321 P T) (ec91635_5525_1_500 P T)

theorem ec91635_5525_1_504 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_65 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_77 (ec91635_5525_1_65 P) (ec91635_5525_1_321 P T) (ec91635_5525_1_500 P T)

theorem ec91635_5525_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_65 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_77) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_77 (ec91635_5525_1_65 P) (ec91635_5525_1_321 P T) (ec91635_5525_1_500 P T)

theorem ec91635_5525_1_506 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_247 P T) (ec91635_5525_1_65 P)) ec91635_5525_1_266 → @Eq.{1} Real (ec91635_5525_1_257 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_247 P T) (ec91635_5525_1_65 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_181 ec91635_5525_1_266) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_383 P T (ec91635_5525_1_257 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_247 P T) (ec91635_5525_1_65 P)) ec91635_5525_1_181 ec91635_5525_1_266 (ec91635_5525_1_499 P T)

theorem ec91635_5525_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_194 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_72 (ec91635_5525_1_194 P T) (ec91635_5525_1_282 P T) (ec91635_5525_1_503 P T)

theorem ec91635_5525_1_510 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_72 (ec91635_5525_1_282 P T) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_72 (ec91635_5525_1_194 P T) (ec91635_5525_1_282 P T) (ec91635_5525_1_503 P T)

theorem ec91635_5525_1_511 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_194 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_72) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_72 (ec91635_5525_1_194 P T) (ec91635_5525_1_282 P T) (ec91635_5525_1_503 P T)

theorem ec91635_5525_1_513 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (ec91635_5525_1_219 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_62 (ec91635_5525_1_219 P T) ec91635_5525_1_187 (ec91635_5525_1_510 P T)

theorem ec91635_5525_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91635_5525_1_219 P T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91635_5525_1_137 ec91635_5525_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_375 P T ec91635_5525_1_62 (ec91635_5525_1_219 P T) ec91635_5525_1_187 (ec91635_5525_1_510 P T)

theorem ec91635_5525_1_515 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_62 ec91635_5525_1_187 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_62 (ec91635_5525_1_219 P T) ec91635_5525_1_187 (ec91635_5525_1_510 P T)

theorem ec91635_5525_1_518 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_54 ec91635_5525_1_124 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_54 ec91635_5525_1_92 ec91635_5525_1_124 (ec91635_5525_1_515 P T)

theorem ec91635_5525_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (ec91635_5525_1_257 P T) ec91635_5525_1_182 → @LT.lt.{0} Real Real.instLT (ec91635_5525_1_219 P T) (ec91635_5525_1_257 P T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_173 ec91635_5525_1_182) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_381 P T (ec91635_5525_1_219 P T) (ec91635_5525_1_257 P T) ec91635_5525_1_173 ec91635_5525_1_182 (ec91635_5525_1_514 P T)

theorem ec91635_5525_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_44 ec91635_5525_1_110 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_44 ec91635_5525_1_17 ec91635_5525_1_110 (ec91635_5525_1_518 P T)

theorem ec91635_5525_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_49 P) (ec91635_5525_1_96 P))) (Nat.add ec91635_5525_1_193 ec91635_5525_1_232) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_487 P T (ec91635_5525_1_408 P T)

theorem ec91635_5525_1_531 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_29 ec91635_5525_1_99 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_29 ec91635_5525_1_21 ec91635_5525_1_99 (ec91635_5525_1_523 P T)

theorem ec91635_5525_1_538 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T) ec91635_5525_1_1 ec91635_5525_1_67 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_376 P T ec91635_5525_1_1 ec91635_5525_1_47 ec91635_5525_1_67 (ec91635_5525_1_531 P T)

theorem ec91635_5525_1_539 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) ec91635_5525_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 ec91635_5525_1_1) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T ec91635_5525_1_1 ec91635_5525_1_47 ec91635_5525_1_67 (ec91635_5525_1_531 P T)

theorem ec91635_5525_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (ec91635_5525_1_111 P) ec91635_5525_1_226 → @Eq.{1} Real (ec91635_5525_1_111 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_49 P) (ec91635_5525_1_96 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_283 ec91635_5525_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_387 P T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_49 P) (ec91635_5525_1_96 P)) (ec91635_5525_1_111 P) ec91635_5525_1_283 ec91635_5525_1_226 (ec91635_5525_1_530 P T)

theorem ec91635_5525_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1344413376294228) ec91635_5525_1_137 (ec91635_5525_1_372 P T)) ec91635_5525_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91635_5525_1_137 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_373 P T (nat_lit 1) ec91635_5525_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1344413376294228)) (ec91635_5525_1_538 P T)

theorem ec91635_5525_1_547 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real ec91635_5525_1_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add (nat_lit 0) ec91635_5525_1_152) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_387 P T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_5525_1_47 (nat_lit 0) ec91635_5525_1_152 (ec91635_5525_1_385 P T) (ec91635_5525_1_539 P T)

theorem ec91635_5525_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add (nat_lit 0) ec91635_5525_1_152) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_547 P T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

theorem ec91635_5525_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_5525_1_38 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add (nat_lit 0) ec91635_5525_1_144) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_381 P T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91635_5525_1_38 (nat_lit 0) ec91635_5525_1_144 (ec91635_5525_1_385 P T) (ec91635_5525_1_545 P T)

theorem ec91635_5525_1_552 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add (nat_lit 0) ec91635_5525_1_144) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_551 P T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec91635_5525_1_553 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 20971519999)) ec91635_5525_1_155) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_155 Bool.false (nat_lit 20971519999) (ec91635_5525_1_548 P T)

theorem ec91635_5525_1_555 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 95756615835456)) ec91635_5525_1_149) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_149 Bool.true (nat_lit 95756615835456) (ec91635_5525_1_552 P T)

theorem ec91635_5525_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_93 P) (ec91635_5525_1_178 P T)) (Nat.add ec91635_5525_1_202 ec91635_5525_1_207) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_460 P T (ec91635_5525_1_450 P T)

theorem ec91635_5525_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_163 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_159 ec91635_5525_1_163) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_159 ec91635_5525_1_163 Bool.true Bool.false (ec91635_5525_1_555 P T)

theorem ec91635_5525_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_132 P) (ec91635_5525_1_76 P T)) (Nat.add ec91635_5525_1_217 ec91635_5525_1_191) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_435 P T (ec91635_5525_1_490 P T)

theorem ec91635_5525_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_111 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_49 P) (ec91635_5525_1_96 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_283 ec91635_5525_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_541 P T (ec91635_5525_1_413 P T)

theorem ec91635_5525_1_570 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_283 ec91635_5525_1_226) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_569 P T ((ec91635_5525_1_106 P).2.2.2.2.2.2.1 ((ec91635_5525_1_102 P).1 (ec91635_5525_1_79 P) ((ec91635_5525_1_73 P).1 (ec91635_5525_1_366 P))))

theorem ec91635_5525_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_216 P T) ec91635_5525_1_14) (Nat.add ec91635_5525_1_197 ec91635_5525_1_198) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_482 P T (ec91635_5525_1_473 P T)

theorem ec91635_5525_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.mul (Nat.succ (nat_lit 20971519999)) ec91635_5525_1_323) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_378 P T ec91635_5525_1_323 Bool.false (nat_lit 20971519999) (ec91635_5525_1_570 P T)

theorem ec91635_5525_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) ec91635_5525_1_337 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_324 ec91635_5525_1_337) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_380 P T ec91635_5525_1_324 ec91635_5525_1_337 Bool.false Bool.false (ec91635_5525_1_573 P T)

theorem ec91635_5525_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_156 P) (ec91635_5525_1_76 P T))) (Nat.add ec91635_5525_1_188 ec91635_5525_1_190) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_494 P T (ec91635_5525_1_489 P T)

theorem ec91635_5525_1_586 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (ec91635_5525_1_194 P T) ec91635_5525_1_177 → @Eq.{1} Real (ec91635_5525_1_194 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_156 P) (ec91635_5525_1_76 P T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_269 ec91635_5525_1_177) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_387 P T (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_156 P) (ec91635_5525_1_76 P T)) (ec91635_5525_1_194 P T) ec91635_5525_1_269 ec91635_5525_1_177 (ec91635_5525_1_584 P T)

theorem ec91635_5525_1_588 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91635_5525_1_377 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_247 P T) (ec91635_5525_1_65 P)) (Nat.add ec91635_5525_1_185 ec91635_5525_1_179) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_498 P T (ec91635_5525_1_505 P T)

theorem ec91635_5525_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_178 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_132 P) (ec91635_5525_1_76 P T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_206 ec91635_5525_1_277) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_454 P T (ec91635_5525_1_563 P T)

theorem ec91635_5525_1_594 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @LT.lt.{0} Real Real.instLT (ec91635_5525_1_219 P T) (ec91635_5525_1_257 P T) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_173 ec91635_5525_1_182) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_521 P T (ec91635_5525_1_501 P T)

theorem ec91635_5525_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_216 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_93 P) (ec91635_5525_1_178 P T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_196 ec91635_5525_1_279) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_483 P T (ec91635_5525_1_556 P T)

theorem ec91635_5525_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_247 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_216 P T) ec91635_5525_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_184 ec91635_5525_1_275) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_502 P T (ec91635_5525_1_572 P T)

theorem ec91635_5525_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_159 ec91635_5525_1_163) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_557 P T (ec91635_5525_1_553 P T)

theorem ec91635_5525_1_618 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_194 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_156 P) (ec91635_5525_1_76 P T)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_269 ec91635_5525_1_177) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_586 P T (ec91635_5525_1_511 P T)

theorem ec91635_5525_1_620 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat), @Eq.{1} Real (ec91635_5525_1_257 P T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91635_5525_1_247 P T) (ec91635_5525_1_65 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91635_5525_1_377 P T) (Nat.add ec91635_5525_1_181 ec91635_5525_1_266) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : Nat) ↦ ec91635_5525_1_506 P T (ec91635_5525_1_588 P T)

open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

/-- Split transport errors. -/
theorem split :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Cost.HasSplit P.σ.lam P.σ.kappa P.σ.B
        (fun i j => discrepancy
          ((W p).F ∘ (fun x => (net.minus x).val))
          ((W p).F ∘ (fun x => (net.plus x).val * central P.s (z i j)))
          (red p (R net i j))) := by
  filter_upwards [(net.via_good P.star).eventually_leaks, eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (net.leg_good i j).eventually_leaks] with p hv hl
  intro inst j
  let mid := (W p).F ∘ (fun x => (net.plus x).val)
  let δ := discrepancy ((W p).F ∘ (fun x => (net.minus x).val)) mid (red p net.via)
  let δ' (i : Fin P.σ.N) := discrepancy mid
    ((W p).F ∘ (fun x => (net.plus x).val * central P.s (z i j)))
    (red p (net.leg i j))
  let L (i : Fin P.σ.N) := red p (net.leg i j) ⊗ₖ (1 : Matrix (W p).V (W p).V (ZMod p))
  refine ⟨(fun i => L i * δ),
    (fun i => δ' i * (red p net.via ⊗ₖ (1 : Matrix (W p).B (W p).B (ZMod p)))),
    ?_, ?_, ?_⟩
  · intro i
    simp only [R, red_mul]
    exact discrepancy_mul _ mid _ _ _
  · rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    change LowRank _ (Cost.vcat L * δ)
    exact LowRank.mul_left (@hv inst) _
  · intro i
    rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    exact LowRank.mul_right (hl i j) _

end

end OAI.NumberTheory.EffectiveVojta.Obstruction
end
end


