-- Prove2me | solution 1 for MIPRE.QLD.exists_le_qldErr
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T10:33:24.081311+00:00
-- url     : https://prove2.me/submissions/2d5392c2-7e09-4222-9379-f3182ab5bd6a

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/QLD/Soundness.lean (solution of MIPRE.QLD.exists_le_qldErr);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Lean.Elab.Tactic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Center
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Group.Invertible.Basic
import Mathlib.Algebra.Group.Invertible.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Commute
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Invertible
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Module.Torsion.Pi
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Defs
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Opposites
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.NatCast
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Nonneg.Basic
import Mathlib.Algebra.Order.Nonneg.Module
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Algebra.Order.Sub.Defs
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Countable.Defs
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Operations
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Embedding
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.FunLike.IsApply
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.NNReal.Star
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Commute
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Operations
import Mathlib.Data.Set.Restrict
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Sigma.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ULift
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.IsEmpty.Basic
import Mathlib.Logic.IsEmpty.Defs
import Mathlib.Logic.Nonempty
import Mathlib.Logic.Nontrivial.Defs
import Mathlib.Logic.Pairwise
import Mathlib.Logic.Unique
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.OuterMeasure.Defs
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Extr
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Nat
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Attr.Register
import Mathlib.Tactic.CancelDenoms.Core
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FieldSimp.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.Linarith.Preprocessing
import Mathlib.Tactic.LinearCombination.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.Common
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Star
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Topology.Bases
import Mathlib.Topology.Basic
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Closure
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Topology.UnitInterval
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_d9.hex_5d.Def_MIPRE_Background_LIDT_Game
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_a4.hex_49.Def_MIPRE_Background_LIDT_CLGame
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_dd.hex_51.Def_MIPRE_Foundations_PerfectStrategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_5a.hex_a0.Def_MIPRE_Foundations_OpBound_B
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_06.hex_9d.Def_MIPRE_Foundations_StateDistance_B
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_26.hex_fb.Def_MIPRE_Foundations_CrossConsistency_B
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_39.hex_6c.Def_MIPRE_Foundations_Commutation
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_8b.hex_2e.Def_MIPRE_Foundations_Expanded
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c1.hex_af.Def_MIPRE_Foundations_LowDegree_Anticomm
import Definitions.hex_19.hex_15.Def_MIPRE_Foundations_Weyl
import Definitions.hex_20.hex_9a.Def_MIPRE_Foundations_Parseval
import Definitions.hex_c6.hex_1c.Def_MIPRE_Foundations_Linearity
import Definitions.hex_d3.hex_02.Def_MIPRE_Foundations_Sandwich
import Definitions.hex_a6.hex_42.Def_MIPRE_Foundations_Pasting
import Definitions.hex_0d.hex_25.Def_MIPRE_Foundations_POVMMix
import Definitions.hex_e8.hex_5c.Def_MIPRE_Foundations_POVMMix_B
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_98.hex_c7.Def_MIPRE_Foundations_RegisterReindex
import Definitions.hex_eb.hex_bf.Def_MIPRE_Foundations_RegisterReindex_B
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_f4.hex_a8.Def_MIPRE_Background_LIDT_Adapter_Geometry
import Definitions.hex_48.hex_9a.Def_MIPRE_Foundations_LowDegree_LineRestrict
import Definitions.hex_ac.hex_23.Def_MIPRE_Background_LIDT_Coefficients
import Definitions.hex_4d.hex_b6.Def_MIPRE_Background_LIDT_Coefficients_B
import Definitions.hex_d3.hex_f5.Def_MIPRE_Background_LIDT_Adapter_Seeds
import Definitions.hex_eb.hex_56.Def_MIPRE_Background_LIDT_Adapter_Reparam
import Definitions.hex_cd.hex_70.Def_MIPRE_Background_LIDT_Adapter_Parameters
import Definitions.hex_e2.hex_e5.Def_MIPRE_Background_LIDT_Adapter_Strategy
import Definitions.hex_0c.hex_b4.Def_MIPRE_Background_LIDT_Adapter_Weights
import Definitions.hex_db.hex_56.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_61.hex_cb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_5c.hex_ef.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_a8.hex_6d.Def_MIPRE_Background_LIDT_Bridge_Field
import Definitions.hex_98.hex_93.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_a4.hex_ae.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_84.hex_df.Def_MIPRE_Background_LIDT_Bridge_Polynomial
import Definitions.hex_43.hex_65.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_0e.hex_c3.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_Order
import Definitions.hex_b9.hex_88.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_TracePairing
import Definitions.hex_6d.hex_44.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_BlockDiagonal
import Definitions.hex_eb.hex_88.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_89.hex_10.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_f1.hex_ff.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_6a.hex_43.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_SubMeasurementCore
import Definitions.hex_9e.hex_70.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_OperatorExpectations
import Definitions.hex_6b.hex_aa.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_SubMeasurementFamilies
import Definitions.hex_53.hex_87.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_8c.hex_40.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_PMFAverages
import Definitions.hex_d5.hex_ef.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_ed.hex_19.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_Defs
import Definitions.hex_5a.hex_c7.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_f3.hex_d0.Def_MIPRE_Background_LIDT_Bridge_Measurement
import Definitions.hex_0d.hex_9b.Def_MIPRE_Background_LIDT_Bridge_Strategy
import Definitions.hex_db.hex_e8.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyRole_Core
import Definitions.hex_29.hex_b2.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyBiProj_DirectSum
import Definitions.hex_31.hex_27.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyBiProj_Measurements
import Definitions.hex_92.hex_a4.Def_MIPRE_Background_LIDT_Bridge_Value
import Definitions.hex_11.hex_bc.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Defs
import Definitions.hex_21.hex_0c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_MainTheorem_ScalarBounds_Definitions
import Definitions.hex_c4.hex_c0.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_MainTheorem_ScalarBounds_EnvelopeBounds
import Definitions.hex_62.hex_98.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_Measurement
import Definitions.hex_b0.hex_cd.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_67.hex_d5.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Statements
import Definitions.hex_43.hex_75.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_MeasurementLift
import Definitions.hex_29.hex_1b.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_Defs
import Definitions.hex_8a.hex_19.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonCore
import Definitions.hex_0e.hex_c3.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_DistanceBounds
import Definitions.hex_34.hex_ab.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_ConsistencyBridges
import Definitions.hex_2f.hex_be.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_InnerProduct
import Definitions.hex_68.hex_4c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichMain_Completeness
import Definitions.hex_56.hex_23.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Core
import Definitions.hex_5f.hex_5a.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_CauchySchwarz
import Definitions.hex_73.hex_17.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Projectivization
import Definitions.hex_2f.hex_ca.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_Core
import Definitions.hex_df.hex_ff.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_CompletionTransfer
import Definitions.hex_20.hex_50.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_ProjectorONB
import Definitions.hex_01.hex_19.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_RankReduction_Sigma
import Definitions.hex_42.hex_f8.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_RankReduction_LowRank
import Definitions.hex_25.hex_46.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_QCompleteness
import Definitions.hex_0b.hex_f7.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayerIdentities_PositiveGram_Rows
import Definitions.hex_4f.hex_52.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayerIdentities_PositiveGram_Completion
import Definitions.hex_a6.hex_f5.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayerIdentities_LayerAlgebra
import Definitions.hex_c6.hex_68.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayerIdentities_ProjectorApprox
import Definitions.hex_45.hex_ff.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_Completion
import Definitions.hex_ee.hex_85.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_Triangles_Core
import Definitions.hex_59.hex_79.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_ProjectivizationChain_Basic
import Definitions.hex_00.hex_fd.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_MainTheorem_SourceScalars
import Definitions.hex_44.hex_7d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_LinePolynomialEmbedding
import Definitions.hex_33.hex_4f.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyPolynomialFamilies
import Definitions.hex_df.hex_15.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Statements
import Definitions.hex_21.hex_7a.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyRole_Algebra
import Definitions.hex_f6.hex_51.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyFailures
import Definitions.hex_61.hex_80.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a3.hex_05.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_0f.hex_50.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_97.hex_67.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Defs_Core
import Definitions.hex_a5.hex_c0.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Defs_Stability
import Definitions.hex_a3.hex_68.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Defs_Normalization
import Definitions.hex_94.hex_0b.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Core
import Definitions.hex_34.hex_a1.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Products
import Definitions.hex_f1.hex_48.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_CommutativityPoints_Approximation
import Definitions.hex_a1.hex_3e.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_EvaluatedSliceBounds_PhaseOneThree
import Definitions.hex_7d.hex_0b.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_EvaluatedSliceCommutation_Averages
import Definitions.hex_7e.hex_7c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_EvaluationSpecialization
import Definitions.hex_84.hex_05.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_Pullback
import Definitions.hex_09.hex_f1.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_Polynomials
import Definitions.hex_ba.hex_a5.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_PolynomialAgreement
import Definitions.hex_4a.hex_b0.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Averages
import Definitions.hex_5f.hex_72.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Marginalization_Core
import Definitions.hex_f9.hex_c9.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Marginalization_Y
import Definitions.hex_41.hex_43.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Normalization
import Definitions.hex_ca.hex_74.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Bridges_Closeness
import Definitions.hex_36.hex_26.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Bridges_QSDD
import Definitions.hex_8f.hex_1c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_ZeroBounds
import Definitions.hex_ab.hex_ca.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Main_Auxiliary_HEvalTransport
import Definitions.hex_1d.hex_74.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Main_Auxiliary_ScalarMarginalization
import Definitions.hex_6e.hex_cf.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_CommutativityPoints_SharedHelpers_SharedLine
import Definitions.hex_6d.hex_b5.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_CommutativityPoints_BridgeTheorems_DropBridges
import Definitions.hex_6e.hex_e4.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_GCommStability_Scalar_RawSecond
import Definitions.hex_aa.hex_eb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_PaperChainPhaseFive
import Definitions.hex_f5.hex_3e.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_GCommStability_Scalar_First
import Definitions.hex_79.hex_58.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_ProcessedG_PhaseTwo
import Definitions.hex_ab.hex_8b.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_ProcessedG_MainChain
import Definitions.hex_af.hex_7a.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Defs_Tuples
import Definitions.hex_2e.hex_10.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_13.hex_98.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_28.hex_b6.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Sandwich_Switcheroo
import Definitions.hex_9d.hex_ed.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Sandwich_GHatSandwich
import Definitions.hex_c3.hex_76.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Sandwich_PastedFamilies
import Definitions.hex_62.hex_fb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Statements
import Definitions.hex_d5.hex_1d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_SwitcherooSetup_Centers
import Definitions.hex_11.hex_38.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_SwitcherooSetup_Terms
import Definitions.hex_cb.hex_04.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_SwitcherooContraction_Split
import Definitions.hex_7d.hex_07.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_SwitcherooContraction_ScalarTerms
import Definitions.hex_a9.hex_f8.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_SwitcherooCompletion
import Definitions.hex_fe.hex_7d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_CommutingWithG_Complete
import Definitions.hex_43.hex_be.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_GHatFacts
import Definitions.hex_f8.hex_52.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_Setup_Definitions
import Definitions.hex_7b.hex_79.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_Setup_StepLemmas_Split
import Definitions.hex_ed.hex_67.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_Base
import Definitions.hex_6a.hex_eb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_Lifting
import Definitions.hex_79.hex_49.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_Chain
import Definitions.hex_b0.hex_b6.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_FlatChain
import Definitions.hex_71.hex_e2.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_BackChain
import Definitions.hex_4c.hex_a2.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_TruncatedSums
import Definitions.hex_ec.hex_da.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_Weights
import Definitions.hex_30.hex_bb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_Scalar
import Definitions.hex_e1.hex_97.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_Core_BernoulliTail
import Definitions.hex_92.hex_7f.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_Core_FactBundles
import Definitions.hex_02.hex_9d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_MoveLemmas_Basic
import Definitions.hex_f9.hex_5b.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_AdjacentStages_StageA0M1
import Definitions.hex_29.hex_96.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_AdjacentStages_Chain_HalfSandwich
import Definitions.hex_18.hex_5d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_AdjacentStages_Chain_FinalMove
import Definitions.hex_74.hex_6d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_PaperBounds
import Definitions.hex_b4.hex_b2.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_MatrixChernoff
import Definitions.hex_a3.hex_d2.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LdSandwichLineOnePoint_EndpointEquivs
import Definitions.hex_7c.hex_05.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Core_LdGbcon
import Definitions.hex_0c.hex_c7.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LdSandwichLineOnePoint_Endpoint
import Definitions.hex_95.hex_4f.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LdSandwichLineOnePoint_PrefixMoved
import Definitions.hex_e3.hex_7c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LdSandwichLineOnePoint_CSSetup
import Definitions.hex_a3.hex_f8.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LineInterpolation_Core
import Definitions.hex_cb.hex_9c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LineInterpolation_BadLine
import Definitions.hex_62.hex_ad.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LineInterpolation_BadMass
import Definitions.hex_b0.hex_c6.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_HBConsistency
import Definitions.hex_2d.hex_ec.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_HAConsistency
import Definitions.hex_a2.hex_21.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_DegreeZero
import Definitions.hex_e5.hex_bd.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_OverAllOutcomes_ErrorAndMass
import Definitions.hex_aa.hex_e6.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_OverAllOutcomes_NonglobalDecomposition
import Definitions.hex_4c.hex_5f.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_OverAllOutcomes_Final
import Definitions.hex_82.hex_83.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_Final
import Definitions.hex_a6.hex_b2.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Operators
import Definitions.hex_ce.hex_b7.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Families
import Definitions.hex_97.hex_cf.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Defs
import Definitions.hex_eb.hex_b6.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Statements
import Definitions.hex_26.hex_7c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_SpectralTruncation_ProjectiveNonMeasurement
import Definitions.hex_3d.hex_69.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_SpectralTruncation_Conversion
import Definitions.hex_a0.hex_12.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_LocalityPreservingRepair
import Definitions.hex_93.hex_18.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Orthonormalization_RestrictSome
import Definitions.hex_cf.hex_12.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Orthonormalization
import Definitions.hex_e7.hex_fc.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_SelfConsistency_DataProcessing
import Definitions.hex_c1.hex_06.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Thresholds_Final
import Definitions.hex_b6.hex_8a.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperCompleteness_InputSdp
import Definitions.hex_43.hex_00.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperCompleteness_FiberBounds
import Definitions.hex_c2.hex_92.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperCompleteness_Linearized
import Definitions.hex_06.hex_d4.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Fourier
import Definitions.hex_38.hex_47.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_MatrixRealization_Core
import Definitions.hex_3b.hex_99.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_MatrixRealization_TraceForms
import Definitions.hex_49.hex_bb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Base
import Definitions.hex_05.hex_e7.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_CanonicalPrimal
import Definitions.hex_55.hex_1e.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical
import Definitions.hex_8b.hex_9f.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical_Witness
import Definitions.hex_dd.hex_20.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical_Saturated
import Definitions.hex_a7.hex_46.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteConicDuality
import Definitions.hex_c8.hex_aa.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical_StrongDuality_Basic
import Definitions.hex_1a.hex_79.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical_StrongDuality_Separation
import Definitions.hex_37.hex_c8.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_SdpMatrixBridge
import Definitions.hex_ab.hex_26.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Theorems_Foundations
import Definitions.hex_5d.hex_d8.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Theorems_Matrix
import Definitions.hex_d6.hex_9d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Theorems_Results
import Definitions.hex_bd.hex_33.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_Averaging
import Definitions.hex_65.hex_14.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_Statements
import Definitions.hex_fe.hex_2c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_AlgebraicIdentity
import Definitions.hex_41.hex_fa.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_CollisionExpansion
import Definitions.hex_6a.hex_e6.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_SelfConsistencyTransport_PointLine
import Definitions.hex_30.hex_54.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_TransportChain_Core
import Definitions.hex_7c.hex_a4.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_SelfConsistencyTransportSum
import Definitions.hex_89.hex_00.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_PolynomialSumBounds
import Definitions.hex_6f.hex_32.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperCompleteness_Bracketed
import Definitions.hex_80.hex_61.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUDiagonalAndDefs_Selection
import Definitions.hex_5e.hex_8a.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUDiagonalAndDefs_Residual
import Definitions.hex_e0.hex_be.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUDiagonalAndDefs_ScalarChain
import Definitions.hex_49.hex_e0.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep12_Algebra
import Definitions.hex_57.hex_85.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep12_Raw
import Definitions.hex_c1.hex_41.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep12_Selected
import Definitions.hex_40.hex_7a.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep34AndTransfer_Factored
import Definitions.hex_8a.hex_66.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep34AndTransfer_Selected
import Definitions.hex_0e.hex_af.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep34AndTransfer_Variance
import Definitions.hex_b7.hex_45.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperSSC_Core
import Definitions.hex_f5.hex_7f.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperSSC_PostDeleteA
import Definitions.hex_ac.hex_0c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUPointConsistency
import Definitions.hex_b7.hex_6b.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_SelfImprovementTop_Completeness
import Definitions.hex_e6.hex_10.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_AddInUFullStatement
import Definitions.hex_91.hex_3c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_SelfImprovementAssembly_Core
import Definitions.hex_ef.hex_77.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_InductionParameterBounds_MainError
import Definitions.hex_62.hex_76.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_SelfImprovementAssembly_AnswerSlice
import Definitions.hex_dd.hex_80.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_RestrictedProbabilities_Base
import Definitions.hex_e4.hex_0e.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_RestrictedProbabilities_Axis
import Definitions.hex_13.hex_28.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_RestrictedProbabilities_Diagonal
import Definitions.hex_15.hex_02.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_RestrictedProbabilities_AnswerValued
import Definitions.hex_6e.hex_d3.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_StageDataConstructors
import Definitions.hex_c4.hex_7c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_AvgSliceErrors_Core
import Definitions.hex_f9.hex_2d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_CommutativityPoints_AnswerTheorems
import Definitions.hex_f0.hex_ea.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_InductionParameterBounds_SelfImprovement
import Definitions.hex_b9.hex_92.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_PastingAssembly_Successor
import Definitions.hex_9e.hex_ea.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_SchwartzZippelStep
import Definitions.hex_02.hex_49.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonProjective
import Definitions.hex_f5.hex_08.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyBiProjRoleAverage_Core
import Definitions.hex_ac.hex_08.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyBiProjUnsymmetrization
import Definitions.hex_38.hex_3c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_MainTheorem_SourceRoleRegister_Completion
import Definitions.hex_3a.hex_ba.Def_MIPRE_Background_LIDT_Bridge_Main
import Definitions.hex_a6.hex_08.Def_MIPRE_Background_LIDT_Adapter_Reduction
import Definitions.hex_e2.hex_c4.Def_MIPRE_Background_LIDT_BlockPoly
import Definitions.hex_bd.hex_3a.Def_MIPRE_Foundations_StrategyDilation
import Definitions.hex_31.hex_23.Def_MIPRE_LCS_Basic
import Definitions.hex_3c.hex_05.Def_MIPRE_LCS_Common
import Definitions.hex_bb.hex_08.Def_MIPRE_LCS_Measurement
import Definitions.hex_72.hex_95.Def_MIPRE_LCS_Observable
import Definitions.hex_79.hex_ba.Def_MIPRE_LCS_Strategy_ObservableToProjector
import Definitions.hex_0a.hex_36.Def_MIPRE_LCS_NonlocalGame
import Definitions.hex_f4.hex_df.Def_MIPRE_LCS_Pauli
import Definitions.hex_63.hex_d1.Def_MIPRE_LCS_MagicSquare_Strategy
import Definitions.hex_07.hex_e6.Def_MIPRE_LCS_MagicSquare_Game
import Definitions.hex_56.hex_5a.Def_MIPRE_Background_QLD_Game
import Definitions.hex_2f.hex_4a.Def_MIPRE_Foundations_WeylEPR
import Definitions.hex_9a.hex_ac.Def_MIPRE_Foundations_Introspection_Types
import Definitions.hex_07.hex_59.Def_MIPRE_Foundations_Introspection_SamplingPrefix
import Definitions.hex_3b.hex_f7.Def_MIPRE_Foundations_Introspection_TwirlDistance
import Definitions.hex_c3.hex_dc.Def_MIPRE_Foundations_Introspection_LinearMeasurement
import Definitions.hex_a9.hex_84.Def_MIPRE_Foundations_Introspection_CommutatorParseval
import Definitions.hex_8c.hex_83.Def_MIPRE_Foundations_Introspection_BlockTwirl
import Definitions.hex_96.hex_68.Def_MIPRE_Foundations_Introspection_BlockPOVM
import Definitions.hex_c9.hex_dd.Def_MIPRE_Foundations_Introspection_EPR
import Definitions.hex_d3.hex_09.Def_MIPRE_Foundations_Introspection_BlockRetention
import Definitions.hex_fc.hex_53.Def_MIPRE_Foundations_Introspection_PauliMixing
import Definitions.hex_df.hex_2a.Def_MIPRE_Foundations_Introspection_RegisterTransport
import Definitions.hex_9e.hex_b8.Def_MIPRE_Foundations_Introspection_RegisterEPR
import Definitions.hex_d7.hex_eb.Def_MIPRE_Foundations_Introspection_RegisterMixing
import Definitions.hex_b1.hex_fc.Def_MIPRE_Foundations_Introspection_RegisterCoordinates
import Definitions.hex_a1.hex_30.Def_MIPRE_Foundations_Introspection_AuxiliaryChecks
import Definitions.hex_c1.hex_77.Def_MIPRE_Foundations_Introspection_TypedPredicate
import Definitions.hex_ee.hex_c9.Def_MIPRE_Foundations_Introspection_Readout
import Definitions.hex_34.hex_51.Def_MIPRE_Foundations_Introspection_FinalExtraction
import Definitions.hex_24.hex_34.Def_MIPRE_Foundations_Introspection_TypeGraph
import Definitions.hex_e2.hex_cd.Def_MIPRE_Foundations_Introspection_HonestCore
import Definitions.hex_72.hex_08.Def_MIPRE_Foundations_Introspection_ConditionalNormalizer
import Definitions.hex_9f.hex_0a.Def_MIPRE_Foundations_Introspection_HonestFirstHide
import Definitions.hex_49.hex_61.Def_MIPRE_Foundations_Introspection_HonestAdaptive
import Definitions.hex_1e.hex_9b.Def_MIPRE_Foundations_Introspection_HonestRead
import Definitions.hex_92.hex_c7.Def_MIPRE_Foundations_Introspection_HonestXCoordinates
import Definitions.hex_34.hex_d5.Def_MIPRE_Foundations_Introspection_HonestHidingStep
import Definitions.hex_9c.hex_6e.Def_MIPRE_Foundations_Introspection_HonestHiding
import Definitions.hex_56.hex_31.Def_MIPRE_Foundations_Introspection_HonestLabelSupport
import Definitions.hex_1b.hex_eb.Def_MIPRE_Foundations_Introspection_TypedPresentation
import Definitions.hex_d1.hex_59.Def_MIPRE_Foundations_Introspection_TypedEstimates
import Definitions.hex_3d.hex_9f.Def_MIPRE_Foundations_Introspection_HidingRigidity
import Definitions.hex_30.hex_7a.Def_MIPRE_Foundations_Introspection_HonestHidingChecks
import Definitions.hex_c0.hex_ee.Def_MIPRE_Foundations_Introspection_HonestHidingAcceptance
import Definitions.hex_89.hex_84.Def_MIPRE_Foundations_Introspection_HidingMaps
import Definitions.hex_3e.hex_f1.Def_MIPRE_Foundations_Introspection_ConditionalNormalizerIdeal
import Definitions.hex_69.hex_6b.Def_MIPRE_Foundations_Introspection_HonestPauliRegister
import Definitions.hex_a4.hex_4a.Def_MIPRE_Background_LIDT_Adapter_Value
import Definitions.hex_01.hex_d9.Def_MIPRE_Foundations_Swap
import Definitions.hex_57.hex_42.Def_MIPRE_Foundations_Introspection_ValueStability
import Definitions.hex_54.hex_63.Def_MIPRE_Foundations_Introspection_IsometricStrategy
import Definitions.hex_f7.hex_ae.Def_MIPRE_Foundations_Introspection_HidingBaseOperators
import Definitions.hex_2b.hex_d1.Def_MIPRE_Background_QLD_Win
import Definitions.hex_21.hex_65.Def_MIPRE_Background_QLD_Anticomm
import Definitions.hex_d9.hex_fe.Def_MIPRE_Background_QLD_WinMS
import Definitions.hex_ae.hex_0d.Def_MIPRE_Background_Orthonormalization_Orthogonalization_Positivity
import Definitions.hex_eb.hex_d8.Def_MIPRE_Background_Orthonormalization_Orthogonalization_PhiNorm
import Definitions.hex_05.hex_76.Def_MIPRE_Background_Orthonormalization_Orthogonalization_IsometryData
import Definitions.hex_f4.hex_e2.Def_MIPRE_Background_Orthonormalization_Orthogonalization_Assembly
import Definitions.hex_7b.hex_c4.Def_MIPRE_Background_Orthonormalization_Orthogonalization_FinDim_JointDiag
import Definitions.hex_16.hex_38.Def_MIPRE_Background_Orthonormalization_Orthogonalization_FinDim_Blocks
import Definitions.hex_b7.hex_5a.Def_MIPRE_Background_Orthonormalization_Orthogonalization_FinDim_Main
import Definitions.hex_91.hex_e6.Def_MIPRE_Background_QLD_Ortho
import Definitions.hex_73.hex_6c.Def_MIPRE_Background_QLD_Consistency
import Definitions.hex_c2.hex_3a.Def_MIPRE_Background_QLD_Commutation
import Definitions.hex_f1.hex_8b.Def_MIPRE_Background_QLD_Expanded
import Definitions.hex_d6.hex_cd.Def_MIPRE_Background_QLD_Swap
import Definitions.hex_4f.hex_67.Def_MIPRE_Background_QLD_Combined
import Definitions.hex_95.hex_70.Def_MIPRE_Background_QLD_Lines
import Definitions.hex_b6.hex_9e.Def_MIPRE_Foundations_Blocks
import Definitions.hex_fd.hex_26.Def_MIPRE_Background_QLD_Padded
import Definitions.hex_e7.hex_08.Def_MIPRE_Background_QLD_Product
import Definitions.hex_6a.hex_42.Def_MIPRE_Background_QLD_Combine
import Definitions.hex_66.hex_ed.Def_MIPRE_Background_QLD_Legalize
import Definitions.hex_8d.hex_26.Def_MIPRE_Background_QLD_PaddedLines
import Definitions.hex_07.hex_4f.Def_MIPRE_Background_QLD_PaddedStrategy
import Definitions.hex_f3.hex_a9.Def_MIPRE_Background_QLD_Dummy
import Definitions.hex_34.hex_ae.Def_MIPRE_Background_QLD_Products
import Definitions.hex_9b.hex_3b.Def_MIPRE_Background_QLD_Linear
import Definitions.hex_85.hex_bd.Def_MIPRE_Background_QLD_Separate
import Definitions.hex_36.hex_af.Def_MIPRE_Background_QLD_Simul
import Definitions.hex_29.hex_15.Def_MIPRE_Background_QLD_Complete
import Definitions.hex_df.hex_fe.Def_MIPRE_Background_QLD_PauliBasis
import Definitions.hex_8e.hex_85.Def_MIPRE_Background_QLD_Multilinear
import Definitions.hex_46.hex_b2.Def_MIPRE_Background_QLD_ExactPauli
import Definitions.hex_b8.hex_9e.Def_MIPRE_Background_QLD_SwapUnitary
import Definitions.hex_c8.hex_e6.Def_MIPRE_Background_QLD_MTilde
import Definitions.hex_7d.hex_1c.Def_MIPRE_Background_QLD_Pulling
import Definitions.hex_b3.hex_a2.Def_MIPRE_Background_QLD_SwapMeasure
import Definitions.hex_02.hex_05.Def_MIPRE_Background_QLD_PaddedValue
import Definitions.hex_37.hex_15.Def_MIPRE_Background_LIDT_Adapter_Registers
import Definitions.hex_ab.hex_e4.Def_MIPRE_Background_QLD_PaddedLIDT
import Definitions.hex_ec.hex_ea.Def_MIPRE_Background_QLD_ChainProbe
import Definitions.hex_13.hex_7a.Def_MIPRE_Background_QLD_TwoPairs
import Definitions.hex_f8.hex_44.Def_MIPRE_Background_QLD_Mirror
import Definitions.hex_40.hex_ec.Def_MIPRE_Background_QLD_MirrorExists
import Definitions.hex_9d.hex_a9.Def_MIPRE_Background_QLD_SwapState
import Definitions.hex_f2.hex_cf.Def_MIPRE_Background_QLD_Chain
import Definitions.hex_9d.hex_a2.Def_MIPRE_Background_QLD_ChainAssembly
import Definitions.hex_c8.hex_f8.Def_MIPRE_Background_QLD_SelfCons
import Definitions.hex_9e.hex_6f.Def_MIPRE_Background_QLD_SwapItemOne
import Definitions.hex_5e.hex_6b.Def_MIPRE_Background_QLD_PhysEmbed
import Definitions.hex_45.hex_be.Def_MIPRE_Background_QLD_ErrorShape
import Definitions.hex_b3.hex_b7.Def_MIPRE_Background_QLD_SwapItemTwo
import Definitions.hex_5b.hex_4b.Def_MIPRE_Background_QLD_QLDError
import Definitions.hex_e8.hex_d3.Def_MIPRE_Background_QLD_RegisterForm
import Theorems.hex_58.hex_60.Thm_MIPRE_Introspection_norm_evec_comp_equiv
import Theorems.hex_8b.hex_d7.Thm_MIPRE_Introspection_registerOp_kronecker
import Theorems.hex_02.hex_96.Thm_MIPRE_Introspection_registerOp_mulVec
import Theorems.hex_4b.hex_e0.Thm_MIPRE_IsPVM_aOp
import Theorems.hex_ae.hex_18.Thm_MIPRE_IsPVM_posSemidef
import Theorems.hex_64.hex_1e.Thm_MIPRE_POVM_sum_val
import Theorems.hex_4c.hex_cd.Thm_MIPRE_QLD_exists_phys_of_regime
import Theorems.hex_23.hex_0b.Thm_MIPRE_QLD_sum_snorm_sq_aOp_sub_bOp_le
import Theorems.hex_ef.hex_26.Thm_MIPRE_Weyl_proj_mul_proj
import Theorems.hex_bf.hex_ea.Thm_MIPRE_Weyl_stateVec_epr
import Theorems.hex_93.hex_22.Thm_MIPRE_Weyl_sum_proj
import Theorems.hex_82.hex_6c.Thm_MIPRE_aOp_sub
import Theorems.hex_e9.hex_d4.Thm_MIPRE_ancillaEmbed_isometry
import Theorems.hex_a2.hex_c3.Thm_MIPRE_bornProb_nonneg
import Theorems.hex_ea.hex_98.Thm_MIPRE_mulVec_kron_kron_expVec
import Theorems.hex_0f.hex_0a.Thm_MIPRE_norm_evec_expVec
import Theorems.hex_bc.hex_3c.Thm_MIPRE_star_sgn

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE
noncomputable section
open Finset Matrix
open scoped ComplexOrder MatrixOrder
variable {N : Type*} [Fintype N]
omit [Fintype N] in
theorem evec_sub (v w : N → ℂ) : evec (v - w) = evec v - evec w := rfl
end
end MIPRE

namespace MIPRE
noncomputable section
open Finset Matrix
open scoped ComplexOrder MatrixOrder
variable {N : Type*} [Fintype N]
/-- The sesquilinear form of two matrices applied to the same vector, moved onto one side:
`⟨A v, B v⟩ = ⟨v, A† B v⟩`. -/
theorem star_mulVec_dotProduct {M : Type*} [Fintype M] (A B : Matrix M N ℂ) (v : N → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (B *ᵥ v) = star v ⬝ᵥ ((Aᴴ * B) *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
end
end MIPRE

namespace MIPRE
noncomputable section
open Finset Matrix
open scoped ComplexOrder MatrixOrder
variable {N : Type*} [Fintype N]
theorem norm_evec_sq (v : N → ℂ) : ‖evec v‖ ^ 2 = (star v ⬝ᵥ v).re := by
  classical
  rw [evec, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : star v i * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
    norm_cast
  rw [h, Complex.ofReal_re]
end
end MIPRE

namespace MIPRE
noncomputable section
open Finset Matrix
open scoped ComplexOrder MatrixOrder
variable {N : Type*} [Fintype N]
theorem norm_evec_mulVec_sq {M : Type*} [Fintype M] (A : Matrix M N ℂ) (v : N → ℂ) :
    ‖evec (A *ᵥ v)‖ ^ 2 = (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re := by
  rw [norm_evec_sq, star_mulVec_dotProduct]
end
end MIPRE

namespace MIPRE
noncomputable section
open Finset Matrix
open scoped ComplexOrder MatrixOrder
variable {N : Type*} [Fintype N]
/-- **A rectangular isometry preserves the norm.** -/
theorem norm_evec_mulVec_eq {M : Type*} [Fintype M] {A : Matrix M N ℂ} [DecidableEq N]
    (h : Aᴴ * A = 1) (v : N → ℂ) : ‖evec (A *ᵥ v)‖ = ‖evec v‖ := by
  have hsq : ‖evec (A *ᵥ v)‖ ^ 2 = ‖evec v‖ ^ 2 := by
    rw [norm_evec_mulVec_sq, h, Matrix.one_mulVec, norm_evec_sq]
  nlinarith [norm_nonneg (evec (A *ᵥ v)), norm_nonneg (evec v), hsq]
end
end MIPRE

namespace MIPRE
noncomputable section
open Finset Matrix
open scoped ComplexOrder MatrixOrder
open Kronecker
set_option linter.unusedSectionVars false
variable {N : Type*} [Fintype N]
variable [DecidableEq N]
variable {HA HB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
theorem bOp_add (X Y : Matrix HB HB ℂ) :
    bOp (X + Y) = (bOp X : Matrix (HA × HB) _ ℂ) + bOp Y := Matrix.kronecker_add _ _ _
end
end MIPRE

namespace MIPRE
noncomputable section
open Finset Matrix
open scoped ComplexOrder MatrixOrder
open Kronecker
set_option linter.unusedSectionVars false
variable {N : Type*} [Fintype N]
variable [DecidableEq N]
variable {HA HB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
theorem bOp_smul (c : ℂ) (X : Matrix HB HB ℂ) :
    bOp (c • X) = c • (bOp X : Matrix (HA × HB) _ ℂ) := Matrix.kronecker_smul _ _ _
end
end MIPRE

namespace MIPRE
noncomputable section
open Finset Matrix
open scoped ComplexOrder MatrixOrder
open Kronecker
set_option linter.unusedSectionVars false
variable {N : Type*} [Fintype N]
variable [DecidableEq N]
variable {HA HB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
theorem bOp_sub (X Y : Matrix HB HB ℂ) :
    bOp (X - Y) = (bOp X : Matrix (HA × HB) _ ℂ) - bOp Y := by
  have h : X - Y = X + (-1 : ℂ) • Y := by module
  rw [h, bOp_add, bOp_smul]
  module
end
end MIPRE

namespace MIPRE
noncomputable section
open Finset Matrix Kronecker
open scoped ComplexOrder MatrixOrder
variable {X Y A B C dA dB : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [DecidableEq C] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
variable {G : Game X Y A B} {ψ : dA × dB → ℂ} {MA : X → POVM A dA} {MB : Y → POVM B dB}
variable {ε : ℝ}
variable {ψ : dA × dB → ℂ}
omit [DecidableEq dA] [DecidableEq dB] in
theorem mulVec_kronecker_swapVec (X : Matrix dB dB ℂ) (Y : Matrix dA dA ℂ)
    (ψ : dA × dB → ℂ) :
    (X ⊗ₖ Y) *ᵥ swapVec ψ = swapVec ((Y ⊗ₖ X) *ᵥ ψ) := by
  classical
  funext p
  obtain ⟨j, i⟩ := p
  show ∑ q : dB × dA, (X ⊗ₖ Y) (j, i) q * swapVec ψ q
      = ∑ q : dA × dB, (Y ⊗ₖ X) (i, j) q * ψ q
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  show X j j' * Y i i' * ψ (i', j') = Y i i' * X j j' * ψ (i', j')
  ring
end
end MIPRE

namespace MIPRE
noncomputable section
open Finset Matrix Kronecker
open scoped ComplexOrder MatrixOrder
variable {X Y A B C dA dB : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [DecidableEq C] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
variable {G : Game X Y A B} {ψ : dA × dB → ℂ} {MA : X → POVM A dA} {MB : Y → POVM B dB}
variable {ε : ℝ}
variable {ψ : dA × dB → ℂ}
omit [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] in
theorem swapVec_sub (u v : dA × dB → ℂ) :
    swapVec (u - v) = swapVec u - swapVec v := rfl
end
end MIPRE

namespace MIPRE
noncomputable section
open Finset Matrix Kronecker
open scoped ComplexOrder MatrixOrder
variable {X Y A B C dA dB : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [DecidableEq C] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
variable {G : Game X Y A B} {ψ : dA × dB → ℂ} {MA : X → POVM A dA} {MB : Y → POVM B dB}
variable {ε : ℝ}
variable {ψ : dA × dB → ℂ}
omit [DecidableEq dA] [DecidableEq dB] in
theorem norm_swapVec (v : dA × dB → ℂ) : ‖evec (swapVec v)‖ = ‖evec v‖ := by
  classical
  rw [evec, evec, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Fintype.sum_equiv (Equiv.prodComm dB dA) _ _ fun _ => rfl
end
end MIPRE

namespace MIPRE.Weyl
noncomputable section
open Finset Matrix
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- The defining Fourier average, as a rewrite. -/
theorem proj_def (w : (n → F) → Matrix (n → F) (n → F) ℂ) (e : n → F) :
    proj w e = (Fintype.card (n → F) : ℂ)⁻¹ • ∑ a : n → F, sgn (trDot a e) • w a := rfl
end
end MIPRE.Weyl

namespace MIPRE.Weyl
noncomputable section
open Finset Matrix
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {w : (n → F) → Matrix (n → F) (n → F) ℂ}
/-- The projectors are self-adjoint. -/
theorem proj_conjTranspose (hw : IsWeylFamily w) (e : n → F) : (proj w e)ᴴ = proj w e := by
  classical
  rw [proj_def w e, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    Finset.sum_congr rfl fun a (_ : a ∈ univ) => by
      rw [Matrix.conjTranspose_smul, hw.selfAdjoint a, star_sgn]]
  congr 1
  simp
end
end MIPRE.Weyl

namespace MIPRE
noncomputable section
open Finset Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option linter.unusedSectionVars false
variable {N : Type*} [Fintype N]
variable [DecidableEq N]
/-- **A projection is bounded by the identity.** -/
theorem proj_le_one {P : Matrix N N ℂ} (hsa : Pᴴ = P) (hidem : P * P = P) :
    P ≤ (1 : Matrix N N ℂ) := by
  refine sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ?_)
  have h : (1 : Matrix N N ℂ) - P = ((1 : Matrix N N ℂ) - P)ᴴ * ((1 : Matrix N N ℂ) - P) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hsa, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hidem]
    abel
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _
end
end MIPRE

namespace MIPRE
noncomputable section
open Finset Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option linter.unusedSectionVars false
variable {A : Type*} [Fintype A] [DecidableEq A]
  {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
theorem norm_evec_eq_one_of_unit {ψ : dA × dB → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) : ‖evec ψ‖ = 1 := by
  have h : ‖evec ψ‖ ^ 2 = 1 := by rw [norm_evec_sq, hψ, Complex.one_re]
  nlinarith [norm_nonneg (evec ψ), h]
end
end MIPRE

namespace MIPRE.LIDT
section
theorem one_le_clA : (1 : ℝ) ≤ clA := by rw [clA]; norm_num
end
end MIPRE.LIDT

namespace MIPRE.Weyl
noncomputable section
open Finset Matrix MIPRE
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- The same for the spectral projectors of either family, which are built from the operators by
a real Fourier average and are therefore symmetric too. -/
theorem stateVec_epr_proj {w : (n → F) → Matrix (n → F) (n → F) ℂ}
    (hw : ∀ a, (w a)ᵀ = w a) (e : n → F) :
    stateVec (epr (F := F) (n := n)) (proj w e) = stateVecB epr (proj w e) := by
  rw [stateVec_epr]
  congr 1
  rw [proj_def, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [Matrix.transpose_smul, hw a]
end
end MIPRE.Weyl

namespace MIPRE.Introspection
noncomputable section
open Finset Matrix Classical
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {I J R H K : Type*}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K]
/-- The finite-basis EPR definition agrees literally with the Weyl-register definition. -/
theorem registerEPR_eq_weyl {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] {ι : Type*} [Fintype ι] [DecidableEq ι] :
    registerEPR (ι → F) = Weyl.epr (F := F) (n := ι) := rfl
end
end MIPRE.Introspection

namespace MIPRE.Introspection
noncomputable section
open Finset Matrix Classical
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {I J R H K : Type*}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K]
/-- Unit normalization for a nonempty finite EPR basis. -/
theorem registerEPR_norm [Nonempty I] : ‖evec (registerEPR I)‖ = 1 := by
  have hc : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card I) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  rw [evec, EuclideanSpace.norm_eq]
  simp only [registerEPR, Fintype.sum_prod_type]
  simp only [apply_ite norm, norm_zero, zero_pow (by decide : 2 ≠ 0),
    ite_pow, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hc.le]
  rw [mul_inv_cancel₀ hc.ne', Real.sqrt_one]
end
end MIPRE.Introspection

namespace MIPRE.Introspection
noncomputable section
open Finset Matrix Classical
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {I J R H K : Type*}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K]
theorem registerState_norm [Nonempty I] (ξ : H × K → ℂ) (hξ : ‖evec ξ‖ = 1) :
    ‖evec (registerState I ξ)‖ = 1 := by
  rw [registerState, norm_evec_expVec, registerEPR_norm, hξ, one_mul]
end
end MIPRE.Introspection

namespace MIPRE.Introspection
noncomputable section
open Finset Matrix Classical
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {H K R S A B X Y : Type*}
  [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
theorem isometricTensor_isometry (V : Matrix R H ℂ) (W : Matrix S K ℂ)
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) :
    (V ⊗ₖ W)ᴴ * (V ⊗ₖ W) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    hV, hW, Matrix.one_kronecker_one]
end
end MIPRE.Introspection

namespace MIPRE.Introspection
noncomputable section
open Finset Matrix Classical
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {H K R S A B X Y : Type*}
  [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
theorem isometricState_norm (V : Matrix R H ℂ) (W : Matrix S K ℂ)
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (ψ : H × K → ℂ) :
    ‖evec (isometricState V W ψ)‖ = ‖evec ψ‖ :=
  norm_evec_mulVec_eq (isometricTensor_isometry V W hV hW) ψ
end
end MIPRE.Introspection

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.LowDegree MIPRE.LIDT
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m] {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
theorem weylOf_transpose (W : Bas) (a : Anc F m) : (weylOf W a)ᵀ = weylOf W a := by
  cases W
  · exact wX_transpose a
  · exact wZ_transpose a
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE
open scoped Kronecker ComplexOrder MatrixOrder
variable {H K R S : Type*} [Fintype H] [Fintype K] [Fintype R] [Fintype S]
variable [DecidableEq H] [DecidableEq K]
omit [Fintype K] [Fintype S] [DecidableEq K] in
/-- **Conjugating a POVM by an isometry gives a sub-POVM**: each element stays positive, and the
elements sum to `U U^†`, a projection, hence at most the identity. -/
theorem conj_isometry_subPOVM {Λ : Type*} [Fintype Λ] [DecidableEq R] {U : Matrix R H ℂ}
    (hU : Uᴴ * U = 1) {A : Λ → Matrix H H ℂ} (hA0 : ∀ h, 0 ≤ A h) (hA1 : ∑ h, A h = 1) :
    (∀ h, 0 ≤ U * A h * Uᴴ) ∧ ∑ h, U * A h * Uᴴ ≤ 1 := by
  refine ⟨fun h => Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp (hA0 h)).mul_mul_conjTranspose_same U), ?_⟩
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hA1, Matrix.mul_one]
  refine proj_le_one (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]) ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE
open scoped Kronecker ComplexOrder MatrixOrder
variable {N K Λ : Type*} [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K] [Fintype Λ]
/-- **On a state where `tau_h` on Alice's side acts as `T_h` on Bob's, a one-party deviation from
`tau_h` is the cross-party deviation from `T_h`.** -/
theorem snorm_aOp_sub_aOp_eq_of_move {Δ : N × K → ℂ} {τ : Matrix N N ℂ} {T : Matrix K K ℂ}
    (hmove : (aOp τ : Matrix (N × K) (N × K) ℂ) *ᵥ Δ = bOp T *ᵥ Δ) (A : Matrix N N ℂ) :
    snorm Δ ((aOp A : Matrix (N × K) (N × K) ℂ) - aOp τ)
      = snorm Δ ((aOp A : Matrix (N × K) (N × K) ℂ) - bOp T) := by
  rw [snorm, snorm, Matrix.sub_mulVec, Matrix.sub_mulVec, hmove]
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE
open scoped Kronecker ComplexOrder MatrixOrder
variable {N K Λ : Type*} [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K] [Fintype Λ]
/-- **The trivial bound.** On a state where `tau_h` on Alice's side acts as the projective `T_h`
on Bob's, the summed deviation of any sub-POVM from `tau` is at most `2`: it is twice the
disagreement with `T`, and agreement is nonnegative. -/
theorem sum_snorm_sq_aOp_sub_aOp_le_two {Δ : N × K → ℂ} (hΔ : ‖evec Δ‖ = 1)
    {X τ : Λ → Matrix N N ℂ} (hX0 : ∀ h, 0 ≤ X h) (hX1 : ∑ h, X h ≤ 1)
    {T : Λ → Matrix K K ℂ} (hT : IsPVM T)
    (hmove : ∀ h, (aOp (τ h) : Matrix (N × K) (N × K) ℂ) *ᵥ Δ = bOp (T h) *ᵥ Δ) :
    ∑ h, snorm Δ ((aOp (X h) : Matrix (N × K) (N × K) ℂ) - aOp (τ h)) ^ 2 ≤ 2 := by
  simp only [snorm_aOp_sub_aOp_eq_of_move (hmove _)]
  have hX := sum_snorm_sq_aOp_sub_bOp_le hΔ hX0 hX1 hT
  have hnn : 0 ≤ ∑ h, bornProb Δ (X h) (T h) := Finset.sum_nonneg fun h _ =>
    bornProb_nonneg Δ (Matrix.nonneg_iff_posSemidef.mp (hX0 h)) (hT.posSemidef h)
  linarith
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE
open scoped Kronecker ComplexOrder MatrixOrder
variable {N K Λ : Type*} [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K] [Fintype Λ]
omit [DecidableEq N] in
/-- Bob's one-party deviation is Alice's on the swapped state. -/
theorem snorm_swapVec_aOp_sub_aOp (Δ : K × N → ℂ) (A B : Matrix N N ℂ) :
    snorm (swapVec Δ) ((aOp A : Matrix (N × K) (N × K) ℂ) - aOp B)
      = snorm Δ ((bOp A : Matrix (K × N) (K × N) ℂ) - bOp B) := by
  rw [snorm, snorm, Matrix.sub_mulVec, Matrix.sub_mulVec, aOp, aOp, mulVec_kronecker_swapVec,
    mulVec_kronecker_swapVec, ← swapVec_sub, norm_swapVec, bOp, bOp]
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE
open scoped Kronecker ComplexOrder MatrixOrder
variable {N K Λ : Type*} [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K] [Fintype Λ]
/-- **The trivial bound, Bob's half.** -/
theorem sum_snorm_sq_bOp_sub_bOp_le_two {Δ : K × N → ℂ} (hΔ : ‖evec Δ‖ = 1)
    {X τ : Λ → Matrix N N ℂ} (hX0 : ∀ h, 0 ≤ X h) (hX1 : ∑ h, X h ≤ 1)
    {T : Λ → Matrix K K ℂ} (hT : IsPVM T)
    (hmove : ∀ h, (bOp (τ h) : Matrix (K × N) (K × N) ℂ) *ᵥ Δ = aOp (T h) *ᵥ Δ) :
    ∑ h, snorm Δ ((bOp (X h) : Matrix (K × N) (K × N) ℂ) - bOp (τ h)) ^ 2 ≤ 2 := by
  simp only [← snorm_swapVec_aOp_sub_aOp]
  refine sum_snorm_sq_aOp_sub_aOp_le_two ((norm_swapVec Δ).trans hΔ) hX0 hX1 hT fun h => ?_
  rw [aOp, bOp, mulVec_kronecker_swapVec, mulVec_kronecker_swapVec]
  exact congrArg swapVec (hmove h)
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LIDT.Adapter
open scoped Kronecker ComplexOrder MatrixOrder
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]
variable {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
theorem deltaGS_nonneg {q m d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ deltaGS q m d ε := by
  unfold deltaGS deltaPairs deltaPairsD kappaPairs deltaQ
  positivity
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LowDegree MIPRE.Weyl
open scoped Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 1000
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]
variable {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  {ψ : dA × dB → ℂ} {MA : Question F m → POVM (Answer F m d) dA}
  {MB : Question F m → POVM (Answer F m d) dB} {δ : ℝ}
/-- **A Weyl family's spectral projectors are a projective measurement.** The three facts are in
Foundations one by one; this is them bundled, which is the form `isPVM_kron` consumes. -/
theorem isPVM_proj {n : Type*} [Fintype n] [DecidableEq n]
    {w : (n → F) → Matrix (n → F) (n → F) ℂ} (hw : IsWeylFamily w) : IsPVM (proj w) where
  isSelfAdjoint e := proj_conjTranspose hw e
  idem e := by simpa using proj_mul_proj hw e e
  sum_eq_one := sum_proj hw
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
theorem deltaLD_nonneg {q m d : ℕ} (hε : 0 ≤ ε) : 0 ≤ deltaLD q m d ε := by
  have hx := deltaGS_nonneg (q := q) (m := m) (d := d) hε
  have hA : 0 ≤ clA := by linarith [one_le_clA]
  unfold deltaLD deltaCL
  positivity
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
theorem deltaS_nonneg {q : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) : 0 ≤ deltaS q δ ε := by
  unfold deltaS deltaSep deltaProd
  positivity
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
theorem qldDelta_nonneg (hε : 0 ≤ ε) (m d q : ℕ) : 0 ≤ qldDelta ε m d q :=
  deltaS_nonneg (deltaLD_nonneg hε) hε
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
theorem deltaLegs_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (m d q : ℕ) :
    0 ≤ deltaLegs δ ε m d q := by
  unfold deltaLegs
  positivity
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
theorem deltaItemTwo_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (m d q : ℕ) (η : ℝ) :
    0 ≤ deltaItemTwo δ ε m d q η := by
  have h := deltaLegs_nonneg hδ hε m d q
  unfold deltaItemTwo
  positivity
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
/-- Item 2's bound of `lem:qld-swap`, along the chain, is nonnegative. -/
theorem qldItemTwo_nonneg (hε : 0 ≤ ε) (m d q : ℕ) :
    0 ≤ deltaItemTwo (qldDelta ε m d q) ε m d q (qldEta ε m d q) :=
  deltaItemTwo_nonneg (qldDelta_nonneg hε m d q) hε m d q _
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
/-- **Item 1 of `thm:qld`**: the distance itself, the square root of item 1's bound, is at most
`qldBound`. -/
theorem sqrt_qldEta_le_qldBound (hε : 0 ≤ ε) (m d q : ℕ) :
    Real.sqrt (qldEta ε m d q) ≤ qldBound ε m d q := by
  have h := qldItemTwo_nonneg hε m d q
  have hs := Real.sqrt_nonneg (qldEta ε m d q)
  unfold qldBound
  linarith
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
/-- **Item 2 of `thm:qld`**: item 2 of `lem:qld-swap` plus `8 √η`, the price of passing to the
embedding `φ` and down to the original strategy, is at most `qldBound`. -/
theorem itemTwo_le_qldBound (ε : ℝ) (m d q : ℕ) :
    deltaItemTwo (qldDelta ε m d q) ε m d q (qldEta ε m d q) + 8 * Real.sqrt (qldEta ε m d q)
      ≤ qldBound ε m d q := by
  have hs := Real.sqrt_nonneg (qldEta ε m d q)
  unfold qldBound
  linarith
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
/-- **Outside the regime, the trivial bound.** -/
theorem qldErr_of_not (h : ¬ (48 * m * d ≤ q ∧ qldHlt ε m d q < 1)) : qldErr ε m d q = 4 :=
  if_neg h
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
/-- **Inside the regime, the chain's bound, capped at the trivial one.** -/
theorem qldErr_of_regime (hq : 48 * m * d ≤ q) (hlt : qldHlt ε m d q < 1) :
    qldErr ε m d q = min (qldBound ε m d q) 4 :=
  if_pos ⟨hq, hlt⟩
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
/-- **The interface for the assembly of `thm:qld`.** A quantity that is at most the trivial bound
`4`, and at most `qldBound` wherever the chain applies, is at most `qldErr`. -/
theorem le_qldErr {x : ℝ} (h4 : x ≤ 4)
    (hB : 48 * m * d ≤ q → qldHlt ε m d q < 1 → x ≤ qldBound ε m d q) : x ≤ qldErr ε m d q := by
  by_cases h : 48 * m * d ≤ q ∧ qldHlt ε m d q < 1
  · rw [qldErr_of_regime h.1 h.2]
    exact le_min (hB h.1 h.2) h4
  · rw [qldErr_of_not h]
    exact h4
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {H T D : Type*}
/-- **It is still an isometry**: the Gram matrix is a sum over the rows, and the rows were only
relabelled. -/
theorem regFirst_isometry [Fintype H] [Fintype T] [DecidableEq D] {φ : Matrix (H × T) D ℂ}
    (hφ : φᴴ * φ = 1) : (regFirst φ)ᴴ * regFirst φ = 1 := by
  rw [regFirst, conjTranspose_submatrix,
    show (Prod.swap : T × H → H × T) = Equiv.prodComm T H from rfl,
    Matrix.submatrix_mul_equiv, hφ, submatrix_id_id]
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {H T D : Type*}
/-- **Conjugating into the register-first image is conjugating into the other one, relabelled.** -/
theorem isometricImage_regFirst [Fintype D] (φ : Matrix (H × T) D ℂ) (P : Matrix D D ℂ) :
    isometricImage (regFirst φ) P = registerOp (Equiv.prodComm T H) (φ * P * φᴴ) := rfl
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {H T D : Type*}
/-- **An operator on the register, placed first, is the same operator placed last**, relabelled. -/
theorem aOp_eq_registerOp_bOp [DecidableEq H] (τ : Matrix T T ℂ) :
    (aOp τ : Matrix (T × H) (T × H) ℂ) = registerOp (Equiv.prodComm T H) (bOp τ) := by
  ext ⟨t, h⟩ ⟨t', h'⟩
  simp only [aOp, bOp, registerOp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    kroneckerMap_apply]
  exact mul_comm _ _
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {H T D : Type*}
/-- **The consumer's local error operator is the physical one, relabelled.** -/
theorem isometricImage_regFirst_sub_aOp [Fintype H] [DecidableEq H] [Fintype T] [DecidableEq T]
    [Fintype D] (φ : Matrix (H × T) D ℂ) (P : Matrix D D ℂ) (τ : Matrix T T ℂ) :
    isometricImage (regFirst φ) P - (aOp τ : Matrix (T × H) (T × H) ℂ)
      = registerOp (Equiv.prodComm T H) (φ * P * φᴴ - bOp τ) := by
  rw [isometricImage_regFirst, aOp_eq_registerOp_bOp, registerOp_sub]
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {HA HB TA TB dA dB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  [Fintype TA] [DecidableEq TA] [Fintype TB] [DecidableEq TB] [Fintype dA] [Fintype dB]
omit [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB] [Fintype TA] [DecidableEq TA]
  [Fintype TB] [DecidableEq TB] in
/-- **Pushing a state through the register-first isometries** is pushing it through the others and
relabelling. -/
theorem isometricState_regFirst (φA : Matrix (HA × TA) dA ℂ) (φB : Matrix (HB × TB) dB ℂ)
    (ψ : dA × dB → ℂ) :
    isometricState (regFirst φA) (regFirst φB) ψ
      = ((φA ⊗ₖ φB) *ᵥ ψ) ∘ Prod.map Prod.swap Prod.swap := rfl
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {HA HB TA TB dA dB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  [Fintype TA] [DecidableEq TA] [Fintype TB] [DecidableEq TB] [Fintype dA] [Fintype dB]
/-- **A relabelling of basis vectors carries the state-dependent distance**, the operator and the
vector relabelled together. -/
theorem snorm_comp_registerOp {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (e : I ≃ J) (v : J → ℂ) (X : Matrix J J ℂ) :
    snorm (v ∘ e) (registerOp e X) = snorm v X := by
  rw [snorm, snorm, registerOp_mulVec, norm_evec_comp_equiv]
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {HA HB TA TB dA dB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  [Fintype TA] [DecidableEq TA] [Fintype TB] [DecidableEq TB] [Fintype dA] [Fintype dB]
/-- Alice's local operator, relabelled on her side, is the bipartite operator relabelled on both. -/
theorem aOp_registerOp_prodCongr {I J K L : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (e : I ≃ J) (f : K ≃ L) (X : Matrix J J ℂ) :
    (aOp (registerOp e X) : Matrix (I × K) (I × K) ℂ) = registerOp (e.prodCongr f) (aOp X) := by
  rw [aOp, aOp, registerOp_kronecker, registerOp_one]
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {HA HB TA TB dA dB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  [Fintype TA] [DecidableEq TA] [Fintype TB] [DecidableEq TB] [Fintype dA] [Fintype dB]
/-- And Bob's. -/
theorem bOp_registerOp_prodCongr {I J K L : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (e : I ≃ J) (f : K ≃ L) (Y : Matrix L L ℂ) :
    (bOp (registerOp f Y) : Matrix (I × K) (I × K) ℂ) = registerOp (e.prodCongr f) (bOp Y) := by
  rw [bOp, bOp, registerOp_kronecker, registerOp_one]
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {HA HB TA TB dA dB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  [Fintype TA] [DecidableEq TA] [Fintype TB] [DecidableEq TB] [Fintype dA] [Fintype dB]
/-- **Alice's error, on any state, reads the same on either cut.** -/
theorem snorm_comp_regSwap_alice (v : (HA × TA) × (HB × TB) → ℂ) (φA : Matrix (HA × TA) dA ℂ)
    (P : Matrix dA dA ℂ) (τ : Matrix TA TA ℂ) :
    snorm (v ∘ Prod.map Prod.swap Prod.swap)
        (aOp (isometricImage (regFirst φA) P - aOp τ) :
          Matrix ((TA × HA) × (TB × HB)) ((TA × HA) × (TB × HB)) ℂ)
      = snorm v (aOp (φA * P * φAᴴ - bOp τ)) := by
  rw [isometricImage_regFirst_sub_aOp,
    aOp_registerOp_prodCongr (Equiv.prodComm TA HA) (Equiv.prodComm TB HB)]
  exact snorm_comp_registerOp (regSwap HA HB TA TB) v _
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {HA HB TA TB dA dB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  [Fintype TA] [DecidableEq TA] [Fintype TB] [DecidableEq TB] [Fintype dA] [Fintype dB]
/-- **And Bob's.** -/
theorem snorm_comp_regSwap_bob (v : (HA × TA) × (HB × TB) → ℂ) (φB : Matrix (HB × TB) dB ℂ)
    (Q : Matrix dB dB ℂ) (τ : Matrix TB TB ℂ) :
    snorm (v ∘ Prod.map Prod.swap Prod.swap)
        (bOp (isometricImage (regFirst φB) Q - aOp τ) :
          Matrix ((TA × HA) × (TB × HB)) ((TA × HA) × (TB × HB)) ℂ)
      = snorm v (bOp (φB * Q * φBᴴ - bOp τ)) := by
  rw [isometricImage_regFirst_sub_aOp,
    bOp_registerOp_prodCongr (Equiv.prodComm TA HA) (Equiv.prodComm TB HB)]
  exact snorm_comp_registerOp (regSwap HA HB TA TB) v _
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {n : Type*} [Fintype n] [DecidableEq n]
  {HA HB dA dB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  [Fintype dA] [Fintype dB]
omit [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB] in
/-- **The consumer's product state is the swap lemma's, relabelled.** Both are `aux ⊗ EPR`; they
differ only in which end of each party's register the half of the pair sits at. -/
theorem registerState_eq_outerUnVec (aux : HA × HB → ℂ) :
    registerState (n → F) aux
      = outerUnVec (auxVec (F := F) (n := n) aux) ∘ Prod.map Prod.swap Prod.swap := by
  funext p
  obtain ⟨⟨a, x⟩, ⟨b, y⟩⟩ := p
  show registerEPR (n → F) (a, b) * aux (x, y) = aux (x, y) * epr (F := F) (n := n) (a, b)
  rw [registerEPR_eq_weyl, mul_comm]
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {n : Type*} [Fintype n] [DecidableEq n]
  {HA HB dA dB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  [Fintype dA] [Fintype dB]
/-- **Item 1's distance, in the consumer's form.** With the register moved to the front of both
isometries, the pushed-forward state's distance to `registerState` is the physical distance to
the product state. -/
theorem norm_isometricState_sub_registerState (φA : Matrix (HA × (n → F)) dA ℂ)
    (φB : Matrix (HB × (n → F)) dB ℂ) (ψ : dA × dB → ℂ) (aux : HA × HB → ℂ) :
    ‖evec (isometricState (regFirst φA) (regFirst φB) ψ - registerState (n → F) aux)‖
      = ‖evec ((φA ⊗ₖ φB) *ᵥ ψ - outerUnVec (auxVec (F := F) (n := n) aux))‖ := by
  rw [isometricState_regFirst, registerState_eq_outerUnVec, ← Pi.sub_comp]
  exact norm_evec_comp_equiv (regSwap HA HB (n → F) (n → F)) _
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {n : Type*} [Fintype n] [DecidableEq n]
  {HA HB dA dB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  [Fintype dA] [Fintype dB]
/-- **Alice's item-2 error, in the consumer's form**: the conjugated measurement against an honest
operator on the register, on `registerState`, is the physical conjugate against `Id ⊗ τ` on the
physical product state. -/
theorem snorm_registerState_alice (φA : Matrix (HA × (n → F)) dA ℂ) (P : Matrix dA dA ℂ)
    (τ : Matrix (n → F) (n → F) ℂ) (aux : HA × HB → ℂ) :
    snorm (registerState (n → F) aux) (aOp (isometricImage (regFirst φA) P - aOp τ))
      = snorm (outerUnVec (auxVec (F := F) (n := n) aux)) (aOp (φA * P * φAᴴ - bOp τ)) := by
  rw [registerState_eq_outerUnVec]
  exact snorm_comp_regSwap_alice _ φA P τ
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {n : Type*} [Fintype n] [DecidableEq n]
  {HA HB dA dB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  [Fintype dA] [Fintype dB]
/-- **Bob's.** -/
theorem snorm_registerState_bob (φB : Matrix (HB × (n → F)) dB ℂ) (Q : Matrix dB dB ℂ)
    (τ : Matrix (n → F) (n → F) ℂ) (aux : HA × HB → ℂ) :
    snorm (registerState (n → F) aux) (bOp (isometricImage (regFirst φB) Q - aOp τ))
      = snorm (outerUnVec (auxVec (F := F) (n := n) aux)) (bOp (φB * Q * φBᴴ - bOp τ)) := by
  rw [registerState_eq_outerUnVec]
  exact snorm_comp_regSwap_bob _ φB Q τ
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {n : Type*} [Fintype n] [DecidableEq n]
  {HA HB dA dB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  [Fintype dA] [Fintype dB]
/-- **A symmetric spectral projector moves across the pair on the register-first product state**:
`registerState`'s form of `mulVec_auxVec_proj`. On the pair itself this is `stateVec_epr_proj`;
the auxiliary factor is a spectator. -/
theorem registerState_move (aux : HA × HB → ℂ) {w : (n → F) → Matrix (n → F) (n → F) ℂ}
    (hw : ∀ a, (w a)ᵀ = w a) (e : n → F) :
    (aOp (aOp (proj w e)) :
        Matrix (((n → F) × HA) × ((n → F) × HB)) (((n → F) × HA) × ((n → F) × HB)) ℂ)
        *ᵥ registerState (n → F) aux
      = bOp (aOp (proj w e)) *ᵥ registerState (n → F) aux := by
  have hP : (aOp (proj w e) : Matrix ((n → F) × (n → F)) ((n → F) × (n → F)) ℂ)
        *ᵥ epr (F := F) (n := n) = bOp (proj w e) *ᵥ epr :=
    congrArg WithLp.ofLp (stateVec_epr_proj hw e)
  rw [registerState, aOp, aOp, bOp, aOp,
    show (1 : Matrix ((n → F) × HB) ((n → F) × HB) ℂ)
      = (1 : Matrix (n → F) (n → F) ℂ) ⊗ₖ (1 : Matrix HB HB ℂ) from one_kronecker_one.symm,
    show (1 : Matrix ((n → F) × HA) ((n → F) × HA) ℂ)
      = (1 : Matrix (n → F) (n → F) ℂ) ⊗ₖ (1 : Matrix HA HA ℂ) from one_kronecker_one.symm,
    mulVec_kron_kron_expVec, mulVec_kron_kron_expVec]
  exact congrArg (expVec · _) hP
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.LIDT MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 1000
/-- **Two unit vectors are at distance at most `2`.** -/
theorem norm_evec_sub_le_two {N : Type*} [Fintype N] {v w : N → ℂ} (hv : ‖evec v‖ = 1)
    (hw : ‖evec w‖ = 1) : ‖evec (v - w)‖ ≤ 2 := by
  rw [evec_sub]
  calc ‖evec v - evec w‖ ≤ ‖evec v‖ + ‖evec w‖ := norm_sub_le _ _
    _ = 2 := by rw [hv, hw]; norm_num
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.LIDT MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 1000
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m : ℕ}
  [NeZero m] {HA HB dA dB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
omit [Algebra (ZMod 2) F] [NeZero m] in
/-- **Item 1's trivial bound**: for any pair of isometries and any unit `aux`, the distance is at
most `2`, both states being unit vectors. -/
theorem norm_isometricState_sub_registerState_le_two {VA : Matrix (Anc F m × HA) dA ℂ}
    {VB : Matrix (Anc F m × HB) dB ℂ} (hVA : VAᴴ * VA = 1) (hVB : VBᴴ * VB = 1)
    {ψ : dA × dB → ℂ} (hψ : ‖evec ψ‖ = 1) {aux : HA × HB → ℂ} (haux : ‖evec aux‖ = 1) :
    ‖evec (isometricState VA VB ψ - registerState (Anc F m) aux)‖ ≤ 2 :=
  norm_evec_sub_le_two ((isometricState_norm VA VB hVA hVB ψ).trans hψ)
    (registerState_norm aux haux)
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.LIDT MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 1000
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m : ℕ}
  [NeZero m] {HA HB dA dB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
/-- **Item 2's trivial bound, Alice's half**: for any isometry and any POVM, the summed squared
distance of the conjugated POVM from the honest projectors on the register is at most `2`. On
`registerState` the honest projector on Alice's register acts as the same projector on Bob's
(`registerState_move`), so this is the descent's trivial bound
(`sum_snorm_sq_aOp_sub_aOp_le_two`): twice the disagreement of a sub-POVM with a projective
measurement. -/
theorem sum_snorm_sq_registerState_alice_le_two {VA : Matrix (Anc F m × HA) dA ℂ}
    (hVA : VAᴴ * VA = 1) {aux : HA × HB → ℂ} (haux : ‖evec aux‖ = 1)
    {P : Anc F m → Matrix dA dA ℂ} (hP0 : ∀ h, 0 ≤ P h) (hP1 : ∑ h, P h = 1) (W : Bas) :
    ∑ h : Anc F m, snorm (registerState (Anc F m) aux)
        (aOp (isometricImage VA (P h) - aOp (proj (weylOf W) h))) ^ 2 ≤ 2 := by
  obtain ⟨hX0, hX1⟩ := conj_isometry_subPOVM hVA hP0 hP1
  simp only [aOp_sub]
  exact sum_snorm_sq_aOp_sub_aOp_le_two (registerState_norm aux haux) hX0 hX1
    (isPVM_proj (isWeylFamily_weylOf W)).aOp
    fun h => registerState_move aux (weylOf_transpose W) h
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.LIDT MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 1000
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m : ℕ}
  [NeZero m] {HA HB dA dB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
/-- **Item 2's trivial bound, Bob's half.** -/
theorem sum_snorm_sq_registerState_bob_le_two {VB : Matrix (Anc F m × HB) dB ℂ}
    (hVB : VBᴴ * VB = 1) {aux : HA × HB → ℂ} (haux : ‖evec aux‖ = 1)
    {Q : Anc F m → Matrix dB dB ℂ} (hQ0 : ∀ h, 0 ≤ Q h) (hQ1 : ∑ h, Q h = 1) (W : Bas) :
    ∑ h : Anc F m, snorm (registerState (Anc F m) aux)
        (bOp (isometricImage VB (Q h) - aOp (proj (weylOf W) h))) ^ 2 ≤ 2 := by
  obtain ⟨hX0, hX1⟩ := conj_isometry_subPOVM hVB hQ0 hQ1
  simp only [bOp_sub]
  exact sum_snorm_sq_bOp_sub_bOp_le_two (registerState_norm aux haux) hX0 hX1
    (isPVM_proj (isWeylFamily_weylOf W)).aOp
    fun h => (registerState_move aux (weylOf_transpose W) h).symm
end
end MIPRE.QLD

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.QLD
open Finset Matrix MIPRE MIPRE.LIDT MIPRE.Weyl MIPRE.Introspection
open scoped Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 1000
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m] {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
theorem _root_.solution (hm : m ∣ Fintype.card F) (hd : 1 ≤ d) {ψ : dA × dB → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (MA : Question F m → POVM (Answer F m d) dA)
    (MB : Question F m → POVM (Answer F m d) dB) {ε : ℝ} (hε : 0 ≤ ε)
    (hfail : 1 - povmValue (qldGame hm) ψ MA MB ≤ ε) :
    ∃ (HA HB : Type) (_ : Fintype HA) (_ : DecidableEq HA) (_ : Fintype HB) (_ : DecidableEq HB)
      (VA : Matrix (Anc F m × HA) dA ℂ) (VB : Matrix (Anc F m × HB) dB ℂ) (aux : HA × HB → ℂ),
      VAᴴ * VA = 1 ∧ VBᴴ * VB = 1 ∧ ‖evec aux‖ = 1 ∧
      ‖evec (isometricState VA VB ψ - registerState (Anc F m) aux)‖
        ≤ qldErr ε m d (Fintype.card F) ∧
      ∀ W : Bas,
        ∑ h : Anc F m, snorm (registerState (Anc F m) aux)
            (aOp (isometricImage VA (((MA (.pauli W)).map rdPauliVec).mats h).val
              - aOp (proj (weylOf W) h))) ^ 2
          ≤ qldErr ε m d (Fintype.card F) ∧
        ∑ h : Anc F m, snorm (registerState (Anc F m) aux)
            (bOp (isometricImage VB (((MB (.pauli W)).map rdPauliVec).mats h).val
              - aOp (proj (weylOf W) h))) ^ 2
          ≤ qldErr ε m d (Fintype.card F) := by
  have hψn := norm_evec_eq_one_of_unit hψ
  by_cases hreg : 48 * m * d ≤ Fintype.card F ∧ qldHlt ε m d (Fintype.card F) < 1
  · obtain ⟨HA, HB, i1, i2, i3, i4, φA, φB, aux, hA, hB, haux, h1, h2⟩ :=
      exists_phys_of_regime hm hd hψ MA MB hε hfail hreg.1 hreg.2
    have hA' := regFirst_isometry hA
    have hB' := regFirst_isometry hB
    refine ⟨HA, HB, i1, i2, i3, i4, regFirst φA, regFirst φB, aux, hA', hB', haux, ?_,
      fun W => ⟨?_, ?_⟩⟩
    · refine le_qldErr ((norm_isometricState_sub_registerState_le_two hA' hB' hψn haux).trans
        (by norm_num)) fun _ _ => ?_
      rw [norm_isometricState_sub_registerState]
      exact h1.trans (sqrt_qldEta_le_qldBound hε _ _ _)
    · refine le_qldErr ((sum_snorm_sq_registerState_alice_le_two hA' haux
        (fun h => ((MA (.pauli W)).map rdPauliVec).nonneg h)
        ((MA (.pauli W)).map rdPauliVec).sum_val W).trans (by norm_num)) fun _ _ => ?_
      simp only [snorm_registerState_alice]
      exact (h2 W).1.trans (itemTwo_le_qldBound _ _ _ _)
    · refine le_qldErr ((sum_snorm_sq_registerState_bob_le_two hB' haux
        (fun h => ((MB (.pauli W)).map rdPauliVec).nonneg h)
        ((MB (.pauli W)).map rdPauliVec).sum_val W).trans (by norm_num)) fun _ _ => ?_
      simp only [snorm_registerState_bob]
      exact (h2 W).2.trans (itemTwo_le_qldBound _ _ _ _)
  · rw [qldErr_of_not hreg]
    have hA' := regFirst_isometry (ancillaEmbed_isometry (d := dA) (0 : Anc F m))
    have hB' := regFirst_isometry (ancillaEmbed_isometry (d := dB) (0 : Anc F m))
    refine ⟨dA, dB, inferInstance, inferInstance, inferInstance, inferInstance, _, _, ψ, hA', hB',
      hψn, (norm_isometricState_sub_registerState_le_two hA' hB' hψn hψn).trans (by norm_num),
      fun W => ⟨?_, ?_⟩⟩
    · exact (sum_snorm_sq_registerState_alice_le_two hA' hψn
        (fun h => ((MA (.pauli W)).map rdPauliVec).nonneg h)
        ((MA (.pauli W)).map rdPauliVec).sum_val W).trans (by norm_num)
    · exact (sum_snorm_sq_registerState_bob_le_two hB' hψn
        (fun h => ((MB (.pauli W)).map rdPauliVec).nonneg h)
        ((MB (.pauli W)).map rdPauliVec).sum_val W).trans (by norm_num)
end MIPRE.QLD
