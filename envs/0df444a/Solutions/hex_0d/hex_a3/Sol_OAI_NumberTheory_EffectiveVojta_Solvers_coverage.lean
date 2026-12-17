-- Prove2me | solution 1 for OAI.NumberTheory.EffectiveVojta.Solvers.coverage
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T12:45:37.794984+00:00
-- url     : https://prove2.me/submissions/441cd61d-df7f-4b15-a2b0-b837832532cc

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Polynomial.Norm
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
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.EReal.Inv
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
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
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
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.MinMax
import Mathlib.Order.WithBotTop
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
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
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
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.ProxyType
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructible
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_e9.hex_c7.Def_OAIQ844VE601
import Theorems.hex_66.hex_bb.Thm_OAI_NumberTheory_EffectiveVojta_prescribed_correct_s844
import Theorems.hex_94.hex_e0.Thm_OAI_NumberTheory_EffectiveVojta_solve_correct_s844

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_AChart
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic affine charts

We use `AChart f` to package an affine open of a scheme together with
coordinates as a closed subscheme of affine space over the base.
We include construction and manipulation via raw coordinates.

`pt.Reads` is a helper for evaluation without assuming the test ring local.
-/

section
noncomputable section

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

/-! ## Affine point dictionary -/

namespace IsAffineOpen

variable {U : X.Opens} (h : IsAffineOpen U)

include h in
lemma pt_ext_reads {x y : X.pt A}
    (hx : ∀ t, x.hom t ∈ U) (hy : ∀ t, y.hom t ∈ U)
    (he : ∀ s, X.RegOn U s → ∀ a b, x.Reads s a → y.Reads s b → a = b) :
    x = y := by
  obtain ⟨f, rfl⟩ := h.exists_map_generic x hx
  obtain ⟨g, rfl⟩ := h.exists_map_generic y hy
  congr 1
  exact RingHom.ext fun a => he _ (X.regOn_rawOf U a) _ _
    ((h.generic_reads a).map f) ((h.generic_reads a).map g)

end IsAffineOpen

attribute [instance] AChart.finite AChart.dec

namespace AChart

variable {f : X ⟶ Sp R} (c : AChart f)

lemma pt_ext_of_reads {x y : X.pt A} (hx : ∀ t, x.hom t ∈ c.U) (hy : ∀ t, y.hom t ∈ c.U)
    (he : f.pt x = f.pt y) (v : c.I → A)
    (vx : ∀ i, x.Reads (c.z i) (v i)) (vy : ∀ i, y.Reads (c.z i) (v i)) : x = y := by
  apply c.aff.pt_ext_reads hx hy
  intro s hs a b ha hb
  obtain ⟨p, hp⟩ := c.gen s hs
  rw [ha.unique ((x.reads_eval₂ f _ _ vx p).congr fun t => hp _ (hx t)),
      hb.unique ((y.reads_eval₂ f _ _ vy p).congr fun t => hp _ (hy t)), he]

lemma pt_ext [IsLocalRing A] {x y : X.pt A} (hx : x.support ∈ c.U) (hy : y.support ∈ c.U)
    (he : f.pt x = f.pt y) (h : c.ev x = c.ev y) : x = y :=
  c.pt_ext_of_reads
    (fun _ => (x.specializes_support _).mem_open c.U.isOpen hx)
    (fun _ => (y.specializes_support _).mem_open c.U.isOpen hy)
    he (c.ev x) (fun i => x.reads_of_reg (c.reg i _ hx))
    (by rw [h]; exact fun i => y.reads_of_reg (c.reg i _ hy))

end AChart

/-! ## Generation and existence -/

namespace AChart

variable (f : X ⟶ Sp R) {U : X.Opens} (h : IsAffineOpen U)
variable {I : Type*} (z : I → X.Raw)

include h in
theorem exists_chart [LocallyOfFiniteType f] : ∃ c : AChart f, c.U = U := by
  classical
  let r := (f.pt h.genericPt).toRingHom
  have hmap : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom r)) := by
    rw [show Spec.map (CommRingCat.ofHom r) = h.fromSpec ≫ f from
      congrArg Scheme.pt.hom (Sp.pt_toRingHom (f.pt h.genericPt))]
    infer_instance
  have hf : RingHom.FiniteType r := HasRingHomProperty.Spec_iff.mp hmap
  let := r.toAlgebra
  obtain ⟨s, F, surj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (show Algebra.FiniteType R Γ(X, U) from hf)
  rw [aeval_unique F] at surj
  let a := F ∘ MvPolynomial.X
  refine ⟨{ U := U, aff := h, I := s, z := fun i => X.rawOf U (a i)
            reg := fun _ => X.regOn_rawOf _ _
            gen := ?_ }, rfl⟩
  exact (gen_iff f h _ a (fun _ => h.generic_reads _)).mpr surj

variable (reg : ∀ i, X.RegOn U (z i))
include h

omit h

variable {f z}

section Pullback

open CategoryTheory.Limits

variable {S : Type u} [CommRing S] {g : Y ⟶ Sp S}
  {i : Y ⟶ X} {b : Sp S ⟶ Sp R}

lemma pullback_ev [IsLocalRing A] (c : AChart f) (pb : IsPullback i g f b) (y : Y.pt A) :
    (c.pullback pb).ev y = c.ev (i.pt y) :=
  funext fun _ => (y.eval_pt ..).symm

end Pullback

end AChart

/-! ## Localization -/

namespace AChart

variable {f : X ⟶ Sp R} (c : AChart f)

variable {J : Type u}

/-! ## Local presentation -/

open Filter Topology

lemma exists_eval_fraction {x : X} (hx : x ∈ c.U) (a : X.Os x) :
    ∃ p q, IsUnit (c.eval q x) ∧ a * c.eval q x = c.eval p x := by
  let := (X.germOs c.U x hx).toAlgebra
  let P := (c.aff.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  have : IsLocalization P (X.Os x) := c.aff.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨s, t⟩, he⟩ := IsLocalization.surj P a
  obtain ⟨p, hp⟩ := c.exists_eval _ (X.regOn_rawOf c.U s)
  obtain ⟨q, hq⟩ := c.exists_eval _ (X.regOn_rawOf c.U t)
  refine ⟨p, q, ?_⟩
  rw [hq x hx, hp x hx, X.rawOf_apply _ hx, X.rawOf_apply _ hx]
  exact ⟨IsLocalization.map_units _ t, he⟩

lemma exists_eval_fraction_eventually {x : X} (hx : x ∈ c.U)
    (s : X.Raw) (hs : X.RegAt x s) :
    ∃ p q, ∀ᶠ y in 𝓝 x, IsUnit (c.eval q y) ∧ s y * c.eval q y = c.eval p y := by
  obtain ⟨p, q, hu, he⟩ := c.exists_eval_fraction hx (s x)
  have hq := c.reg_eval q _ hx
  exact ⟨p, q, (hq.eventually_isUnit hu).and
    ((hs.mul hq).eventuallyEq (c.reg_eval p _ hx) he)⟩

end AChart
end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_AffinePatchCover
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine patches, covers and pullback coordinates
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {X Y : Scheme.{0}}

namespace Patch

variable {R : Type} [CommRing R] {π : X ⟶ Sp R} (P : Patch π)
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

lemma length_coord (x : X.pt A) : (P.coord x).length = P.n :=
  List.length_ofFn

lemma pt_ext {x y : X.pt A} (hx : x.support ∈ P.U) (hy : y.support ∈ P.U)
    (he : π.pt x = π.pt y) (h : P.coord x = P.coord y) : x = y :=
  P.chart.pt_ext hx hy he (List.ofFn_injective h)

lemma exists_patch (π : X ⟶ Sp R) [LocallyOfFiniteType π] {U : X.Opens} (h : IsAffineOpen U) :
    ∃ P : Patch π, P.U = U := by
  obtain ⟨c, rfl⟩ := AChart.exists_chart π h
  exact ⟨ofChart c (Fintype.equivFin _).symm, rfl⟩

lemma exists_mem_patch_le (π : X ⟶ Sp R) [LocallyOfFiniteType π]
    {U : X.Opens} {x : X} (hx : x ∈ U) :
    ∃ P : Patch π, x ∈ P.U ∧ P.U ≤ U := by
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  obtain ⟨P, rfl⟩ := exists_patch π hV
  exact ⟨P, hxV, hVU⟩

lemma exists_cover (π : X ⟶ Sp R) [LocallyOfFiniteType π] [QuasiCompact π] :
    ∃ L : List (Patch π), ∀ x : X, ∃ P ∈ L, x ∈ P.U := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun P : Patch π => (P.U : Set X)) (fun P => P.U.isOpen) (by
      intro x _
      obtain ⟨P, hP, -⟩ := exists_mem_patch_le π (U := ⊤) (x := x) trivial
      exact Set.mem_iUnion.mpr ⟨P, hP⟩)
  refine ⟨s.toList, fun x => ?_⟩
  obtain ⟨P, hm, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨P, Finset.mem_toList.mpr hm, hx⟩

variable {S : Type} [CommRing S] {ρ : Y ⟶ Sp S} {i : Y ⟶ X} {b : Sp S ⟶ Sp R}

lemma pullback_coord (pb : IsPullback i ρ π b) (y : Y.pt A) :
    (P.pullback pb).coord y = P.coord (i.pt y) :=
  congrArg List.ofFn (P.chart.pullback_ev pb y)

end Patch

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_External
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External codes: coverage and elementary algorithms

This includes the basic algorithms not requiring real decision. E.g.,
decoding a polynomial needs semiring operations on its coefficient type;
encoding doesn't (sparse representation).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Function

theorem surjective_decodeRat : Surjective decodeRat := fun q => ⟨_, decodeRat_encodeRat q⟩

/-! ## Multivariate polynomials -/

open MvPolynomial

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_PolynomialEncoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coverage and correctness of polynomial codes

Every number field admits a coded presentation using a primitive element.
For any such presentation, taking a root of the defining polynomial is
precisely choosing a structural map; the multivariate codes cover all
polynomials; and computing on codes agrees with the usual evaluation.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

variable {K F : Type} [Field K] [Field F]

namespace Coeff

open IntermediateField Polynomial

theorem exists_represents (K : Type) [Field K] [NumberField K] :
    ∃ α : K, ∃ q : Coeff, q.Represents α := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨q, hq⟩ := Coeff.val_surjective (minpoly ℚ α)
  exact ⟨α, q, hq, hα⟩

end Coeff

namespace Poly

open MvPolynomial

theorem eval_X (i : ℕ) (β : F) (xs : List F) :
    (X i).eval β xs = xs[i]?.getD 0 := by
  simp [X, Poly.eval, Coeff.eval]

theorem eval_offset (p : Poly) (β : F) (xs ys : List F) :
    (p.offset xs.length).eval β (xs ++ ys) = p.eval β ys := by
  simp [offset, Poly.eval, Function.comp_def, List.getElem?_append]

end Poly

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Poly_PrimitiveRecursion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Primitive recursive operations on polynomial codes

These are used to compile finite presentation data. In particular,
`offset` and `trunc` allow applying formulas that take blocks of arguments.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Poly

open Primrec

variable {F : Type} [Field F]

theorem eval_add (p q : Poly) (β : F) (xs : List F) :
    (p.add q).eval β xs = p.eval β xs + q.eval β xs := by
  simp [add, Poly.eval]

theorem eval_Xneg (i : ℕ) (β : F) (xs : List F) :
    (Xneg i).eval β xs = -(xs[i]?.getD 0) := by
  simp [Xneg, Poly.eval, Coeff.eval]

theorem eval_trunc (p : Poly) (β : F) (xs ys : List F) :
    (p.trunc xs.length).eval β (xs ++ ys) = p.eval β xs := by
  unfold trunc
  induction p with
  | nil => simp [eval_nil]
  | cons z p ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split
    · rename_i h
      rw [eval_cons, eval_cons, ih]
      congr 3
      refine List.map_congr_left fun i hi => ?_
      rw [List.getElem?_append_left (h i hi)]
    · rename_i h
      push Not at h
      obtain ⟨i, hi, hle⟩ := h
      have hp : 0 ∈ z.1.map (fun j => xs[j]?.getD 0) :=
        List.mem_map.mpr ⟨i, hi, by simp [List.getElem?_eq_none hle]⟩
      rw [eval_cons, ih, List.prod_eq_zero hp, mul_zero, zero_add]

end OAI.NumberTheory.EffectiveVojta.Poly
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Recipe_Composition
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Primitive recursive operations on coordinate recipes

`graph` constructs a recipe from graph equations. Local laws can be
expressed by polynomials and inequations using `literal` and `fraction`.
`union` combines alternatives. `comp n s r` applies `r` then `s`,
and `inv n m r` reverses the relation. When reversing a local law, add
patch equations if the law does not check the source coordinates.
-/

open Primrec

namespace OAI.NumberTheory.EffectiveVojta.Recipe

variable {F : Type} [Field F] {β : F} {xs ys zs : List F} {n m : ℕ}

private theorem eval_block (hx : xs.length = n) (hy : ys.length = m) :
    (block n m).map (Poly.eval · β (xs ++ (ys ++ zs))) = ys := by
  subst n m
  apply List.ext_getElem (by simp [block])
  intro i _ hi
  simp [block, Poly.eval_X, List.getElem?_append, hi]

theorem mem_eval_union {l : List Recipe} :
    ys ∈ (union l).eval β xs ↔ ∃ r ∈ l, ys ∈ r.eval β xs := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨r, hr, hc⟩ := List.mem_flatten.mp hc
    exact ⟨r, hr, c, hc, h⟩
  · rintro ⟨r, hr, c, hc, h⟩
    exact ⟨c, List.mem_flatten.mpr ⟨r, hr, hc⟩, h⟩

theorem mem_eval_graph (h : xs.length = n) {E : List Poly} :
    ys ∈ (graph n m E).eval β xs ↔
      ys.length = m ∧ ∀ p ∈ E, p.eval β (xs ++ ys) = 0 := by
  have H {ws : List F} (hw : ws.length = m) :
      (block n m).map (Poly.eval · β (xs ++ ws)) = ws := by
    simpa using eval_block (β := β) (zs := []) h hw
  simp only [Recipe.eval, graph, Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left,
    Clause.eval]
  constructor
  · rintro ⟨ws, hw, he, _, hys⟩
    rw [hys, H hw]
    exact ⟨hw, he⟩
  · rintro ⟨hy, he⟩
    exact ⟨ys, hy, he, by simp, (H hy).symm⟩

/-! Compiling clauses using blocks.

A body is a clause with no auxiliaries. We operate on it by applying it
to a prefix or suffix of the variables (`first` and `last`), and by wiring
outputs to variables (`wire`). -/

namespace Body

private theorem mem_clause {b : Body} :
    ys ∈ Clause.eval (m, b) β xs ↔ ∃ ws : List F, ws.length = m ∧ b.Emits β (xs ++ ws) ys :=
  Iff.rfl

private theorem Emits.length {b : Body} (h : b.Emits β xs ys) : ys.length = b.arity := by
  rw [h.2.2, List.length_map, arity]

private theorem emits_first {b : Body} (h : xs.length = n) :
    (first n b).Emits β (xs ++ ys) zs ↔ b.Emits β xs zs := by
  subst n
  simp [Emits, first, Function.comp_def, Poly.eval_trunc]

private theorem emits_last {b : Body} (h : xs.length = n) :
    (last n b).Emits β (xs ++ ys) zs ↔ b.Emits β ys zs := by
  subst n
  simp [Emits, last, Function.comp_def, Poly.eval_offset]

private theorem wires_eq {l : List Poly} (hx : xs.length = n) (hy : ys.length = l.length) :
    (∀ p ∈ wires n l, p.eval β (xs ++ (ys ++ zs)) = 0) ↔
      ys = l.map (Poly.eval · β (xs ++ (ys ++ zs))) := by
  subst n
  simp only [wires, List.forall_mem_map, List.mem_range,
    Poly.eval_add, Poly.eval_Xneg, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro h
    apply List.ext_getElem (by simpa using hy)
    intro i hi _
    have hi' : i < l.length := hy ▸ hi
    simpa [hi, hi', List.getElem?_append] using (h i hi').symm
  · intro h i hi'
    have hi : i < ys.length := hy ▸ hi'
    have e := congrArg (fun l : List F => l[i]?.getD 0) h
    simpa [hi, hi', List.getElem?_append] using e.symm

private theorem emits_wire {a b : Body} {ws : List F} (hx : xs.length = n)
    (hy : ys.length = a.arity) :
    (wire n a b).Emits β (xs ++ (ys ++ zs)) ws ↔
      a.Emits β (xs ++ (ys ++ zs)) ys ∧ b.Emits β (xs ++ (ys ++ zs)) ws := by
  simp only [wire, Emits, List.mem_append, or_imp, forall_and, wires_eq hx hy]
  tauto

end Body

omit [Field F] in
private theorem splitLen {P : List F → Prop} :
    (∃ ws : List F, ws.length = n + m ∧ P ws) ↔
      ∃ xs : List F, xs.length = n ∧ ∃ ys : List F, ys.length = m ∧ P (xs ++ ys) := by
  constructor
  · rintro ⟨ws, hw, h⟩
    exact ⟨ws.take n, by simp [hw], ws.drop n, by simp [hw], by simpa⟩
  · rintro ⟨xs, rfl, ys, rfl, h⟩
    exact ⟨xs ++ ys, List.length_append, h⟩

open Body

-- Avoid expanding the Primcodable encoding in unification
attribute [local irreducible] Primrec

private theorem mem_eval_compC (hx : xs.length = n) {c d : Clause} :
    zs ∈ (compC n c d).eval β xs ↔ ∃ ys ∈ d.eval β xs, zs ∈ c.eval β ys := by
  rcases c with ⟨i, a⟩
  rcases d with ⟨j, b⟩
  have H {vs ys ws : List F} (hv : vs.length = j) (hy : ys.length = arity b) :
      (wire (n+j) (first (n+j) b) (last (n+j) a)).Emits β (xs ++ (vs ++ (ys ++ ws))) zs ↔
        Emits b β (xs ++ vs) ys ∧ Emits a β (ys ++ ws) zs := by
    have h : (xs ++ vs).length = n+j := by simp [hx, hv]
    rw [← List.append_assoc xs vs, emits_wire h _, emits_first h, emits_last h]
    simp [hy, arity, first]
  simp only [compC, mem_clause, splitLen]
  constructor
  · rintro ⟨vs, hv, ys, hy, ws, hw, h⟩
    obtain ⟨hb, ha⟩ := (H hv hy).mp h
    exact ⟨ys, ⟨vs, hv, hb⟩, ws, hw, ha⟩
  · rintro ⟨ys, ⟨vs, hv, hb⟩, ws, hw, ha⟩
    exact ⟨vs, hv, ys, hb.length, ws, hw, (H hv hb.length).mpr ⟨hb, ha⟩⟩

theorem mem_eval_comp (hx : xs.length = n) {s r : Recipe} :
    zs ∈ (comp n s r).eval β xs ↔ ∃ ys ∈ r.eval β xs, zs ∈ s.eval β ys := by
  simp only [comp, Recipe.eval, Set.mem_ofPred_eq, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, d, hd, rfl⟩, h⟩
    obtain ⟨ys, hr, hs⟩ := (mem_eval_compC hx).mp h
    exact ⟨ys, ⟨d, hd, hr⟩, c, hc, hs⟩
  · rintro ⟨ys, ⟨d, hd, hr⟩, c, hc, hs⟩
    exact ⟨_, ⟨c, hc, d, hd, rfl⟩, (mem_eval_compC hx).mpr ⟨ys, hr, hs⟩⟩

end OAI.NumberTheory.EffectiveVojta.Recipe
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_IntermediatePatches
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinate recipes through intermediate patches

Primitive recursive composition combines local lift data on a source
patch with recipes on the target patches. It applies to height data on
a projective modification and to changes of patch on the same scheme.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

namespace Routes

-- Avoid expensive unification; Primcodable on large products
attribute [local irreducible] Primrec

variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}

variable {f : Y ⟶ X} {a : Patch π} {α : K} {L : Patch ρ → Recipe → Prop} {R : Routes}
variable {F : Type} [Field F]

private theorem eval (h : Valid f a α L R) (y : Y.pt F) (hy : (f.pt y).support ∈ a.U) :
    let β := (π.pt (f.pt y)).toRingHom α
    let result := (compile a.n R).eval β (a.coord (f.pt y))
    (∃ b s, L b s ∧ y.support ∈ b.U ∧ s.eval β (b.coord y) ⊆ result) ∧
    (∀ vs ∈ result, ∃ b s, L b s ∧ y.support ∈ b.U ∧ vs ∈ s.eval β (b.coord y)) := by
  intro β
  constructor
  · obtain ⟨p, hp, ys, hr⟩ := h.cover y hy
    obtain ⟨b, hl, hs⟩ := h.row p hp
    obtain ⟨hb, rfl⟩ := hl y hy ys hr
    exact ⟨b, p.2, hs, hb, fun _ hv => Recipe.mem_eval_union.mpr
      ⟨_, List.mem_map_of_mem hp, (Recipe.mem_eval_comp (a.length_coord _)).mpr ⟨_, hr, hv⟩⟩⟩
  · intro vs hv
    obtain ⟨r, hr, hv⟩ := Recipe.mem_eval_union.mp hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ys, hr, hv⟩ := (Recipe.mem_eval_comp (a.length_coord _)).mp hv
    obtain ⟨b, hl, hs⟩ := h.row p hp
    obtain ⟨hb, rfl⟩ := hl y hy ys hr
    exact ⟨_, _, hs, hb, hv⟩

theorem Valid.eval_subset (h : Valid f a α L R) (y : Y.pt F) (hy : (f.pt y).support ∈ a.U)
    {Z : Set (List F)}
    (hz : ∀ b s, L b s → y.support ∈ b.U →
      let T := s.eval ((π.pt (f.pt y)).toRingHom α) (b.coord y)
      T.Nonempty ∧ T ⊆ Z) :
    let T := (compile a.n R).eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y))
    T.Nonempty ∧ T ⊆ Z := by
  obtain ⟨⟨_, _, hs, hb, sub⟩, out⟩ := eval h y hy
  refine ⟨(hz _ _ hs hb).1.mono sub, fun vs hv => ?_⟩
  obtain ⟨_, _, hs, hb, hv⟩ := out vs hv
  exact (hz _ _ hs hb).2 hv

end Routes

/-- Graph equations give literal transition recipes. -/
theorem GraphEqs.eval
    {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}
    {a : Patch π} {b : Patch ρ} {f : Y ⟶ X} {α : K} {E}
    (h : GraphEqs a b f α E)
    (inj : ∀ {F : Type} [Field F] (y y' : Y.pt F),
      (f.pt y).support ∈ a.U → f.pt y = f.pt y' → y = y')
    {F : Type} [Field F] (y : Y.pt F) (hy : (f.pt y).support ∈ a.U)
    (ys : List F) :
    ys ∈ (Recipe.graph a.n b.n E).eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y))
      ↔ y.support ∈ b.U ∧ ys = b.coord y := by
  let := (π.pt (f.pt y)).toRingHom.toAlgebra
  have h := h (f.pt y) (Sp.pt_toRingHom _).symm hy
  rw [Recipe.mem_eval_graph (a.length_coord _)]
  constructor
  · rintro ⟨hl, hg⟩
    obtain ⟨y', hy', he, rfl⟩ := (h _ hl).mp hg
    obtain rfl := inj y y' hy he.symm
    exact ⟨hy', rfl⟩
  · rintro ⟨hb, rfl⟩
    exact ⟨b.length_coord y, (h _ (b.length_coord y)).mpr ⟨y, hb, rfl, rfl⟩⟩

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_SectionCoordinates
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial coordinates for the ring of sections on an affine chart -/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
universe u v
variable {X : Scheme.{u}} {U : X.Opens} {s : X.Raw}

lemma of_section (t : Γ(X, U)) : Corr (X.rawOf U t) t :=
  fun _ hx => (X.rawOf_apply _ hx).symm

lemma Corr.reg {t : Γ(X, U)} (h : Corr s t) : X.RegOn U s :=
  fun _ hx => ⟨U, hx, t, fun _ hy => (h _ hy).symm⟩

lemma Corr.map {t : Γ(X, U)} (h : Corr s t)
    {Y : Scheme.{u}} (f : Y ⟶ X) (V : Y.Opens) (e : V ≤ f ⁻¹ᵁ U) :
    Corr (f.rawMap s) (f.appLE U V e t) := by
  intro x hx
  erw [Scheme.Hom.rawMap_apply, ← h (f x) (e hx), Scheme.Hom.mapOs_germOs]
  exact Y.germOs_res (homOfLE e) x hx _

variable {R : Type u} [CommRing R]

lemma corr_arithmetic (r : R) : Corr (Sp.raw r) (Sp.global r) :=
  fun _ _ => (Sp.raw_eq_germ _ _).symm

open MvPolynomial

lemma corr_scalar (f : X ⟶ Sp R) (U : X.Opens) (r : R) :
    Corr (f.spCoord r) (scalar f U r) :=
  (corr_arithmetic r).map f U (fun _ _ => trivial)

lemma corr_poly {ι : Type*} {z : ι → X.Raw} {a : ι → Γ(X, U)}
    (f : X ⟶ Sp R) (h : ∀ i, Corr (z i) (a i)) (p : MvPolynomial ι R) :
    Corr (eval₂ f.spCoord z p) (eval₂ (scalar f U) a p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [eval₂_C, eval₂_C]; exact corr_scalar f U r
  | add p q ih ih' =>
    intro x hx
    rw [eval₂_add, eval₂_add, map_add, ih x hx, ih' x hx]
    rfl
  | mul_X p i ih =>
    intro x hx
    rw [eval₂_mul, eval₂_X, eval₂_mul, eval₂_X, map_mul, ih x hx, h i x hx]
    rfl

lemma corr_gen {ι : Type*} {z : ι → X.Raw} {a : ι → Γ(X, U)}
    (f : X ⟶ Sp R) (h : ∀ i, Corr (z i) (a i)) :
    AChart.Gen f z U ↔ Function.Surjective (eval₂ (scalar f U) a) := by
  constructor
  · intro gen t
    obtain ⟨p, hp⟩ := gen _ (of_section t).reg
    exact ⟨p, X.germOs_ext fun x hx =>
      (corr_poly f h p x hx).trans ((hp x hx).trans (X.rawOf_apply _ hx))⟩
  · intro gen s hs
    obtain ⟨t, ht⟩ := hs.exists_section
    obtain ⟨p, rfl⟩ := gen t
    exact ⟨p, fun x hx => (corr_poly f h p x hx).symm.trans (ht x hx)⟩

end OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Patch_CoordinateRing
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.affineMap_hom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinate ring of an affine patch

Section pullback gives the scalar map on the coordinate ring. Substitution of the
coordinate sections identifies the relation ideal and expresses the complement
of the exceptional set as the basic open of the returned polynomial.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates

namespace OAI.NumberTheory.EffectiveVojta.Patch

variable {X : Scheme.{0}} {R : Type} [CommRing R] {π : X ⟶ Sp R} (P : Patch π)

lemma corr_sections (i : Fin P.n) : Corr (P.z i) (P.sections i) :=
  (P.reg i).germOs_sectionOf

section
variable {U : X.Opens} (h : IsAffineOpen U) {n : ℕ} (a : Fin n → Γ(X, U))
  (ha : Function.Surjective (eval₂ (scalar π U) a))

/-- Start with ordinary sections instead. -/
@[expose] def ofSections : Patch π where
  U := U
  aff := h
  n := n
  z i := X.rawOf U (a i)
  reg i := (of_section (a i)).reg
  gen := (corr_gen π (fun i => of_section (a i))).mpr ha

end

lemma substitution_surjective : Function.Surjective P.substitution :=
  (corr_gen π P.corr_sections).mp P.gen

lemma corr_substitution (p : MvPolynomial (Fin P.n) R) :
    Corr (P.eval p) (P.substitution p) :=
  corr_poly π P.corr_sections p

variable {F : Type} [CommRing F] [IsLocalRing F] [Algebra R F]

/-- Solutions of the relation ideal are exactly coordinates of points.

The generic-point argument adapts the proof of `solution_iff` from the
exponential periods formalization to the ordinary kernel and a local test ring.
-/
lemma ideal_le_ker_iff (v : Fin P.n → F) :
    P.ideal ≤ RingHom.ker (aeval v) ↔
    ∃ x : X.pt F, π.pt x = Sp.pt (algebraMap R F) ∧ x.support ∈ P.U ∧ P.ev x = v := by
  constructor
  · intro h
    let g := P.substitution.liftOfSurjective P.substitution_surjective
      ⟨(aeval v).toRingHom, h⟩
    let x := P.aff.genericPt.map g
    have e p : eval₂ (π.pt x).toRingHom (P.ev x) p = aeval v p := by
      have reads : P.aff.genericPt.Reads (P.eval p) (P.substitution p) := by
        refine (P.aff.generic_reads _).congr fun y => ?_
        rw [X.rawOf_apply _ (P.aff.generic_mem y), P.corr_substitution]
      exact (P.chart.eval_ev x p).symm.trans <|
        (reads.map g).eval.trans (RingHom.liftOfSurjective_comp_apply ..)
    have base : (π.pt x).toRingHom = algebraMap R F :=
      RingHom.ext fun a => by simpa using e (C a)
    refine ⟨x, ?_, P.aff.generic_mem _, funext fun i => ?_⟩
    · rw [← base, Sp.pt_toRingHom]
    · simpa using e (MvPolynomial.X i)
  · rintro ⟨x, h, hx, rfl⟩ p hp
    have ker : P.substitution p = 0 := hp
    rw [RingHom.mem_ker, ← P.eval_ev h p, Scheme.pt.eval_def,
      ← P.corr_substitution p _ hx, ker, map_zero, map_zero]

end OAI.NumberTheory.EffectiveVojta.Patch
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Patch_Overlap
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pairs of patches

Given a morphism over the base and a point lying in the
source patch and mapping into the target patch, we have coordinates obtained
by concatenation (target first). The overlap where this takes place is
itself affine and these concatenated coordinates present it as a patch, as
long as the target scheme is separated over the base.

One way to see generation here: `AChart.gen_of_descends` reduces it to
descending through injective ring maps when the coordinates descend. Do
this twice, individually into each patch; separatedness ensures the two
descents agree on the target. (Equivalently use that a fibre product of
affines over a separated scheme is closed in the ambient product.)
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Patch

variable {X Y : Scheme.{0}} {R : Type} [CommRing R] {π : X ⟶ Sp R} {ρ : Y ⟶ Sp R}
  (P : Patch π) (Q : Patch ρ) (f : Y ⟶ X)

local notation "zz" => Fin.append (fun j => f.rawMap (P.z j)) Q.z

variable [IsSeparated π] (hf : f ≫ π = ρ)

lemma overlap_coord {F : Type} [CommRing F] [IsLocalRing F] (y : Y.pt F) :
    (P.overlap Q f hf).coord y = P.coord (f.pt y) ++ Q.coord y := by
  have e : (fun j => y.eval (zz j)) = Fin.append (P.ev (f.pt y)) (Q.ev y) := by
    funext j
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left]
      exact (y.eval_pt ..).symm
    | right j =>
      rw [Fin.append_right, Fin.append_right]
      rfl
  exact (congrArg List.ofFn e).trans (List.ofFn_fin_append _ _)

end OAI.NumberTheory.EffectiveVojta.Patch
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_PatchGraphEquations
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Affine and graph equation coverage

* `Patch.encodes_of_span`: any defining equations for a patch (relation
  ideal generators in the ordinary sense) can be used directly (any polynomial codes).
* `Patch.exists_encodes`: existence.
* `graphEqs_of_encodes`: likewise for graph equations, using the relation
  ideal on the overlap where the two coordinate systems are concatenated.
  Thus any ordinary defining equations of the graph in those coordinates
  work, by `encodes_of_span`. Only the point-set interpretation of these
  equations is required by `EqPatch.Encodes` and `GraphEqs`.
* `exists_graphEqs`: existence.

Compare the graph/presentation work with a different coding in
`OAI.NumberTheory.Transcendence.MumfordTate.EffAG`.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {X : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}

namespace Patch

variable (P : Patch π)

/-- Any defining equations (in any polynomial coding) work. -/
lemma encodes_of_span (α : K) (ps : List Poly)
    (h : Ideal.span {f | f ∈ ps.map (Poly.val · α P.n)} = P.ideal) :
    EqPatch.Encodes (P.n, ps) α P := by
  refine ⟨rfl, fun {F} _ _ xs => ?_⟩
  by_cases hl : xs.length = P.n
  swap
  · refine iff_of_false (fun h => hl h.1) ?_
    rintro ⟨x, -, -, rfl⟩
    exact hl (P.length_coord x)
  obtain ⟨v, rfl⟩ : ∃ v : Fin P.n → F, List.ofFn v = xs := by
    rw [← hl]
    exact ⟨_, List.ofFn_get xs⟩
  simp only [coord, List.ofFn_inj, ← ideal_le_ker_iff]
  rw [← h, Ideal.span_le]
  constructor
  · intro hv f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    exact RingHom.mem_ker.mpr <| (p.eval_ofFn α v).symm.trans (hv.2 _ hp)
  · intro hs
    refine ⟨hl, fun p hp => (p.eval_ofFn α v).trans (RingHom.mem_ker.mp ?_)⟩
    exact hs (List.mem_map_of_mem hp)

/-- We can always present a patch. -/
lemma exists_encodes [NumberField K] {k : Coeff} {α : K} (hα : k.Represents α) :
    ∃ q : EqPatch, q.Encodes α P := by
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance P.ideal
  obtain ⟨ps, hps⟩ := (Poly.val_surjective hα P.n).list_map s.toList
  refine ⟨_, encodes_of_span P α ps ?_⟩
  rw [hps, show {f | f ∈ s.toList} = ↑s by ext; simp]
  exact hs

end Patch

variable {Y : Scheme.{0}} {ρ : Y ⟶ Sp K} [IsSeparated π]
  (P : Patch π) (Q : Patch ρ) (f : Y ⟶ X) (hf : f ≫ π = ρ) {α : K}

/-- Equations for the overlap (e.g., relation ideal generators) work. -/
lemma graphEqs_of_encodes {e : EqPatch} (he : e.Encodes α (P.overlap Q f hf)) :
    GraphEqs P Q f α e.2 := by
  intro F _ _ x hπ hx ys hl
  have hlen : (P.coord x ++ ys).length = e.1 := by
    rw [List.length_append, P.length_coord, hl, he.1]
    rfl
  refine (and_iff_right hlen).symm.trans <| (he.2 _).trans ?_
  constructor
  · rintro ⟨y, hρ, hy, hcoord⟩
    rw [P.overlap_coord] at hcoord
    obtain ⟨hp, hq⟩ := List.append_inj hcoord (by rw [P.length_coord, P.length_coord])
    refine ⟨y, hy.1, P.pt_ext ?_ hx ?_ hp, hq⟩
    · rw [Scheme.pt.support_pt]
      exact hy.2
    · rw [← Scheme.pt.pt_comp, hf, hρ, hπ]
  · rintro ⟨y, hy, rfl, rfl⟩
    rw [Scheme.pt.support_pt] at hx
    exact ⟨y, by rwa [← hf, Scheme.pt.pt_comp], ⟨hy, hx⟩, P.overlap_coord Q f hf y⟩

include hf in
/-- Graph equations always exist. -/
lemma exists_graphEqs [NumberField K] {k : Coeff} (hα : k.Represents α) :
    ∃ E, GraphEqs P Q f α E := by
  obtain ⟨_, he⟩ := (P.overlap Q f hf).exists_encodes hα
  exact ⟨_, graphEqs_of_encodes P Q f hf he⟩

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Patch_SimultaneousFractions
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simultaneous fractions

For local presentations. Near a point of an affine patch, finitely many
regular functions are represented with a common denominator, a polynomial
defining an arbitrarily small basic open.
-/

section

open AlgebraicGeometry CategoryTheory Filter Topology

namespace OAI.NumberTheory.EffectiveVojta.Patch

variable {R : Type} [CommRing R] {X : Scheme.{0}} {π : X ⟶ Sp R}
variable {ι : Type*} [Finite ι]

theorem exists_fraction_eventually (c : Patch π) {x : X} (hx : x ∈ c.U)
    (s : ι → X.Raw) (hs : ∀ i, X.RegAt x (s i)) :
    ∃ (p : ι → MvPolynomial (Fin c.n) R) (q : MvPolynomial (Fin c.n) R), ∀ᶠ y in 𝓝 x,
      IsUnit (c.eval q y) ∧ ∀ i, c.eval q y * s i y = c.eval (p i) y := by
  classical
  let := Fintype.ofFinite ι
  choose p q h using fun i =>
    c.chart.exists_eval_fraction_eventually hx (s i) (hs i)
  refine ⟨fun i => (∏ j ∈ Finset.univ.erase i, q j) * p i, ∏ i, q i, ?_⟩
  filter_upwards [eventually_all.mpr h] with y hy
  constructor
  · rw [map_prod, Finset.prod_apply, IsUnit.prod_univ_iff]
    exact fun i => (hy i).1
  · intro i
    rw [← Finset.prod_erase_mul _ q (Finset.mem_univ i), map_mul, map_mul,
      Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_comm _ (s i y), (hy i).2]

theorem exists_fraction (c : Patch π) {x : X} (hx : x ∈ c.U)
    (s : ι → X.Raw) (hs : ∀ i, X.RegAt x (s i))
    (P : X → Prop) (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ (q : MvPolynomial (Fin c.n) R) (p : ι → MvPolynomial (Fin c.n) R),
      IsUnit (c.eval q x) ∧
      ∀ y ∈ c.U, IsUnit (c.eval q y) →
        P y ∧ ∀ i, c.eval q y * s i y = c.eval (p i) y := by
  obtain ⟨p, q, h⟩ := c.exists_fraction_eventually hx s hs
  obtain ⟨V, hV, hopen, hxV⟩ := mem_nhds_iff.mp (hP.and h)
  obtain ⟨r, hr, hrV⟩ := c.chart.exists_eval_unitOpen hx ⟨V, hopen⟩ hxV
  refine ⟨r * q, fun i => r * p i, ?_, ?_⟩
  · rw [map_mul, Pi.mul_apply]
    exact (Scheme.isUnit_of_mem_unitOpen hr).mul h.self_of_nhds.1
  · intro y hy hu
    rw [map_mul, Pi.mul_apply] at hu
    have hyr := (c.chart.reg_eval r y hy).mem_unitOpen.mpr
      (isUnit_of_mul_isUnit_left hu)
    obtain ⟨hyP, -, eq⟩ := hV (hrV ⟨hy, hyr⟩)
    refine ⟨hyP, fun i => ?_⟩
    rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, mul_assoc, eq]

end OAI.NumberTheory.EffectiveVojta.Patch
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Vector
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Points of projective space and homogeneous coordinates

For every ring:

* `InChart x i`, with the vector of affine coordinates `normVec i x`
  (totalized zero outside), and `ofChart` to go back
* `Rep x v` (vector represents point), `Unimod v` (unimodular), `ofVec`

Vectors represent points modulo units. Of course this only reaches points
with trivial `O(1)`, but that includes all points over local rings
(`exists_rep`). We allow infinitely many coordinates.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.PSpace

variable {ι : Type} {R S : Type} [CommRing R] [CommRing S]


variable {x y : (PSpace ι).pt R} {i j : ι}

/-! ## Local tests and transitions -/

/-! ## Unimodular vectors and representation -/

variable {v w : ι → R}

lemma Unimod.exists_isUnit [IsLocalRing R] (h : Unimod v) : ∃ i, IsUnit (v i) := by
  by_contra! hh
  have e : Ideal.span (Set.range v) ≤ IsLocalRing.maximalIdeal R :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hh i)
  rw [h] at e
  exact Ideal.IsPrime.ne_top inferInstance (top_unique e)

/-! ## Existence -/

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_VectorLine
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Points of projective space via line bundles

* `HasCoords` iff the sections evaluate to representative vectors at all local points
* An arbitrary ring point has a representative vector iff O(1) pulls back to a trivial line
* `Rep` corresponds exactly to `HasCoords` for the morphism from Spec
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.PSpace

variable {ι : Type} {T : Scheme.{0}} {f : T ⟶ PSpace ι} {s : ι → T.Raw}

theorem HasCoords.rep_ptOs (h : HasCoords f s) (x : T) :
    Rep (f.pt (T.ptOs x)) (fun i => s i x) := by
  simpa only [Scheme.pt.eval_ptOs] using h.rep (T.ptOs x)

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_PresentingProjectiveMaps
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.segre_preimage_chart _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Presenting maps to projective space

On an affine patch, every morphism to projective space can be presented
by local polynomial tuples on principal opens. Correctness of the
coordinates on every stalk determines the morphism on such an open.
For validity of the resulting recipe it suffices to check field points.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
open PSpace (Rep)

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {ι : Type} {n : ℕ}

theorem LocalLaw.Good.eval {a : Patch π} {α : K} {j : X ⟶ PSpace ι}
    {e : Fin n ≃ ι} {l : LocalLaw n} (hl : l.Good a α j e)
    {F : Type} [Field F] (x : X.pt F) (hx : x.support ∈ a.U) :
    let vs := l.clause.eval ((π.pt x).toRingHom α) (a.coord x)
    (x.support ∈ l.domain a α → vs.Nonempty) ∧ vs ⊆
      {v | ∃ u : Fin n → F, Rep (j.pt x) (u ∘ e.symm) ∧ List.ofFn u = v} := by
  let read (p : Poly) := x.eval (a.eval (p.val α a.n))
  have eval (p : Poly) :
      p.eval ((π.pt x).toRingHom α) (a.coord x) = read p :=
    (Poly.eval_ofFn' ..).trans (a.chart.eval_ev ..).symm
  have emits (v : List F) :
      v ∈ l.clause.eval ((π.pt x).toRingHom α) (a.coord x) ↔
      x.support ∈ l.domain a α ∧ List.ofFn (read ∘ l.ps) = v := by
    have hd : x.support ∈ l.domain a α ↔ read l.q ≠ 0 :=
      (and_iff_right hx).trans
        (((a.chart.reg_eval _ _ hx).mem_unitOpen.trans
          (isUnit_map_iff x.evalOs _).symm).trans isUnit_iff_ne_zero)
    simp [LocalLaw.clause, Clause.eval, eval, hd, List.map_ofFn, Function.comp_def, eq_comm]

  constructor
  · exact fun hd => ⟨_, (emits _).mpr ⟨hd, rfl⟩⟩
  · intro v hv
    obtain ⟨hd, he⟩ := (emits _).mp hv
    have h := (hl _ hd).map x.evalOs
    rw [← Scheme.pt.pt_map, x.ptOs_map_evalOs] at h
    exact ⟨read ∘ l.ps, h, he⟩

theorem LocalLaws.eval {a : Patch π} {α : K} {j : X ⟶ PSpace ι}
    {e : Fin n ≃ ι} {r : Recipe} (h : LocalLaws a α j e r)
    {F : Type} [Field F] (x : X.pt F) (hx : x.support ∈ a.U) :
    let vs := r.eval ((π.pt x).toRingHom α) (a.coord x)
    vs.Nonempty ∧ vs ⊆
      {v | ∃ u : Fin n → F, Rep (j.pt x) (u ∘ e.symm) ∧ List.ofFn u = v} := by
  rcases h with ⟨L, hL, hcov, rfl⟩
  constructor
  · obtain ⟨l, hl, hd⟩ := hcov _ hx
    obtain ⟨v, hv⟩ := ((hL l hl).eval x hx).1 hd
    exact ⟨v, _, List.mem_map.mpr ⟨_, hl, rfl⟩, hv⟩
  · rintro v ⟨c, hc, hv⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    exact ((hL l hl).eval x hx).2 hv

variable [NumberField K] (a : Patch π) {α : K} {c : Coeff}

private theorem through
    (hα : c.Represents α) (j : X ⟶ PSpace ι) (e : Fin n ≃ ι)
    {x : X} (hx : x ∈ a.U) :
    ∃ l : LocalLaw n, l.Good a α j e ∧ x ∈ l.domain a α := by
  -- A tuple of homogeneous coordinates regular near x.
  obtain ⟨u, hu⟩ := (j.lineMap (PSpace.O1 ι)).exists_frame' x
  let v i := j.rawMap (PSpace.X i)
  let s i := (u⁻¹).val * v (e i)
  have hs i : X.RegAt x (s i) :=
    hu.frame_iff'.mp ((PSpace.generates_pull_X j).reg _ x)
  -- Clear denominators.
  obtain ⟨q, p, hq, eq⟩ := a.exists_fraction hx s hs (fun _ => True) (by simp)
  obtain ⟨q', rfl⟩ := Poly.val_surjective hα _ q
  choose ps hp using fun i => Poly.val_surjective hα _ (p i)

  refine ⟨⟨q', ps⟩, ?_, hx, (a.chart.reg_eval _ _ hx).mem_unitOpen.mpr hq⟩
  intro y hy
  have hq' := Scheme.isUnit_of_mem_unitOpen hy.2
  have hu' := Pi.isUnit_iff.mp (u⁻¹).isUnit y
  have h : Rep (j.pt (X.ptOs y)) (fun i => v i y) :=
    (PSpace.hasCoords_pull_X j).rep_ptOs y
  convert h.unit_smul (hq'.mul hu').unit using 1
  all_goals try with_reducible_and_instances rfl
  symm
  funext i
  change (_ * _ * _ = a.eval ((ps (e.symm i)).val _ _) y)
  dsimp only at hp
  rw [mul_assoc, hp, ← (eq _ hy.1 hq').2]
  dsimp only [s]
  rw [Pi.mul_apply, e.apply_symm_apply]

theorem exists_localLaws
    (hα : c.Represents α) (j : X ⟶ PSpace ι) (e : Fin n ≃ ι) :
    ∃ r : Recipe, LocalLaws a α j e r := by
  let S := {l : LocalLaw n // l.Good a α j e}
  obtain ⟨s, hs⟩ := a.aff.isCompact.elim_finite_subcover
    (fun l : S => (l.val.domain a α : Set X))
    (fun _ => (LocalLaw.domain ..).isOpen) (by
      intro x hx
      obtain ⟨l, hl, hd⟩ := through a hα j e hx
      exact Set.mem_iUnion.mpr ⟨⟨l, hl⟩, hd⟩)
  refine ⟨_, s.toList.map Subtype.val, ?_, ?_, rfl⟩
  · intro l hl
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl
    exact l.property
  · intro x hx
    obtain ⟨l, hl, hx⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact ⟨_, List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hl, rfl⟩, hx⟩

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HeightGraphEquations
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.segre_preimage_chart _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding a projective map using graph equations

Graph equations relate a source patch to patches on a modification.
On those patches, local polynomial tuples on principal opens give the
map. The transition can also be specified by local recipes.
-/

section

open AlgebraicGeometry CategoryTheory
open PSpace (Rep)

namespace OAI.NumberTheory.EffectiveVojta

variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}
variable {ι : Type} {n : ℕ}

theorem Routes.Valid.rep
    {ρ : Y ⟶ Sp K} {f : Y ⟶ X} {a : Patch π} {α : K}
    {j : Y ⟶ PSpace ι} {e : Fin n ≃ ι} {R}
    (h : Routes.Valid f a α (fun b : Patch ρ => LocalLaws b α j e) R)
    (hf : f ≫ π = ρ)
    {F : Type} [Field F] (y : Y.pt F) (hy : (f.pt y).support ∈ a.U) :
    let vs := (Routes.compile a.n R).eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y))
    vs.Nonempty ∧ vs ⊆
      {v | ∃ u : Fin n → F, Rep (j.pt y) (u ∘ e.symm) ∧ List.ofFn u = v} := by
  refine h.eval_subset y hy fun b s hs hb => ?_
  rw [← Scheme.pt.pt_comp, hf]
  exact hs.eval y hb

namespace Via

-- Avoid expensive unification; Primcodable on large products
attribute [local irreducible] Primrec
set_option synthInstance.maxSize 512

variable {a : Patch π} {α : K} {e : Fin n ≃ ι} {v : Via}

theorem Valid.routes
    {ρ : Y ⟶ Sp K} {f : Y ⟶ X} {j : Y ⟶ PSpace ι}
    (h : Valid ρ f a α j e v)
    (inj : ∀ {F : Type} [Field F] (y y' : Y.pt F),
      (f.pt y).support ∈ a.U → f.pt y = f.pt y' → y = y') :
    Routes.Valid f a α (fun b : Patch ρ => LocalLaws b α j e) (Via.routes a.n v) := by
  obtain ⟨L, rfl, hL, cov⟩ := h
  rw [Via.routes, List.map_map]
  constructor
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨p.1, fun y hy ys => (GraphEqs.eval (hL p hp).1 inj y hy ys).mp, (hL p hp).2⟩
  · intro F _ y hy
    obtain ⟨p, hp, hb⟩ := cov y.support (show f y.support ∈ a.U from
      Scheme.pt.support_pt f y ▸ hy)
    exact ⟨_, List.mem_map_of_mem hp, _, (GraphEqs.eval (hL p hp).1 inj y hy _).mpr ⟨hb, rfl⟩⟩

theorem Valid.eval_id {j : X ⟶ PSpace ι} (h : Valid π (𝟙 X) a α j e v)
    {F : Type} [Field F] (x : X.pt F) (hx : x.support ∈ a.U) :
    let vs := (compile a.n v).eval ((π.pt x).toRingHom α) (a.coord x)
    vs.Nonempty ∧ vs ⊆
      {w | ∃ u : Fin n → F, Rep (j.pt x) (u ∘ e.symm) ∧ List.ofFn u = w} := by
  have g := (h.routes (fun y y' _ h => by simpa using h)).rep (Category.id_comp π) x
  rw [Scheme.pt.pt_id] at g
  exact g hx

theorem exists_valid [NumberField K] (ρ : Y ⟶ Sp K) (f : Y ⟶ X) (a : Patch π)
    [IsSeparated π] [LocallyOfFiniteType ρ] [QuasiCompact ρ]
    (hf : f ≫ π = ρ) {q : Coeff} (hα : q.Represents α)
    (j : Y ⟶ PSpace ι) (e : Fin n ≃ ι) :
    ∃ v : Via, Valid ρ f a α j e v := by
  obtain ⟨L, cov⟩ := Patch.exists_cover ρ
  choose E he using fun b => exists_graphEqs a b f hf hα
  choose s hs using fun b : Patch ρ => exists_localLaws b hα j e
  refine ⟨_, L.map (fun b => (b, E b, s b)), rfl, ?_, ?_⟩
  · intro p hp
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨he b, hs b⟩
  · intro y _
    obtain ⟨_, hb, hy⟩ := cov y
    exact ⟨_, List.mem_map_of_mem hb, hy⟩

end Via

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_AlgHeight_Operations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of tuples: operations

Throughout, the ambient field here is an algebraic extension of ℚ; one can e.g.
apply these lemmas in a relative algebraic closure. Recall invariance under
embeddings (`affineHeight_map`, etc).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

section Scaling

variable {x : ι → K}

lemma projectiveHeight_mul_le (hx : (Set.range x).Finite) (a : K) :
    projectiveHeight (fun i ↦ a * x i) ≤ projectiveHeight x := by
  by_cases h : (fun i ↦ a * x i) = 0
  · rw [h, projectiveHeight_zero]
    exact projectiveHeight_nonneg x
  have hb := projectiveHeight_le (finiteRange_map hx (a * ·)) h
    ((light_log a).add (light_logs hx))
    (fun v i ↦ v.abv_mul_le (le_exp_log _) (v.abv_le_exp_logs hx i))
  rwa [mean_add, product_formula, zero_add, mean_logs hx] at hb

lemma projectiveHeight_mul (hx : (Set.range x).Finite) {a : K} (ha : a ≠ 0) :
    projectiveHeight (fun i ↦ a * x i) = projectiveHeight x := by
  refine le_antisymm (projectiveHeight_mul_le hx a) ?_
  simpa only [inv_mul_cancel_left₀ ha] using projectiveHeight_mul_le
    (finiteRange_map hx (a * ·)) a⁻¹

end Scaling

/-! ## Arithmetic -/

/-! ## Lower bounds -/

/-! ## Bounds via integrality -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_FixedRank_Fibre
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fibre bases that compute section values by evaluation -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules (pullback pullbackPushforwardAdjunction)
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.FixedRank

open Comparison
open Geometry (lineMeaning)
open Geometry.Bridge (sheaf)

variable {X Y : Scheme.{0}} {R : Type} [CommRing R]
variable {M N : X.Modules} {U : X.Opens}

variable {L : X.Line}

variable [IsLocalRing R]

open IsLocalRing

lemma has_basis (h : IsLine M) (x : X.pt R) : Nonempty (Fibre M x.hom ≃ₗ[R] R) := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
  exact ⟨(exists_basis e x).choose⟩

end OAI.NumberTheory.Vojta.FixedRank
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_InterpretingHeights
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of generating systems

`Generator.valueLists_eq` identifies the possible lists of values with
unit multiples of the evaluation tuple in line bundle coordinates.
Such lists always exist and give the same height. The height is invariant
under extension of algebraic fields.
-/

section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)

open scoped OAI.NumberTheory.Vojta.FixedRank

namespace OAI.NumberTheory.EffectiveVojta

variable {Y : Scheme.{0}} (G : Generator Y) {L : Y.Line}

section
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem Generator.nonempty_valueLists (y : Y.pt R) :
    (G.valueLists y).Nonempty :=
  ⟨_, (FixedRank.has_basis G.line y).some, rfl⟩

theorem Generator.exists_ne_zero_mem (y : Y.pt R) {vs} (h : vs ∈ G.valueLists y) :
    ∃ v ∈ vs, v ≠ 0 := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
  obtain ⟨i, hi⟩ := (G.generates e).exists_isUnit y.support
  rw [G.valueLists_eq e] at h
  obtain ⟨u, rfl⟩ := h
  exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, (u.isUnit.mul (hi.map y.evalOs)).ne_zero⟩

end

variable {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem coordHeight_ofFn {n : ℕ} (v : Fin n → F) :
    coordHeight (List.ofFn v) = projectiveHeight v :=
  projectiveHeight_congr
    (Set.ext fun _ => List.mem_iff_get.symm.trans List.mem_ofFn)

namespace Generator

private theorem coordHeight_raw (e : G.L ≅ sheaf L)
    (y : Y.pt F) {vs} (h : vs ∈ G.valueLists y) :
    coordHeight vs = projectiveHeight (fun i => y.eval (raw e (G.s i))) := by
  rw [G.valueLists_eq e] at h
  obtain ⟨u, rfl⟩ := h
  exact (coordHeight_ofFn _).trans
    (projectiveHeight_mul (Set.finite_range _) u.ne_zero)

theorem height_raw (e : G.L ≅ sheaf L) (y : Y.pt F) :
    G.height y = projectiveHeight (fun i => y.eval (raw e (G.s i))) :=
  coordHeight_raw G e y (Classical.epsilon_spec (G.nonempty_valueLists y))

theorem coordHeight_eq (y : Y.pt F) {vs} (h : vs ∈ G.valueLists y) :
    coordHeight vs = G.height y := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
  rw [G.height_raw e]
  exact coordHeight_raw G e y h

end Generator

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ProjectiveHeights
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projective interpretation of heights

The generating sections determine a unique map to projective space by
their values on points over local rings. Local tuples defining this map
give a recipe for the height.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open PSpace (Rep)

namespace OAI.NumberTheory.EffectiveVojta

variable {Y : Scheme.{0}}

namespace Generator
variable (G : Generator Y)

theorem defines : G.Defines G.map :=
  G.existsUnique_defines.exists.choose_spec

end Generator

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HeightEncoding
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding heights from graph equations and local sections

Each of the two line bundles is presented by a pair of generating
systems. For each system, `Via.Valid` uses a cover of the preimage of
the source patch, graph equations for the lift, and tuples presenting
the projective map. `ViaHeight` combines the data for a pair. Conversion
to the height code is primitive recursive.

These presentations exist for each source patch. For the identity
modification one may give the tuples directly on that patch.
`Routes.Valid.realizes` also allows local recipes for the lift.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}
variable {f : Y ⟶ X} {a : Patch π} {α : K} {G : Generator Y}

theorem Routes.Valid.realizes {ρ : Y ⟶ Sp K} {R}
    (h : Routes.Valid f a α (fun b : Patch ρ => LocalLaws b α G.map (Equiv.refl _)) R)
    (hf : f ≫ π = ρ) :
    G.Realizes f a α (Routes.compile a.n R) := by
  intro F _ _ y hπ hx
  have hv := h.rep hf y hx
  rw [hπ, Sp.toRingHom_pt] at hv
  refine ⟨hv.1, fun v h => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hv.2 h
  exact (G.defines y u).mp hu

theorem Via.Valid.realizes {v}
    (h : Via.Valid (f ≫ π) f a α G.map (Equiv.refl _) v)
    (hi : IsIso (f ∣_ a.U)) :
    G.Realizes f a α (Via.compile a.n v) :=
  (h.routes fun y _ hy he => (existsUnique_lift hi (f.pt y) hy).unique rfl he.symm).realizes rfl

namespace ViaHeight

variable {L : Y.Modules}

theorem Valid.realizes {P : Presentation L} {v}
    (h : Valid P f a α v) (hi : IsIso (f ∣_ a.U)) :
    P.Realizes f a α (compile a.n v) :=
  ⟨h.1.realizes hi, h.2.realizes hi⟩

theorem exists_valid [NumberField K] (P : Presentation L) (f : Y ⟶ X) (a : Patch π)
    [IsSeparated π] [LocallyOfFiniteType (f ≫ π)] [QuasiCompact (f ≫ π)]
    {q : Coeff} (hα : q.Represents α) :
    ∃ v, Valid P f a α v := by
  obtain ⟨v, hv⟩ := Via.exists_valid _ f a rfl hα P.pos.map (Equiv.refl _)
  obtain ⟨w, hw⟩ := Via.exists_valid _ f a rfl hα P.neg.map (Equiv.refl _)
  exact ⟨(v, w), hv, hw⟩

end ViaHeight

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ContactCode_Exclusions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Excluding finite places

A list containing a nonzero element of each excluded prime ideal suffices
to skip all the excluded places. One can use ideal generators or the
underlying rational primes. The test may also skip other places.
-/

section

open OAI.NumberTheory.Transcendence.Arith IsLocalRing

namespace OAI.NumberTheory.EffectiveVojta.ContactCode

variable {k : Type} [Field k] {F : Type} [Field F] {R : ValuationSubring F}

variable {C : ContactCode} {α : k} {f : k →+* F}

open scoped NumberField

variable [NumberField k]

variable {S : Finset (FinPlace k)} {gs : List Coeff}

/-- Alternatively, include the rational primes themselves. -/
theorem covers_of_primes
    (h : ∀ v ∈ S, ∃ g ∈ gs, g.eval α = v.resPrime.val) : Covers α S gs := by
  intro v hv
  obtain ⟨g, hmem, he⟩ := h v hv
  refine ⟨g, hmem, ?_⟩
  rw [he]
  exact ⟨by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩

theorem exists_covers (α : k) (S : Finset (FinPlace k)) :
    ∃ gs, Covers α S gs := by
  refine ⟨S.toList.map fun v => [(v.resPrime.val, 1)], covers_of_primes ?_⟩
  intro v hv
  exact ⟨_, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩, by simp [Coeff.eval]⟩

end OAI.NumberTheory.EffectiveVojta.ContactCode
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HomogeneousContactEncoding
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding homogeneous contact

`HomInput` uses guards for excluded places, graph equations for patch
transitions, local laws for the embedding, and homogeneous equations.
The general statement also allows other transition recipes. On the
standard patches of the contact embedding the identity recipe suffices.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

variable {α : K} {a : Patch π} {e : ProjectiveEmbedding π}

open Primrec

-- Primcodable on nested products
set_option synthInstance.maxSize 512

variable [NumberField K] {D : Set X}

theorem HomogContact.presented (c : HomogContact π D)
    {gs : List Coeff} {r : Recipe} {B : List Poly}
    (hc : ContactCode.Covers α c.S gs)
    (hr : c.embedding.Presented α a r)
    (hB : B.map (fun p => p.val α c.embedding.n) = c.equations) :
    c.Presented α a (ContactCode.homogeneous gs r B) :=
  ⟨hc, rfl, _, _, rfl, hr, hB⟩

namespace HomInput

theorem Valid.sound {c : HomogContact π D} {i : HomInput} (h : Valid c a α i) :
    c.Presented α a (i.compile a.n) :=
  c.presented h.1
    (fun x hx => ⟨(h.2.1.eval_id x hx).1, fun _ hw => (h.2.1.eval_id x hx).2 hw⟩) h.2.2

theorem exists_valid [IsProper π] (c : HomogContact π D) (a : Patch π)
    {q : Coeff} (hα : q.Represents α) :
    ∃ i, Valid c a α i := by
  obtain ⟨gs, hgs⟩ := ContactCode.exists_covers α c.S
  obtain ⟨v, hv⟩ := Via.exists_valid π (𝟙 X) a (Category.id_comp π) hα
    c.embedding.j c.embedding.index
  obtain ⟨B, hB⟩ := (Poly.val_surjective hα _).list_map c.equations
  exact ⟨(gs, v, B), hgs, hv, hB⟩

end HomInput

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ChartTransitions
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transitions between coordinate patches

Graph equations give exact partial transitions on field points. Composing with these
transitions combines lifts on a cover into a single lift to a chosen patch. The proofs
use the methods of `HeightGraphEquations` and `ModelContactEncoding`.
-/

section

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory

variable {K : Type} [Field K] {X Y : Scheme.{0}} {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}

namespace Routes

variable {a : Patch π} {b : Patch ρ} {f : Y ⟶ X} {α : K} {r : Recipe}

theorem exact_id_iff {b : Patch π} :
    Exact (𝟙 X) a α b r ↔ a.Transition b α r := by
  simp only [Exact, Scheme.pt.pt_id, Patch.Transition]

end Routes

theorem GraphEqs.transition {a b : Patch π} {α : K} {E : List Poly}
    (h : GraphEqs a b (𝟙 X) α E) :
    a.Transition b α (Recipe.graph a.n b.n E) :=
  Routes.exact_id_iff.mp (fun y hy => h.eval (fun _ _ _ he => by simpa using he) y hy)

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Patch_PrincipalOpens
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Principal opens on an affine patch

The nonvanishing loci of coded polynomials form a basis on the patch. Testing
all those that contain the generic point therefore detects genericity.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Patch

variable {X : Scheme.{0}}

/-- Finite polynomial test for membership in a closed set on a patch. -/
lemma exists_equations {R : Type} [CommRing R] {π : X ⟶ Sp R} (P : Patch π)
    [TopologicalSpace.NoetherianSpace X] (Z : Set X) (hZ : IsClosed Z) :
    ∃ B : List (MvPolynomial (Fin P.n) R), ∀ x ∈ P.U,
      x ∈ Z ↔ ∀ b ∈ B, ¬ IsUnit (P.eval b x) := by
  let V : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  let ι := {p // P.U ⊓ X.unitOpen (P.eval p) ≤ V}
  have hk := TopologicalSpace.NoetherianSpace.isCompact ((P.U ⊓ V : X.Opens) : Set X)
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover
    (fun i : ι => (X.unitOpen (P.eval i.1) : Set X))
    (fun i => (X.unitOpen (P.eval i.1)).isOpen) (by
      intro x hx
      obtain ⟨p, hp, hp'⟩ := P.chart.exists_eval_unitOpen hx.1 V hx.2
      exact Set.mem_iUnion.mpr ⟨⟨p, hp'⟩, hp⟩)
  refine ⟨s.toList.map (fun i => i.1), fun x hx => ⟨?_, ?_⟩⟩
  · intro hz p hp h
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    exact i.2 ⟨hx, (P.chart.reg_eval _ _ hx).mem_unitOpen.mpr h⟩ hz
  · intro h
    by_contra hz
    obtain ⟨i, hi, him⟩ := Set.mem_iUnion₂.mp (hs ⟨hx, hz⟩)
    exact h _ (List.mem_map_of_mem (Finset.mem_toList.mpr hi))
      (Scheme.isUnit_of_mem_unitOpen him)

end OAI.NumberTheory.EffectiveVojta.Patch
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Counting_ContactIndicator
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Basic properties of the contact indicator. -/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField Filter
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {F : Type} [Field F] [NumberField F]

lemma countingBase_finiteType (S : Finset (FinPlace K)) :
    Algebra.FiniteType ℤ (countingBase S) := by
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  choose f hf using h
  have flt (v : FinPlace K) : v.abv (f v) < 1 := by
    rw [v.abv_of_span_eq_pow (hf v)]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.one_lt_step hn.ne')
  have fnz (v : FinPlace K) : (f v : K) ≠ 0 := by
    rw [Ne, ← v.abv.eq_zero]
    rw [v.abv_of_span_eq_pow (hf v)]
    exact inv_ne_zero (pow_ne_zero n v.step_pos.ne')
  let a : K := ∏ v ∈ S, (f v : K)
  have anz : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ => fnz v)
  have alt (v : FinPlace K) (hv : v ∈ S) : v.abv a < 1 := by
    unfold a
    rw [map_prod, Finset.prod_eq_single_of_mem v hv]
    · exact flt v
    · intro w _ h
      exact FinPlace.abv_of_span_eq_pow_ne (hf w) h.symm
  have aeq (v : FinPlace K) (hv : v ∉ S) : v.abv a = 1 := by
    unfold a
    rw [map_prod]
    exact Finset.prod_eq_one fun w hw =>
      FinPlace.abv_of_span_eq_pow_ne (hf w) (ne_of_mem_of_not_mem hw hv).symm

  refine Algebra.FiniteType.trans (S := 𝓞 K) inferInstance ?_
  rw [← Subalgebra.fg_iff_finiteType, Subalgebra.fg_def]
  refine ⟨{a⁻¹}, Set.finite_singleton _, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    intro v hv
    rw [← FinPlace.abv_le_one_iff, map_inv₀, aeq v hv, inv_one]
  intro x hx
  have sx : ∀ᶠ i : ℕ in atTop, ∀ v ∈ S, v.abv (x * a^i) ≤ 1 := by
    rw [eventually_all_finset]
    intro v hv
    simp_rw [map_mul, map_pow]
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.abv.nonneg _) (alt v hv)).const_mul (v.abv x)
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds one_pos)
  obtain ⟨i, hi⟩ := sx.exists
  have : _root_.IsIntegral ℤ (x * a^i) := by
    rw [FinPlace.isIntegral_iff]
    intro v
    by_cases hv : v ∈ S
    · exact hi _ hv
    rw [map_mul, map_pow, aeq v hv, one_pow, mul_one, FinPlace.abv_le_one_iff]
    exact hx _ hv
  let y : 𝓞 K := ⟨_, this⟩
  have e : x = algebraMap (𝓞 K) K y * (a⁻¹)^i := by
    change x = x * _ * _
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ anz, one_pow, mul_one]
  rw [e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (pow_mem (Algebra.subset_adjoin (Set.mem_singleton a⁻¹)) _)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ModelContactEncoding
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding contact data from a model

The model input uses the same field element codes throughout, including
for coefficients in the ring of S-integers. It consists of

* A list of generators for the excluded primes, flattened to one list of field elements.
* An affine cover of the model with coordinates generating each patch ring over the S-integers.
* Graph equations for the identification of generic fibres. Coordinates on the source patch
  come first, followed by those on the model patch. Include patch equations where needed.
* Equations on each model patch for the support of the closed subscheme.

The conversion from `ModelInput` to `ContactCode` is primitive recursive.
-/

section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.EffectiveVojta

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}

namespace ModelContact

variable (m : ModelContact π D)

theorem exists_encodesTarget (q : Patch m.model) {α : k} {k₀ : Coeff}
    (hα : k₀.Represents α) : ∃ ps, m.EncodesTarget q α ps := by
  have := countingBase_finiteType m.S
  have : IsNoetherianRing (countingBase m.S) :=
    Algebra.FiniteType.isNoetherianRing ℤ _
  have := QuasiCompact.compactSpace_of_compactSpace m.model
  have := LocallyOfFiniteType.isLocallyNoetherian m.model
  have : AlgebraicGeometry.IsNoetherian m.Y := {}
  obtain ⟨B, hB⟩ := q.exists_equations m.target m.closed
  obtain ⟨ps, e⟩ := (Poly.val_surjective hα q.n).list_map
    (B.map (MvPolynomial.map (countingBase m.S).val.toRingHom))
  exact ⟨ps, B, hB, e⟩

/-- The model graph is simply a chart transition **in X** from the
source patch to the generic fibre of a model patch.  For instance, if using
`ContactCode` directly with local data in place of graph equations,
`Routes.Valid.transition` applies: route into some intermediate patch
and then follow the transition to this one. -/
theorem graph_iff_transition (a : Patch π) (q : Patch m.model) (α : k) (r : Recipe) :
    m.Graph α a q r ↔ a.Transition (q.pullback m.pb) α r := by
  simp only [Graph, Scheme.pt.support_pt, Patch.Transition, q.pullback_coord]
  rfl

end ModelContact

namespace ModelInput

theorem Piece.Valid.sound {m : ModelContact π D} {a : Patch π} {α : k}
    {q : Patch m.model} {p : Piece} (h : Piece.Valid m a α q p) :
    m.ChartAt α a q (p.compile a.n) := by
  rw [Piece.compile, h.1]
  exact ⟨(m.graph_iff_transition a q α _).mpr (GraphEqs.transition h.2.1), h.2.2⟩

theorem Valid.sound {m : ModelContact π D} {a : Patch π} {α : k}
    {i : ModelInput} (h : Valid m a α i) : m.Presented α a (i.compile a.n) where
  flag := rfl
  omits := h.1
  chart := by
    intro p hp
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨q, hq⟩ := h.2.1 p hp'
    exact ⟨q, hq.sound⟩
  cover y := by
    obtain ⟨p, hp, q, hq, hx⟩ := h.2.2 y
    exact ⟨_, List.mem_map_of_mem hp, q, hq.sound, hx⟩

theorem exists_valid [IsSeparated π] (m : ModelContact π D) (a : Patch π)
    {α : k} {k₀ : Coeff} (hα : k₀.Represents α) : ∃ i, Valid m a α i := by
  obtain ⟨gs, hg⟩ := ContactCode.exists_covers α m.S
  obtain ⟨qs, hqs⟩ := Patch.exists_cover m.model
  have each (q : Patch m.model) : ∃ p, Piece.Valid m a α q p := by
    obtain ⟨E, he⟩ := exists_graphEqs a (q.pullback m.pb) (𝟙 X) (Category.id_comp π) hα
    obtain ⟨ps, hp⟩ := m.exists_encodesTarget q hα
    exact ⟨((q.n, E), ps), rfl, he, hp⟩
  choose p hp using each
  refine ⟨(gs, qs.map p), hg, ?_, ?_⟩
  · intro _ h
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
    exact ⟨q, hp q⟩
  · intro y
    obtain ⟨q, hq, hy⟩ := hqs y
    exact ⟨_, List.mem_map_of_mem hq, q, hp q, hy⟩

end ModelInput

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Comparison_Variety
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Variety facts and log canonical line -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (lineMeaning logMeaning volumeSpec)
open Geometry.Bridge (sheaf)

variable {X : Scheme.{0}}
variable {L L' : X.Line} {M N : X.Modules}

variable {k : Type} [Field k] {π : X ⟶ sp k}

/-! ### Positivity -/

lemma Represents.ample_iff (h : Represents L M) [CompactSpace X] :
    Ample M ↔ L.IsAmple := by
  constructor
  · refine fun a => ⟨inferInstance, fun x => ?_⟩
    obtain ⟨n, hn, s, U, hx, hU⟩ := a x
    obtain ⟨e⟩ := h.pow n
    have r := raw_reg e s
    have hu y := (hU y).trans (raw_generates e ..)
    refine ⟨n, hn, raw e s, r, (hu x).mp hx, ?_⟩
    have eq : X.unitOpen (raw e s) = U.1 :=
      TopologicalSpace.Opens.ext (Set.ext fun y =>
        (lineMeaning.unitOpen _ _ r y).trans (hu y).symm)
    rw [eq]
    exact U.2
  · intro a x
    obtain ⟨n, hn, r, hr, hx, ha⟩ := a.exists_affine x
    obtain ⟨e⟩ := h.pow n
    obtain ⟨s, rfl⟩ := lift_global e hr
    have hu := lineMeaning.unitOpen _ _ hr
    exact ⟨n, hn, s, ⟨_, ha⟩, (hu x).mpr hx, fun y =>
      (hu y).trans (raw_generates e ..).symm⟩

/-! ### Uniqueness of the canonical bundle -/

variable [CharZero k] [IsIntegral X]

lemma empty_snc (π : X ⟶ sp k) [IsProper π] [Smooth π] :
    HasSimpleNormalCrossings (vanishing (X := X) ∅) :=
  (((logMeaning π).snc ∅).mp (logMeaning π).empty.1).2.2

lemma logFacts (π : X ⟶ sp k) [IsProper π] [Smooth π] : LogFacts π where
  snc D h := by
    obtain ⟨h, e⟩ := ((logMeaning π).sncIdeal D).mp h
    exact (normalCrossings_iff π D).mpr ⟨(logMeaning π).subset _ h, e⟩
  empty := empty_snc π
  empty_log M h := by
    have dimensionOfSections := (logMeaning π).empty
    have n := (logMeaning π).subset ∅ dimensionOfSections.1
    have r := represents_logCanonicalBundle π (D := Geometry.boundaryIdeal (X := X) ∅)
      (((logMeaning π).nc ∅).mp n).2
    rw [((logMeaning π).divisor _ n).1] at r
    obtain ⟨i⟩ := r.congr dimensionOfSections.2
    obtain ⟨j⟩ := canonical_unique canonical h
    exact ⟨i ≪≫ j⟩
  divisor _ := divisor π
  geometric D :=
    ((logMeaning π).geometric (IsPullback.of_hasPullback π (barMap k))).2 D
  canonical D h := by
    have r := represents_logCanonicalBundle π h
    refine ⟨r.line, fun L => ?_⟩
    rw [logCanonical_iff h]
    constructor
    · rintro ⟨i⟩
      obtain ⟨j⟩ := r
      exact ⟨j ≪≫ i.symm⟩
    · rintro ⟨i⟩
      exact r.trans i

theorem variety (π : X ⟶ sp k) [IsProper π] : VarietyFacts π where
  dim := by
    obtain ⟨d, hd, _⟩ := (volumeSpec π 1).growth
    exact ⟨d, hd.symm⟩
  finite M h := by
    obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
    obtain ⟨f⟩ := global_iso π e
    let := globals π M
    let := globals π (sheaf L)
    have : FiniteDimensional k Γ(sheaf L, ⊤) := (volumeSpec π L).finite
    exact Module.Finite.equiv f.symm
  positivity _ _ h e := by
    have := QuasiCompact.compactSpace_of_compactSpace π
    obtain ⟨_, r⟩ := isLine_iff_exists_representation.mp h
    exact ⟨(r.big_iff π).trans ((r.trans e).big_iff π).symm,
      r.ample_iff.trans (r.trans e).ample_iff.symm⟩
  log _ := logFacts π

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_FixedRank_Comparison
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing canonical bundles

On a smooth proper integral variety in characteristic zero, the cotangent
sheaf has rank equal to the Krull dimension. Consequently requiring this
equality gives the same predicate on log canonical bundles, and so the same
choice of bundle, for a normal crossings divisor.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.FixedRank

open Geometry.Bridge (sheaf)

variable {X : Scheme.{0}} {k : Type} [Field k] {π : X ⟶ sp k} {M : X.Modules}

variable [CharZero k] [IsIntegral X]

lemma logFacts (π : X ⟶ sp k) [IsProper π] [Smooth π] : LogFacts π where
  snc := (Comparison.logFacts π).snc
  empty := (Comparison.logFacts π).empty
  empty_log L h := by
    have f := Comparison.logFacts π
    rw [logCanonicalBundle_eq π (f.snc _ f.empty)]
    exact f.empty_log L h.forget_rank
  divisor := (Comparison.logFacts π).divisor
  geometric := (Comparison.logFacts π).geometric
  canonical D h := by
    rw [logCanonicalBundle_eq π h]
    obtain ⟨line, unique⟩ := (Comparison.logFacts π).canonical D h
    exact ⟨line, fun L => (logCanonical_iff h).trans (unique L)⟩

theorem variety (π : X ⟶ sp k) [IsProper π] : VarietyFacts π where
  dim := (Comparison.variety π).dim
  finite := (Comparison.variety π).finite
  positivity := (Comparison.variety π).positivity
  log _ := logFacts π

end OAI.NumberTheory.Vojta.FixedRank
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_AffinePresentation
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From affine presentations to solver inputs

The compiler is primitive recursive on codes for graph equations, local section
tuples and contact data. Every valid presentation compiles to an encoding of
the same problem. Such presentations exist for every problem.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

namespace Source

-- Large product
set_option synthInstance.maxSize 1000

section Contact

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}

attribute [local irreducible] Primrec

private theorem contact_sound {c : Contact π D} {a : Patch π} {α : K}
    {v : ModelInput ⊕ HomInput} (h : GoodContact c a α v) :
    c.Presented α a (compileContact a.n v) := by
  cases c <;> cases v
  · exact ModelInput.Valid.sound h
  · exact False.elim h
  · exact False.elim h
  · exact HomInput.Valid.sound h

private theorem contact_exists [IsProper π] (c : Contact π D) (a : Patch π)
    {α : K} {q : Coeff} (h : q.Represents α) : ∃ v, GoodContact c a α v := by
  cases c with
  | inl m =>
    obtain ⟨i, hi⟩ := ModelInput.exists_valid m a h
    exact ⟨.inl i, hi⟩
  | inr m =>
    obtain ⟨i, hi⟩ := HomInput.exists_valid m a h
    exact ⟨.inr i, hi⟩

end Contact

variable {P : Problem} {α : P.K} {s : Source}

/-- Thus one applies the solver directly on the compilation,
with output equations in this presentation. -/
theorem Valid.sound (h : Valid P α s) : P.Encoded α (compile s) := by
  obtain ⟨hk, hb, he, h⟩ := h
  have h' : List.Forall₂ (fun a i => a ∈ P.patches ∧ Good P α a i) P.patches s.1.2 :=
    (List.forall₂_and_left _ _).mpr ⟨fun _ ha => ha, h⟩
  refine ⟨hk, hb, he, List.forall₂_map_right_iff.mpr (h'.imp ?_)⟩
  rintro a i ⟨ha, hq, hk, he, hc⟩
  change P.Row α a (compileItem i)
  have iso := P.iso_over _ ha
  rw [compileItem, hq.1]
  exact ⟨hq, hk.realizes iso, he.realizes iso, contact_sound hc⟩

private theorem item_exists {q : Coeff} (h : q.Represents α) (a : Patch P.π) :
    ∃ i, Good P α a i := by
  have := P.proper
  have := P.properY
  obtain ⟨p, hp⟩ := a.exists_encodes h
  obtain ⟨k, hk⟩ := ViaHeight.exists_valid P.hKD P.f a h
  obtain ⟨e, he⟩ := ViaHeight.exists_valid P.hA P.f a h
  obtain ⟨c, hc⟩ := contact_exists P.contact a h
  exact ⟨(p, k, e, c), hp, hk, he, hc⟩

/-- For any primitive-element presentation of the number field. -/
theorem exists_valid {q : Coeff} (h : q.Represents α) : ∃ s, Valid P α s ∧ s.1.1 = q := by
  choose i hi using item_exists h
  obtain ⟨e, he⟩ := OAI.NumberTheory.Transcendence.Effective.surjective_decodeRat P.ε
  exact ⟨((q, P.patches.map i), P.b, e), ⟨h, rfl, he,
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr (fun a _ => hi a))⟩, rfl⟩

end Source

theorem Problem.coverage (P : Problem) : ∃ α u, P.Encoded α u := by
  obtain ⟨α, _, h⟩ := Coeff.exists_represents P.K
  obtain ⟨_, hs, _⟩ := Source.exists_valid (P := P) h
  exact ⟨_, _, hs.sound⟩

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HomogeneousCoordinates
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Homogeneous coordinates in a projective embedding

`ProjectiveEmbedding.Rep` expresses `PSpace.Rep` in numbered coordinates.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace ProjectiveEmbedding

variable {e : ProjectiveEmbedding π}
variable {R R' : Type} [CommRing R] [CommRing R'] {x : X.pt R} {u u' : Fin e.n → R}

lemma exists_rep (e : ProjectiveEmbedding π) [IsLocalRing R] (x : X.pt R) :
    ∃ u, e.Rep x u := by
  obtain ⟨u, hu, _⟩ := e.exists_rep_eq_one x
  exact ⟨u, hu⟩

lemma Rep.exists_isUnit [IsLocalRing R] (h : e.Rep x u) : ∃ i, IsUnit (u i) := by
  obtain ⟨i, hi⟩ := (PSpace.Rep.unimod h).exists_isUnit
  exact ⟨_, hi⟩

end ProjectiveEmbedding

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_PrimitiveNormalization
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Primitive normalization and reduction of homogeneous equations

This file proves the elementary valuation-theoretic facts for interpreting
the homogeneous contact test of the statement.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace HomogContact

variable {F : Type} [Field F] {ι : Type} {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-! ### Existence -/

theorem exists_primitive_rep (v : Valuation F Γ) (e : ProjectiveEmbedding π)
    (x : X.pt F) : ∃ u, e.Rep x u ∧ Primitive v u := by
  obtain ⟨u, hu⟩ := e.exists_rep x
  obtain ⟨j, hj⟩ := hu.exists_isUnit
  obtain ⟨i, hi, hi'⟩ := normalize v (u := u) Finset.univ (by simp) ⟨j, hj.ne_zero⟩
  exact ⟨_, hu.unit_smul (Units.mk0 _ (inv_ne_zero hi)), hi'⟩

/-! ### Independence of choices -/

variable {v : Valuation F Γ}

private lemma val_le {u : ι → F} {a b : F}
    (ha : Primitive v (fun i => a * u i)) (hb : Primitive v (fun i => b * u i)) :
    v a ≤ v b := by
  obtain ⟨i, hi : v (b * u i) = 1⟩ := hb.2
  calc
    v a = v a * v (b * u i) := by rw [hi, mul_one]
    _ = v b * v (a * u i) := by rw [map_mul, map_mul, mul_left_comm]
    _ ≤ v b := mul_le_of_le_one_right zero_le (ha.1 i)

private lemma val_eq {u : ι → F} {a b : F}
    (ha : Primitive v (fun i => a * u i)) (hb : Primitive v (fun i => b * u i)) :
    v a = v b :=
  le_antisymm (val_le ha hb) (val_le hb ha)

variable {r : K →+* F} {p : MvPolynomial ι K} {a b : F}

lemma PrimitiveScale.val_eq (ha : PrimitiveScale v r p a)
    (hb : PrimitiveScale v r p b) : v a = v b :=
  HomogContact.val_eq ha hb

lemma primitive_eval_val_eq {e : ProjectiveEmbedding π} {x : X.pt F}
    {u u' : Fin e.n → F}
    (hr : e.Rep x u) (hr' : e.Rep x u') (h : Primitive v u) (h' : Primitive v u')
    {p : MvPolynomial (Fin e.n) K} {d : ℕ} (hp : p.IsHomogeneous d) :
    v (p.eval₂ r u) = v (p.eval₂ r u') := by
  obtain ⟨c, rfl⟩ := hr.exists_unit_smul hr'
  have hc : v c = 1 :=
    (val_eq (u := u) (b := 1) h' (by simpa using h)).trans (map_one v)
  have hs : p.eval₂ r (c • u) = (c : F) ^ d * p.eval₂ r u :=
    PSpace.hom_eval_scale hp (MvPolynomial.eval₂Hom _ _) (MvPolynomial.eval₂Hom _ _) _
      (by simp) (by simp [Units.smul_def])
  rw [hs, map_mul, map_pow, hc, one_pow, one_mul]

/-! ### Literal reduction -/

open MvPolynomial IsLocalRing

end HomogContact

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HomogeneousContact
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Homogeneous contact

Contact is independent of the chosen primitive vectors. Points off
the divisor have contact at only finitely many places.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace HomogContact

open OAI.NumberTheory.Transcendence.Arith Filter

variable [NumberField K] {F : Type} [Field F] [NumberField F] {D : Set X}
variable {c : HomogContact π D} {x : X.pt F} {w : FinPlace F}

/-- At a contact, each nonzero equation vanishes on reduction in
**any** locally primitive normalization of the coordinates and coefficients.
See `eval_reduction_eq_zero_iff` for the literal residue field reading. -/
theorem reduction_of_hit (h : c.hit x w)
    {u} (hr : c.embedding.Rep x u) (hu : Primitive (w.valuation F) u)
    {p} (hp : p ∈ c.equations) (hne : p ≠ 0) {a : F}
    (ha : PrimitiveScale (w.valuation F) (π.pt x).toRingHom p a) :
    w.valuation F (a * p.eval₂ (π.pt x).toRingHom u) < 1 := by
  obtain ⟨-, u', hr', hu', h⟩ := h
  obtain ⟨b, hb, hlt⟩ := h p hp hne
  obtain ⟨d, hd⟩ := c.cuts.1 p hp
  rw [map_mul, ha.val_eq hb, primitive_eval_val_eq hr hr' hu hu' hd, ← map_mul]
  exact hlt

/-- The choice-independent reading of homogeneous contact, including
existence of all the normalizations. -/
theorem foundations (c : HomogContact π D) (x : X.pt F) (w : FinPlace F)
    (hw : w.comap (π.pt x).toRingHom ∉ c.S) :
    let r := (π.pt x).toRingHom
    let v := w.valuation F
    (∃ u, c.embedding.Rep x u ∧ Primitive v u) ∧
    (∀ p ∈ c.equations, p ≠ 0 → ∃ a, PrimitiveScale v r p a) ∧
    (∀ u, c.embedding.Rep x u → Primitive v u →
      ∀ a : MvPolynomial (Fin c.embedding.n) K → F,
      (∀ p ∈ c.equations, p ≠ 0 → PrimitiveScale v r p (a p)) →
      (c.hit x w ↔ ∀ p ∈ c.equations, p ≠ 0 → v (a p * p.eval₂ r u) < 1)) := by
  intro r v
  refine ⟨exists_primitive_rep v _ _, fun p _ hp => ?_, fun u hr hu a ha => ?_⟩
  · obtain ⟨a, ha⟩ := exists_primitiveScale v r hp
    exact ⟨_, ha⟩
  · exact ⟨fun h p hp hn => reduction_of_hit h hr hu hp hn (ha p hp hn),
      fun h => ⟨hw, u, hr, hu, fun p hp hn => ⟨a p, ha p hp hn, h p hp hn⟩⟩⟩

private lemma eventually_val_one {a : F} (ha : a ≠ 0) :
    ∀ᶠ w : FinPlace F in cofinite, w.valuation F a = 1 := by
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one ha)] with w hw
  rw [← map_one (w.valuation F), le_antisymm_iff, ← w.abv_le_iff, ← w.abv_le_iff,
    ← le_antisymm_iff, map_one]
  exact hw

private lemma eventually_primitive_rep {n : ℕ} {u : Fin n → F}
    (h : ∃ i, u i = 1) :
    ∀ᶠ w : FinPlace F in cofinite, Primitive (w.valuation F) u := by
  have h' : ∀ᶠ w : FinPlace F in cofinite, ∀ i, w.abv (u i) ≤ 1 :=
    eventually_all.mpr fun i => Place.eventually_iff_fin.mp (Place.eventually_le_one (u i))
  obtain ⟨i, hi⟩ := h
  filter_upwards [h'] with w hw
  exact ⟨fun j => (w.abv_le_one_iff _).mp (hw j), i, by rw [hi, map_one]⟩

omit [NumberField K] in
private lemma eventually_primitiveScale_one {ι : Type} {p : MvPolynomial ι K}
    (r : K →+* F) (hp : p ≠ 0) :
    ∀ᶠ w : FinPlace F in cofinite, PrimitiveScale (w.valuation F) r p 1 := by
  have h' : ∀ᶠ w : FinPlace F in cofinite,
      ∀ m ∈ p.support, w.valuation F (r (p.coeff m)) = 1 :=
    p.support.finite_toSet.eventually_all.mpr fun m hm =>
      eventually_val_one ((map_ne_zero r).mpr (MvPolynomial.mem_support_iff.mp hm))
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
  filter_upwards [h'] with w hw
  simp only [PrimitiveScale, Primitive, one_mul]
  refine ⟨fun i => ?_, m, hw m hm⟩
  by_cases hi : p.coeff i = 0
  · simp [hi]
  · exact (hw i (MvPolynomial.mem_support_iff.mpr hi)).le

theorem finite_hit (c : HomogContact π D) (x : X.pt F) (hx : x.support ∉ D) :
    {w | c.hit x w}.Finite := by
  obtain ⟨u, hr, hu⟩ := c.embedding.exists_rep_eq_one x
  rw [c.cuts.2 x u hr] at hx
  push Not at hx
  obtain ⟨p, hp, hne⟩ := hx
  have hp' : p ≠ 0 := by rintro rfl; simp at hne
  rw [← compl_compl {w | c.hit x w}]
  apply (eventually_cofinite (p := fun w => ¬ c.hit x w)).mp
  filter_upwards [eventually_primitive_rep hu,
    eventually_primitiveScale_one (π.pt x).toRingHom hp', eventually_val_one hne]
    with w hu' hscale hv h
  have hlt := reduction_of_hit h hr hu' hp hp' hscale
  rw [one_mul, hv] at hlt
  exact lt_irrefl _ hlt

end HomogContact

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ModelContact_ReductionTest
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_add _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_sub _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_sup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_zero _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_inv _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_one _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs_zero _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_sub _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Detecting contact in a model

Reduction exists and is unique at each nonexcluded finite place. Lifting
in a patch disjoint from the closed target proves finiteness of the
contacts. When the guards pass, `Presented.test_iff` characterizes
contact by evaluating coordinates and polynomials at the original point.
This argument works for arbitrary valuations.
-/

section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith Filter OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.EffectiveVojta.ModelContact

open ContactCode

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}
  {F : Type} [Field F] {R : ValuationSubring F}

section std

variable [NumberField F]

private theorem ev_integral (ys : List F) :
    ∀ᶠ (w : FinPlace F) in cofinite, Integral (· ∈ finRing w) ys := by
  induction ys with
  | nil => simp [Integral]
  | cons a ys ih =>
    have : ∀ᶠ (w : FinPlace F) in cofinite, w.abv a ≤ 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_le_one a)
    filter_upwards [this, ih] with w hw hw'
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (mem_finRing ..).mpr hw
    · exact hw' _ ht

theorem finite_hit (m : ModelContact π D) (x : X.pt F) (hx : x.support ∉ D) :
    {w | m.hit x w}.Finite := by
  let U : m.Y.Opens := ⟨_, m.closed.isOpen_compl⟩
  have : (m.j.pt x).support ∈ U := by
    rw [Scheme.pt.support_pt]
    change x.support ∉ m.j ⁻¹' m.target
    rw [m.preimage]
    exact hx
  obtain ⟨q, hq, hle⟩ := Patch.exists_mem_patch_le m.model this
  suffices ∀ᶠ w in cofinite, ¬ m.hit x w by simpa [eventually_cofinite]
  filter_upwards [ev_integral (q.coord (m.j.pt x))] with w hw
  rintro ⟨_, y, hy, h⟩
  exact hle ((patch_iff q y hy).mpr ⟨hq, hw⟩) h

end std

end OAI.NumberTheory.EffectiveVojta.ModelContact
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Contact_CountingFunction
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The truncated counting function

The counting function satisfies `ContactReading`. Each place selected
by the test contributes once. At a finite place the product of the
weight and the step equals the normalized logarithm of the residue
field size. The valuation ring is the localization of the integers at
that place. Excluded primes are detected by contraction to the base field.
-/

section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry

namespace OAI.NumberTheory.EffectiveVojta.Contact

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}
  {F : Type} [Field F] [NumberField F]

theorem finite_hit (t : Contact π D) (x : X.pt F) (hD : x.support ∉ D) :
    {w | t.hit x w}.Finite := by
  cases t with
  | inl m => exact m.finite_hit x hD
  | inr m => exact m.finite_hit x hD

end OAI.NumberTheory.EffectiveVojta.Contact
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Comparison_Counting
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passage for points and counting -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (AlgPoint ReductionModel)
open OAI.NumberTheory.Transcendence.Arith (FinPlace)

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ sp k}
variable {F : Type} [Field F] [Algebra k F]

variable [NumberField k]

omit [NumberField k] in
lemma fieldOfDefinition_subsingleton (x : AlgPt π) : Subsingleton (FieldOfDefinition x) := by
  constructor
  rintro ⟨a, n, _, y, h, m⟩ ⟨b, n', _, y', h', m'⟩
  obtain rfl : a = b := le_antisymm (m _ _ h') (m' _ _ h)
  obtain rfl : y = y' := Subtype.ext (congrArg Scheme.pt.hom
    (Scheme.pt.map_field_injective a.val.toRingHom
      (Scheme.pt.ext (h.trans h'.symm)) : schemePoint y = schemePoint y'))
  rfl

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_GeometricFoundations
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Foundations for both modes -/

section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.EffectiveVojta

theorem foundations : Foundations where
  variety π := FixedRank.variety π
  patches π _ U := Patch.exists_patch π U.2
  coverage := Problem.coverage
  equation P α q p F _ _ x := by
    have h : P.π.pt (Comparison.schemePoint x) = Sp.pt (algebraMap P.K F) :=
      Scheme.pt.ext x.property
    change (Comparison.schemePoint x).support ∉ q.outside α p ↔ _
    rw [q.mem_outside α p h, not_and, not_ne_iff]
    rfl
  field P x :=
    have := P.proper
    ⟨⟨Comparison.field x⟩, Comparison.fieldOfDefinition_subsingleton x⟩
  height g _ _ _ _ x :=
    ⟨g.nonempty_valueLists x, fun _ h =>
      ⟨g.exists_ne_zero_mem x h, (g.coordHeight_eq x h).symm⟩⟩
  normalization ys _ _ _ _ i := by
    conv_lhs => rw [← List.ofFn_get ys, List.map_ofFn, coordHeight_ofFn]
    rw [Function.comp_def, projectiveHeight_map, projectiveHeight_eq (Set.finite_range _)]
  finite P _ _ _ x := P.contact.finite_hit x
  reduction _ m _ _ _ x := m.reduction x
  homogeneous _ m _ _ _ x := m.foundations x

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective truncated Vojta inequality in bounded degree

The searches `solve` and `prescribe` use a single finite configuration.
`algorithms_correct` proves partial recursiveness and termination with the
specified output on every promised input. The last three theorems package
these witnesses and the geometric foundations of Theorem A.
-/

section

namespace OAI.NumberTheory.EffectiveVojta

open ManySortedModel

-- Large instance trees for our nested data (query, answer).
set_option synthInstance.maxSize 1000

/-! ## Algorithms -/

/-! ## Verification -/

/-! ## Results -/

/-- Theorem A of *Effective truncated Vojta inequalities and the Subspace Theorem*. -/
theorem effective_truncated_height_inequality : EffectiveTruncatedHeightInequality :=
  ⟨solve_correct_s844, prescribed_correct_s844, foundations⟩

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_SolverTheorems
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective Vojta solvers in standard projective coordinates

The library packages the standard opens and sections in an atlas. The
statements below use the fractions directly. We identify the two descriptions
and transport the encoding and the inequality to the original solvers.
-/

section
noncomputable section

open CategoryTheory

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace OAI.NumberTheory.EffectiveVojta.Solvers

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

attribute [instance] Problem.field Problem.nf

attribute [local instance] FieldOfDefinition.num

end OAI.NumberTheory.EffectiveVojta.Solvers

namespace OAI.NumberTheory.EffectiveVojta.Solvers

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}

private theorem excludes_iff (C : ContactCode) (α : K) (S : Finset (FinPlace K)) :
    C.Excludes α S ↔ C.Omits α S := by
  have hu (v : FinPlace K) (x : K) : v.abv x = 1 ↔ v.valuation K x = 1 := by
    simpa using v.abv_eq_step_zpow_iff x 0
  simp only [ContactCode.Excludes, ContactCode.Omits, ne_eq, hu]

private theorem Contact.presented_iff (t : Contact π D) (α : K) (p : Patch π) (C : ContactCode) :
    t.Presented α p C ↔ t.original.Presented α p C := by
  cases t with
  | inl m =>
    change m.HasCode α p C ↔ m.Presented α p C
    rw [ModelContact.HasCode, excludes_iff]
    constructor
    · rintro ⟨hf, ho, hc, hcov⟩
      exact ⟨hf, ho, hc, hcov⟩
    · intro h
      exact ⟨h.flag, h.omits, h.chart, h.cover⟩
  | inr c =>
    change c.HasCode α p C ↔ c.original.Presented α p C
    simp only [Homogeneous.HasCode, HomogContact.Presented, Homogeneous.original,
      ProjectiveEmbedding.HasCode, ProjectiveEmbedding.Presented, coordinates_iff, excludes_iff]

private theorem Problem.encoded_iff (P : Problem) (α : P.K) (u : Input) :
    P.Encoded α u ↔ P.original.Encoded α u := by
  simp only [Encoded, EffectiveVojta.Problem.Encoded, original, Contact.presented_iff]
  rfl

/-- Every geometric problem admits a finite encoding. -/
theorem coverage_oai (P : Problem) : ∃ α u, P.Encoded α u := by
  obtain ⟨α, u, h⟩ := effective_truncated_height_inequality.foundations.coverage P.original
  exact ⟨α, u, (P.encoded_iff α u).mpr h⟩

-- The standard Primcodable instance on Input is large (nested products/lists).
set_option synthInstance.maxSize 1000

end OAI.NumberTheory.EffectiveVojta.Solvers
end
end
end

theorem solution : type_of% @OAI.NumberTheory.EffectiveVojta.Solvers.coverage_oai := @OAI.NumberTheory.EffectiveVojta.Solvers.coverage_oai
