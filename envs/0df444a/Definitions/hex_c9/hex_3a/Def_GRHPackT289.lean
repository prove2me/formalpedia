-- Prove2me | Definitions.hex_c9.hex_3a.Def_GRHPackT289
-- name    : GRHPackT289
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-11T06:47:57.037555+00:00
-- url     : https://prove2.me/theorems/c93a4dbd-e69b-54ed-b464-704190e763d0
-- title:
--   Definitions bundle GRHPackT289 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHPack.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHPack.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHPack). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 6 declarations of that development: 6 theorems.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cyclotomic.Kolyvagin.ComponentBound`, `Lib.Cyclotomic.Stickelberger.GaussSums`.
--
--   **Imports.** It imports the bundles `GRHPackT254`, `GRHPackT265`, `GRHPackT268` and `GRHPackT269` of this split.
--
--   **Imported by** (directly, in this split): the bundle `GRHPackT305`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLeanT289 (e615077d-28e3-5b64-b3a1-a4e471174f5f).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Matrix
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Subring.IntPolynomial
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finsupp.Notation
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Monad
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Fintype
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.ZMod.Torsion
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.ProperConstSMul
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_58.hex_f0.Def_GRHPackT254
import Definitions.hex_14.hex_dc.Def_GRHPackT265
import Definitions.hex_57.hex_c3.Def_GRHPackT268
import Definitions.hex_56.hex_1b.Def_GRHPackT269

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.Cyclotomic.Stickelberger.GaussSums
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.FrobGal.galAct _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.Modulus.instFintypeResRing _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.WeilData.hasWeight_upsilonU1_pow _root_.GRHPack.WeilData.hasWeight_upsilonU1_zpow _root_.GRHPack.WeilData.upsilonU1_hasWeight _root_.GRHPack.actAmax _root_.GRHPack.actBPlus _root_.GRHPack.actBcris _root_.GRHPack.actBdR _root_.GRHPack.actBdRPlus _root_.GRHPack.actOFlat _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_torsionBy _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHPack.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFaithfulSMulAinfBPlus _root_.GRHPack.instFaithfulSMulAinfWittCFlat _root_.GRHPack.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFintypeSubmoduleResFieldForall _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLevelLevelOf _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsOpenUnitsLocProd _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionPlaceAboveS _root_.GRHPack.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNonemptyWeylIndex _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulCommClassFrobGalPadicBcris _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.isSchwartzBruhat_boxIndicator _root_.GRHPack.not_isUnit_p
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.idem_univ _root_.GRHPack.Space.projOn_integrated _root_.GRHPack.Space.projOn_vacElem _root_.GRHPack.Space.projOn_ϱ _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adeleOfLocal_mem_integralOff _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.below_comap _root_.GRHPack.boxIndicator_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detOn_apply _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.entryMask _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.evalPlaces_adeleOfLocal _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isBiInvariant_basicDoubleCoset _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.iwahoriDegree _root_.GRHPack.lowerMask _root_.GRHPack.mul_mem_partialCosets_iff _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.partialHecke_top_eq_zero _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.rescale_smul _root_.GRHPack.residueOrZero_eq_zero _root_.GRHPack.sphereDensity _root_.GRHPack.star_evalPlaces _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Known result: Stickelberger's factorisation of Gauss sums and the Davenport–Hasse product
relation. Only prime fields are treated, and characters are named by the valuation of their Gauss
sum. The product relation is proved for Jacobi-type quotients of Gauss sums and only up to a root of
unity. Source: L. Washington, Introduction to Cyclotomic Fields, 2nd ed. 1997, 6.2 and Thm 15.1; for
the product relation, H. Davenport, H. Hasse, J. reine angew. Math. 172 (1935).

This file: Valuations of Gauss sums, Jacobi-type quotients, distribution relation up to roots of
unity. -/

open _root_.AddChar _root_.Int _root_.MulChar _root_.NeZero _root_.NumberField _root_.GRHPack.QZ _root_.QuotientAddGroup _root_.ValuationSubring _root_.ZMod
  _root_.NumberField.ComplexEmbedding _root_.NumberField.Embeddings

attribute [local simp ←] map_nsmul_eq_pow Finset.mul_sum cast_sum self_sub_fract pow_apply_coe
  QZ.fracRep_mk RingHom.map_pow Submodule.Quotient.mk_eq_zero valuation_le_one_iff map_nsmul
  mul_assoc

attribute [local simp] map_add_eq_mul ne add_div div_sub_one map_eq_zero_iff

variable {r m p : ℕ} [NeZero r] [hp : Fact p.Prime] {B : ClosurePlace} (hB :
  B.valuation p < 1) {v} (c : ℕ) {ψ : AddChar (ZMod p) (𝓞 Ω)} {χ :
  AddChar (ZMod r) (MulChar (ZMod p) (𝓞 Ω))} (g : ZMod r → DiscreteUnits Ω)

/-- Galois action on non-zero Gauss sums g(t) of χ_t and ψ over 𝔽_p, with t ↦ χ_t a homomorphism
on ℤ/r: there are homomorphisms K_σ from ℤ/r to Ω^× with σg(t) = K_σ(at)·g(at), where a is
the cyclotomic character of σ modulo r. -/
lemma smul_gaussSum (hg : ∀ t, (g t).toMul.1 = gaussSum (χ t) ψ) : ∃ K :
    _ → ZMod r →+ DiscreteUnits Ω, ∀ σ t, galUnitsRep σ (g t) = (K σ + g) (cycCharMod Ω r σ * t) :=
    ⟨fun σ ↦ AddMonoidHom.mk' (fun t ↦ .ofNeZero ((χ t)⁻¹ (cycCharMod Ω p σ))
  (by simp [apply_eq_zero_iff])) (by simp [DiscreteUnits.ext_iff, field]), fun σ t ↦
  DiscreteUnits.ext (by simpa [cycCharMod_spec (N := p), cycCharMod_spec (N := r), *, gaussSum,
  sum_eq_add_sum_units, Finset.smul_sum] using congr($(gaussSum_mulShift_eq _ ψ _).val))⟩

include hB

/-- Weak form of Stickelberger's theorem: for the Gauss sums g(t) of χ^t over 𝔽_p (χ of order r
prime to p, ψ non-trivial) and B above p with ord p = 1, 0 ≤ ord g(t) < 1, and t ↦ ord g(t)
is an injective homomorphism ℤ/r → ℚ/ℤ.

Known result: Stickelberger's factorisation of Gauss sums; Davenport–Hasse product relation. -/
lemma stickelberger (hg : ∀ t, (g t).toMul.1 = gaussSum (χ t) ψ) (hψ : ψ.IsPrimitive)
    (w : χ.IsPrimitive) (cp : p.Coprime r) : ∃ S :
    _ →+ QZ, (⇑S).Injective ∧ ∀ t, (S t).fracRep = ordRat ℚ B (g t) := by
  obtain ⟨⟨v, hv, _⟩, K, H⟩ := exists_isPlaceOver_prime hB, smul_gaussSum g hg
  let S := AddMonoidHom.mk' (QZ.mk <| ordRat ℚ B <| g ·) fun a b ↦ eq_iff_sub_mem.2 (by
    simpa [← map_add, ← map_sub, ← range_castAddHom, eq_comm] using
      hv.ordRat_int_of_inertia_fixed fun σ :
      Gal(Ω/ℚ) ↦ (by simp [H, cycCharMod_of_mem_inertiaGroup ·, cp.valuation_eq_one hB]; abel))
  have lt u {χ : MulChar (ZMod p) (𝓞 Ω)} {ψ} e h := ((hv.ordRat_nonneg_iff u).2 (Eq.subst (.symm e)
    (algebraMap_ringOfIntegers_mem B (gaussSum χ ψ)))).lt_of_ne' (hv.ordRat_eq_zero_iff.1.mt
    (e ▸ (mem_centrePrime.1 (by
    simpa [gaussSum, residue_eq_one_of_pow_prime_eq_one hB, -ne]
      using congr($(gaussSum_one_right h) ∈ centrePrime ..))).ne))
  have L t : (S t).fracRep = _ := (toIcoMod_eq_self _).2 (by_cases (by simp_all
    [hv.ordRat_eq_zero_iff.2, gaussSum_one_left (by simpa using @hψ 1)]) fun h ↦
    ⟨(lt _ (hg t) h).le, by simpa [*] using lt (.ofNeZero p out - g t) (by
    simpa [field, ← hg] using congr($((gaussSum_mul_gaussSum_eq_card h hψ).symm).val)) (by simpa)⟩)
  use S, .of_ker S fun t e ↦ by
    simpa [w.zmod_char_eq_one_iff, ← L, e, QZ.mk.map_zero ▸ QZ.fracRep_mk 0] using lt _ (hg t)

/-- Stickelberger: for B above p, some J : ℚ/ℤ → ℚ̄^× satisfies, if M ∣ p−1 and Mx = 0: σJ(x) =
J(cyc_M(σ)x); J(x) is a unit off p, of order `floorDiff` c x at B, of absolute value 1 in
all complex embeddings; J(x+b)/J(x) ≡ 1 above primes q ∣ p−1 if qb = 0; ∏_{b mod r}
J(x+b/r)/J(rx) is a root of unity for r ∣ M prime to c.

Known result: Stickelberger's factorisation of Gauss sums; Davenport–Hasse product relation. -/
lemma exists_jacobi_family : ∃ J : _ → _, ∀ {M} [NeZero M], p ≡ 1 [MOD M] → ∀ ⦃x⦄, M • x = 0 →
  (∀ r [NeZero r], r ∣ M → c.Coprime r → IsOfFinAddOrder (∑ b, J (x + ofZMod r b) - J (r • x))) ∧
  (∀ σ (a : ℕ), (cycCharMod Ω M σ).1 = a → galUnitsRep σ (J x) = J (a • x)) ∧ (∀ A : ClosurePlace,
  A.valuation p = 1 → A.valuation (J x).toMul.1 = 1) ∧ ordRat ℚ B (J x) = floorDiff c x ∧ (∀ τ :
  Ω →+* ℂ, ‖τ (J x).toMul.1‖ = 1) ∧ ∀ q [Fact q.Prime] A b, q • b = 0 → q ∣ p - 1 →
  A.valuation q < 1 → J (x + b) - J x ∈ principalUnits A := by
  let n := p.pred; have := of_pos hp.1.pred_pos
  have {m} [NeZero m] := (@HasEnoughRootsOfUnity.prim Ω _ m).choose_spec.toInteger_isPrimitiveRoot
  obtain ⟨hψ, ⟨χ, w⟩, cp, _, _, _, R⟩ := zmodChar_primitive_of_primitive_root p this, PSigma.mk _
    (zmodChar_primitive_of_primitive_root n (.iff_orderOf.2 (exists_mulChar_orderOf (ZMod p)
    (by aesop) this).choose_spec)), n.coprime_of_lt_prime out (p.pred_lt out) Fact.out,
    exists_rat_place_of_prime hp.1
  have := gaussSum_one_left (@hψ 1 out)
  have gn t := by_cases (by aesop) (Dvd.intro _ <| gaussSum_mul_gaussSum_eq_card (χ := χ t) · hψ)
  let G t := DiscreteUnits.ofNeZero _ (RingOfIntegers.ext.mt (ne_zero_of_dvd_ne_zero out (gn t)))
  have {A} h t : valuation A (G t).toMul.1 = 1 := (valuation_eq_one_iff ..).1
    (by_contra (h ∘ mem_centrePrime.1 ∘ (centrePrime ..).mem_of_dvd (gn t)))
  obtain ⟨⟨K, H⟩, S, hS, L⟩ := smul_gaussSum G (by tauto), stickelberger hB G (by tauto) hψ w cp
  have {x m} h d : x ∈ S.range := ((bijective_ofZMod_comp (by simp)).2 S).rec (fun _ e ↦ e ▸
    (·.of_comp (f := ofZMod _).bijective_of_finite.2.exists.1
    (exists_ofZMod (Submodule.torsionBy_le_torsionBy_of_dvd m _ d h)))) hS
  let j := c • G - G ∘ (c • ·)
  use (⇑S).extend (j - j ∘ (-·)) 0, fun hM ↦ forall₂_and.2 ((fun E ↦ ⟨?_, E⟩) fun _ h ↦ ?_)
  obtain ⟨t, ⟨⟩⟩ := this h hM.symm.dvd'
  simp_rw [← map_nsmul, hS.extend_apply]
  and_intros <;> intros; simp [j, H, (rootPowHom ..).2.1 ((map_cycCharMod_mul _ _ t).trans
    (by rw [cycCharMod_eq_iff_unitsRep.1 ‹_› (by simp_all), map_nsmul])), -nsmul_eq_mul]
  simp [*, j, valuationVia]; simp [floorDiff, map_nsmul, ← nsmul_eq_mul, ← L, j]
  obtain ⟨g, e⟩ := exists_smul_emb_eq Gal(Ω/ℚ) ‹_› (star ‹_›) (by bound)
  simp [e, -AlgEquiv.smul_def, (by simp [j, H, IsComplexConj.cycCharMod_eq_neg_one ⟨_, e⟩] :
    j (-t) = galUnitsRep g (j t))]
  obtain ⟨_, ⟨⟩⟩ := this ‹_› ‹_›
  have (t) s (_ : ‹ℕ› • s = 0) : G (t + s) - G t ∈ principalUnits ‹_› := show valuation _ _ < 1 by
    simp [*, valuationVia, (cp.symm.of_dvd_left ‹_›).valuation_eq_one]; exact mem_centrePrime (x :=
    (_ - _ : 𝓞 Ω)).1 (by simp [gaussSum, residue_eq_one_of_pow_prime_eq_one ‹_›, *,
      sum_eq_add_sum_units])
  simp_all [← map_add, ← eq_iff_sub_mem, add_comm, mul_add, mul_right_comm, j]
  rintro x _ r _ ⟨_, ⟨⟩⟩ k
  apply Units.isOfFinOrder_val.1 (isOfFinOrder_of_norm_eq_one (fun A ↦ (A.valuation_le_one
    p).eq_or_lt.rec ?_ ((fun h ↦ (h.ordRat_nonneg_iff _).1 ((h.exists_smul Gal(Ω/ℚ) (R B hB)).rec
    (by simp +contextual [← h.ordRat_smul ·, (E ..).1 _ _ zmod_eq_natCast_val, isUnit_cast_of_dvd,
    smul_comm (r * _), *, smul_comm r, sum_floorDiff k]))) ∘ R A)) ?_) <;> erw
    [toMul_sub] <;> simp +contextual [*, smul_comm]

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.Cyclotomic.Kolyvagin.ComponentBound
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHPack.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.Modulus.instFintypeResRing _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.WeilData.hasWeight_upsilonU1_pow _root_.GRHPack.WeilData.hasWeight_upsilonU1_zpow _root_.GRHPack.WeilData.upsilonU1_hasWeight _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.finite_torsionBy _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsOpenUnitsLocProd _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.isSchwartzBruhat_boxIndicator _root_.GRHPack.not_isUnit_p
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CutsOutLocus.evalForms_map _root_.GRHPack.CutsOutLocus.evalForms_smul _root_.GRHPack.IsClassFunction _root_.GRHPack.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHPack.IsPullbackVia _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.Space.idem_univ _root_.GRHPack.Space.projOn_integrated _root_.GRHPack.Space.projOn_vacElem _root_.GRHPack.Space.projOn_ϱ _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adeleOfLocal_mem_integralOff _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.below_comap _root_.GRHPack.boxIndicator_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detOn_apply _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.entryMask _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.evalPlaces_adeleOfLocal _root_.GRHPack.expU_zero _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.iwahoriDegree _root_.GRHPack.lowerMask _root_.GRHPack.mul_mem_partialCosets_iff _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.partialHecke_top_eq_zero _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.rescale_smul _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.sizeAt_mul _root_.GRHPack.sphereDensity _root_.GRHPack.star_evalPlaces _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Known result: Stickelberger annihilation and the Kolyvagin–Rubin bound for odd twisted
components. Here the value is taken at a negative integer in place of zero. For an integer X
divisible by the Stickelberger elements, 4X² kills the odd component at every prime, and for large
primes ℓ at most v_ℓ(X)+1 Galois elements detect its classes. Source: J. Coates, W. Sinnott, An
analogue of Stickelberger's theorem for the higher K-groups, Invent. Math. 24 (1974) 149-162; K.
Rubin, Euler Systems, 2000, III.4, Thm 4.6.

Known result: Kolyvagin's derivative classes of the Euler system of Gauss sums. Here they carry a
Tate twist and a Dirichlet character, and they are cocycles over the rationals that vanish at one
fixed element. The file treats ramification, the Frobenius-to-inertia relation and the link of the
bottom class with the Stickelberger element. Source: K. Rubin, Kolyvagin's system of Gauss sums,
Arithmetic Algebraic Geometry (Texel 1989), Progr. Math. 89, 1991, 309-324; with a Tate twist, G.
Banaszak, W. Gajda, Euler systems for higher K-theory of number fields, J. Number Theory 58 (1996).

This file: Kolyvagin derivative cocycles of Gauss sums: ramification and the Frobenius-to-inertia
relation. Artin reciprocity and Kummer duality relations for twisted cocycles over cyclotomic
fields. Stickelberger annihilation of odd twisted classes; Kolyvagin-Rubin bound on detecting
elements. -/

open _root_.Classical _root_.GRHPack.Finset _root_.Finset _root_.Function _root_.HasEnoughRootsOfUnity _root_.MonoidHom _root_.MulAut _root_.Multiplicative _root_.NeZero
  _root_.Pointwise _root_.GRHPack.QZ _root_.Representation _root_.Submodule _root_.GRHPack.DiscreteUnits _root_.ZMod _root_.Ideal.Quotient

variable {O : Type} [CommRing O] {B : ClosurePlace} {g : Gal(Ω/ℚ)} {u} {m a M N l n e : ℕ} [NeZero
  m] [NeZero N] [Fact l.Prime] [Algebra ℤ_[l] O] {ψ : DirichletCharacter O N}

attribute [-simp] _root_.map_smul

variable {O M : Type} [CommRing O] {N l m e q ν : ℕ} [NeZero N] [NeZero m] [Fact l.Prime]
  [Fact q.Prime] [PadicIntegerRing O l] {ψ : DirichletCharacter O N} {g τ φ : Gal(Ω/ℚ)} {B :
  ClosurePlace} [AddCommGroup M] [Module O M] {χ : _ →* Oˣ} {s z} (hz :
  z ∈ vanishingCocycles χ M s) {a : ℕ} (ha : l.Coprime a)
  (h1 : a ≡ 1 [MOD N]) (hB : B.valuation q < 1) (hφ : IsFrob B q φ) {x} (hx : x ∈ component l e ψ ν)

omit [PadicIntegerRing O l] in
lemma finite_vanishingCocycles [Finite M] (h : ∀ g : cycloGalGroup (N * l ^ n), ∀ {y : M},
  (χ g).1 • y = y) (hs : ↑(cycloGalGroup N) ∩ inertiaAbove (placesDividing ℚ l)ᶜ ⊆ s) :
  Finite (vanishingCocycles χ M s) := have := discreteTopology_bot
  let : TopologicalSpace M := ⊥; let := MulAction.compHom M χ; (selmerZ1.finite_unramified_cocycles
      (.of (charRep ..) (continuousSMul_iff_stabilizer_isOpen.2 fun _ ↦ Subgroup.isOpen_mono
      (h ⟨·, ·⟩) Fact.out).1) ((finite_natCast_mem N).union (placesDividing ℚ l).toFinite)).subset
      fun _ ⟨a, b, _⟩ ↦ ⟨⟨a.continuous, b⟩, by simp_all [inertiaAbove, Set.subset_def]; grind
      [IsPlaceOver.valuation_natCast_eq_one_iff, cycCharMod_of_mem_inertiaGroup]⟩

attribute [local simp↓] nsmul_quot_eq_zero

lemma exists_frob_notMem m [NeZero m] (U : {U : OpenSubgroup Gal(Ω/ℚ) // ¬cycloGalGroup m ≤ U}) (V :
  _ := U) : ∃ q : Nat.Primes, q ≡ 1 [MOD m] ∧ ∃ A σ, A (q : Ω) < 1 ∧ IsFrob A q σ ∧ σ ∉ U.1 ∧
  σ ∉ V.1 := (chebotarev (isOpen_ker_cycCharMod.1.sdiff (U.1.isClosed.union V.1.isClosed))
  (Set.not_subset.1 (SubgroupClass.subset_union.1 · |>.rec U.2 V.2)) (finite_natCast_mem _)).rec
  fun v ⟨hv, p, B, hB, σ, H, F, _⟩ ↦ ⟨⟨_, p⟩, (F.mem_ker_cycCharMod_iff
  (hB.valuation_natCast_eq_one_iff.2 hv)).1 H.1, B, σ, hB.valuation_q_lt_one, by aesop⟩

variable {O : Type} [CommRing O] {N l e X ν : ℕ} [NeZero N] [L :
  Fact l.Prime] [PadicIntegerRing O l] {ψ : DirichletCharacter O N} (h :
  IsStickelbergerBound N e X) (hc : cycPowDirichlet l e ψ cmConj = -1) (he : e ≠ 0) (n : ℕ) {a : ℕ}

include h hc he

/-- Assume `PadicIntegerRing` O l, e > 0, cyc^e·ψ odd and `IsStickelbergerBound` N e X. For a ≡ 1
mod N prime to l, ∑ m_a(x/M)x^eψ(x) over the units 0 ≤ x < M = Nlⁿ divides (a^{e+1} − 1)X in O/lⁿ
(m_a = `floorDiff` a). -/
lemma sum_floorDiff_dvd (t : a ≡ 1 [MOD N]) (r : l.Coprime a) :
  ((∑ x : (ZMod (N * l ^ n))ˣ, floorDiff a (ofZMod _
  x.1) * (x.1.val ^ e * ψ x.1.val) : O) : QuotSpan (l ^ n : O)) ∣ ((a ^ (e + 1) - 1) * X : O) := by
  have o y := by simpa [cycPowDirichlet, isComplexConj_cmConj.cycChar_eq_neg_one,
    isComplexConj_cmConj.cycCharMod_eq_neg_one, mul_assoc, ← map_mul] using congr($hc * -ψ (-y))
  obtain ⟨⟨w, W⟩, H, G, _⟩ := h.2 a t O ψ (by simp [← o]), show (l : QuotSpan (l ^ n : O)) ^ n = 0
    from mk_singleton_self _, one_sub_dvd_one_sub_pow (l ^ e * ψ l : QuotSpan (l ^ n : O)) n
  cases' n with n; use 0; grind
  obtain ⟨⟨x, E⟩, ⟨y, F⟩, v, e, rfl⟩ := W _ (r.pow_left n.succ), W _ (r.pow_left n),
    pow_succ' l n ▸ mul_left_comm N l _, he.pos.dest
  rw [← sum_of_injOn (s := univ.disjSum (Finset.range (N * l ^ n))) _ (((ZMod.val_injective _).comp
    Units.val_injective).sumElim (mul_right_injective₀ (ne l)) fun u y k ↦ L.1.ne_one
    (Nat.eq_one_of_dvd_coprimes (val_coe_unit_coprime u) ⟨y, k⟩ ⟨_, v⟩)).injOn (by
    simp [Set.MapsTo, val_lt]; simp [v, pos]) (fun t d k ↦ by simp [ψ.map_nonunit fun i ↦ k ⟨.inl
    (unitOfCoprime t (.mul_right ((isUnit_iff_coprime ..).1 i) (L.1.coprime_pow_of_not_dvd fun ⟨y,
    e⟩ ↦ k ⟨.inr y, by simp_all [pos]⟩))), by simpa [Nat.mod_eq_iff_lt, ne] using d⟩])
    (by tauto)] at E
  have := congr(G * ↑($E - l ^ (1 + e) * ψ l * $F))
  use w * G; simp only [floorDiff, ↓← _root_.map_neg, ofZMod_apply, fracRep_mk, mul_div,
    Nat.mod_eq_of_lt, val_lt, Int.fract_div_natCast_eq_div_natCast_mod]; norm_cast
  simp [-natCast_val, mul_left_comm a, v, Nat.mul_div_mul_left, pos, two_mul, add_mul, sub_mul] at *
  nth_rw 2 [← neg_bijective.sum_comp]
  simp [← o, ← mul_assoc, ← mul_pow, @ringChar.dvd (QuotSpan (l ^ n.succ : O)) _ (N * l ^ n.succ)
    (by simp [H]), mul_sum, mul_sub, sum_mul, mul_add] at *; ring_nf at *; grind

end GRHPack


