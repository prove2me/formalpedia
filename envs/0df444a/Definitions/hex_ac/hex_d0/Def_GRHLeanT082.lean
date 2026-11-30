-- Prove2me | Definitions.hex_ac.hex_d0.Def_GRHLeanT082
-- name    : GRHLeanT082
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T19:17:51.960122+00:00
-- url     : https://prove2.me/theorems/acd0af0f-73b8-5ef9-a798-d8f5cc3b9222
-- title:
--   Definitions bundle GRHLeanT082 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 39 declarations of that development: 8 definitions, 5 inductive types or structures, 2 instances and 24 theorems. The definitions and types are `GRHLean.HasGoodReduction`, `GRHLean.HasMultiplicativeNorm`, `GRHLean.IsAmpleType`, `GRHLean.LatticeForm.sizes`, `GRHLean.MarkedTriple`, `GRHLean.SplittingChar`, `GRHLean.WeilData`, `GRHLean.WeilData.scaleIdele`, `GRHLean.WeilData.traceOne`, `GRHLean.levelGU`, `GRHLean.taylorAtZero`, `GRHLean.taylorVia`, `GRHLean.γ`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.CM.Sigma.CurveTheta`, `Lib.ClassField.Global.AlbertBrauerHasseNoether`, `Lib.General.Geometry.SeparatingPoints`, `Lib.General.NumberTheory.UpsilonValues`, `Lib.Shimura.AbelianScheme.Specialisation`, `Lib.Shimura.GoodReduction.ThetaOrthogonality`, `Lib.Shimura.HeckeTower.GroupRingOperators`, `Lib.Shimura.IntegralModel.NeatLevel`, `Lib.Shimura.ThetaGroup.ComplexComparison`, `Lib.Shimura.Uniformisation.PeriodLattice`, `Lib.Shimura.Uniformisation.ThetaCoords`.
--
--   **Imports.** It imports the bundles `GRHLeanT062`, `GRHLeanT063`, `GRHLeanT064`, `GRHLeanT065`, `GRHLeanT066` and `GRHLeanT067` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT099`, `GRHLeanT100`, `GRHLeanT101`, `GRHLeanT102`, `GRHLeanT106`, `GRHLeanT112`, `GRHLeanT113` and `GRHLeanT116`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Group.Ideal
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.PointsPi
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Seq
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
import Mathlib.Analysis.InnerProductSpace.GramMatrix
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
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Multifunctor
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.EndoFunctor
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Control.Traversable.Equiv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.SModEq.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Trace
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
import Mathlib.MeasureTheory.Integral.Average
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
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.Petersson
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
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Defs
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
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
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
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Topology.Algebra.AsymptoticCone
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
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
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.LocallyConstant
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_59.hex_53.Def_GRHLeanT062
import Definitions.hex_46.hex_3a.Def_GRHLeanT063
import Definitions.hex_e8.hex_31.Def_GRHLeanT064
import Definitions.hex_b1.hex_96.Def_GRHLeanT065
import Definitions.hex_86.hex_24.Def_GRHLeanT066
import Definitions.hex_9c.hex_9e.Def_GRHLeanT067

section
-- module Solutions.GRHLean.Lib.CM.Sigma.CurveTheta
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

-- Elaborated asynchronously, as in the release's build: synchronously (the verifier's default)
-- a proof below fails.
set_option Elab.async true

namespace GRHLean
open GRHLean

/-! Known result: sigma and theta functions of a lattice, addition and doubling formulas, and
uniformisation. Here sigma is the odd section of a canonical factor of automorphy rather than a
product, and the origin is moved to a point of order two. Uniformisation comes from the vanishing of
modular forms of negative weight. Source: J. Silverman, The Arithmetic of Elliptic Curves, VI, and
Advanced Topics (1994), I.5; A. Weil, Elliptic Functions according to Eisenstein and Kronecker
(1976); for uniformisation, A. Sutherland, 18.783 Lecture 15 (2023), Cor. 15.12.

Part of: Main theorem of complex multiplication for elliptic curves, soft form (known result; see
Lib.CM.FormalGroup.FormalHeight).

This file: Weierstrass functions cover the cubic; sigma doubling; zeros and derivative of ℘'. Taylor
series, normalised CM lattice, theta function and coordinates at a 2-torsion origin. Generator of
the imaginary quadratic integer ring; stability under conjugation. Lattice invariants via E4, E6,
discriminant; uniformisation of elliptic curves. CM lattices correspond to scaled fractional ideals;
existence and area formula. Theta function shifted by a two-torsion point: cubic, addition,
doubling, multiplier. -/

noncomputable section

open _root_.Set _root_.Complex _root_.ComplexConjugate _root_.EisensteinSeries _root_.FractionalIdeal _root_.GRHLean.IsAppellHumbert _root_.GRHLean.QuadField
  _root_.ModularForm _root_.ModularFormClass _root_.Module _root_.NeZero _root_.NumberField _root_.GRHLean.PeriodPair _root_.PeriodPair _root_.Submodule _root_.UpperHalfPlane
  _root_.nonZeroDivisors _root_.Module.Basis

open scoped _root_.Real

variable (L) {z} (hz : z ∉ PeriodPair.lattice L) (d : ℕ)

include hz

/-- The Taylor series ∑ f⁽ⁿ⁾(0) zⁿ/n! at 0 of a function f : ℂ → ℂ, as a formal power series. -/
def taylorAtZero (f : ℂ → ℂ) := PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n.factorial

/-- The Taylor series of f at 0 with the ring homomorphism ι : ℂ → K applied to its
coefficients. -/
abbrev taylorVia {K} [Semiring K] (ι : ℂ →+* K) f := (taylorAtZero f).map ι

attribute [-simp] map_zero

namespace CMLattice

attribute [local simp] thetaShift_apply exp_add
  exp_neg exp_sub canonicalMultiplier deriv_comp_add_const fieldEq riemannForm_def sigmaSign

attribute [local grind! .] ofReal_ne_zero derivWeierstrassP_sq area_pos

attribute [-simp] hermitianForm_apply map_mul

end CMLattice
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.Global.AlbertBrauerHasseNoether
attribute [-instance] _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHLean.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeSubmoduleResFieldForall _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.G.mat_ofMat _root_.GRHLean.G.mat_sum _root_.GRHLean.Gf.atPlace_componentOn _root_.GRHLean.Gf.atPlace_star_mem_iff _root_.GRHLean.Gf.mem_supportedOn _root_.GRHLean.Gf.mem_trivialOn _root_.GRHLean.IsClassFunction _root_.GRHLean.IsScalarFrame _root_.GRHLean.Kf.map_apply _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.atPlace_atSplits _root_.GRHLean.atSplit_mem_Kf _root_.GRHLean.atSplit_mem_supportedOn _root_.GRHLean.below_comap _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.ideleAbs_det_map_toAdele _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isBiInvariant_basicDoubleCoset _root_.GRHLean.iwahoriDegree _root_.GRHLean.lowerMask _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.realVecAction_apply _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.residueOrZero_eq_zero _root_.GRHLean.sphereDensity _root_.GRHLean.star_idem_conjClosure _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.star_normNegOne_mul_self _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Global class field theory, covering Albert–Brauer–Hasse–Noether, reciprocity,
existence and norms. Only finite ideles are used, real places are handled by total positivity, and
existence is proved only for totally complex fields. Reciprocity starts from cyclotomic characters
of prime conductor, and the auxiliary character is chosen by B. H. Neumann's covering lemma. Source:
J. S. Milne, Class Field Theory (v4.03, 2020), VI 4.9, VII 4–9, VIII 4; Tate, Global class field
theory, in Cassels–Fröhlich 1967, ch. VII; H. Hasse, Die Struktur der R. Brauerschen
Algebrenklassengruppe, Math. Ann. 107 (1933) (reciprocity from the sum formula).

Analytic second inequality for norm index; primes of degree one in every coset. Global Artin map as
product of local symbols: continuity, norm compatibility, splitting of places.
Albert–Brauer–Hasse–Noether: locally trivial Brauer classes vanish; Artin symbol kills norms. -/

open _root_.NumberField _root_.NumberField.InfinitePlace _root_.AddChar _root_.GRHLean.QZChar _root_.DFunLike _root_.GRHLean.DiscreteModule _root_.GRHLean.Finset _root_.Finset Fint _root_.Function _root_.IsGalois
  _root_.Module _root_.MulSemiringAction _root_.NeZero _root_.QuotientGroup _root_.GRHLean.SUnit _root_.GRHLean.Subgroup _root_.Subgroup _root_.IsDedekindDomain.HeightOneSpectrum

variable {K L} [Field K] [Field L] [NumberField K] [NumberField L] {W : Subgroup (𝔸f K)ˣ}

/-- Let W be an open subgroup of the finite ideles containing the totally positive elements of
K, f a complex character of the quotient. The f(ϖ_v) have density 1 − m (f trivial) or −m
(otherwise), for some m ≥ 0. -/
lemma exists_hasPrimeDensity_ray_char (h : W.IsOpen) (h' : ∀ x, IsTotallyPositive x.1 →
  principalIdele (x : Kˣ) ∈ W) (f : AddChar (Additive (_ ⧸ W)) ℂ) : ∃ m : ℕ,
  HasPrimeDensity (fun v ↦ f (.ofMul ⟦locIdele v (uniformizer v)⟧)) (ite (f = 0) 1 0 - m) := by
  split; use 0; simp_all [hasPrimeDensity_const]
  let ψ := f.toMonoidHom.comp (mk' W)
  have l := le_comap_mk' W f.toMonoidHom.ker
  cases exists_mul_prod_eq_one (ψ.comp principalIdele) (fun w ↦
    ⟨⟨fun x ↦ Φ w x.1 / ‖Φ w x‖, by simp⟩, by simp [field]⟩) fun x H ↦ l (h' x fun φ ↦ not_le.1
    (H (.mk (Complex.ofRealHom.comp φ)) <| by simp [Φ, abs_of_nonpos ·, IsSelfAdjoint, ext_iff]))
  exact (IsHeckeOfType.exists_hasPrimeDensity (n := piecewise ‹_› 1 0)
    ⟨ψ.ker_toHomUnits.substr (isOpen_mono l h), by simp_all [piecewise, ext_iff]⟩ Set.finite_empty
    (‹¬_› <| by ext ⟨⟩; congrm $(·) _)).2.imp (by simp [heckeCoeff]; tauto)

/-- Second inequality: for L/K Galois, an open subgroup W of the finite ideles containing
totally positive elements and norms from L has finite index at most [L:K], and every coset
contains ϖ_v for infinitely many v of prime norm. -/
lemma second_inequality L [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (h : W.IsOpen)
    (h' : ∀ x, IsTotallyPositive x.1 → principalIdele (x : Kˣ) ∈ W) (h₁ : ∀ y,
  .map (adeleNorm K L) y ∈ W) : FiniteIndex W ∧ W.index ≤ finrank K L ∧ ∀ a, ∃ᶠ v in .cofinite,
  v.q.Prime ∧ locIdele v (uniformizer v) / a ∈ W := by
  choose _ m hm using
    And.intro (finiteIndex_idele_subgroup_of_isOpen W h h') (exists_hasPrimeDensity_ray_char h h')
  have := (hasPrimeDensity_card_degree_one L W.index).re_le_re (.sum (finrank K L) hm)
    ((eventually_unramified (mk' W)
    (by simpa)).mono fun v h _ ↦ (Set.ofPred _).eq_empty_or_nonempty.elim
    (· ▸ by simp [← mul_sum, sum_apply_eq_ite, apply_ite, mul_nonneg]) (by
    rintro ⟨w, ⟨⟩, q⟩
    specialize h (uniformizer _ / localNorm K w (uniformizer w))
    simp_all [v_localNorm (f := 1), ← adeleNorm_locIdele, index, (eq_one_iff _).2]
    grw [(Finite.card_range_le _).trans' (Set.ncard_le_ncard fun _ ↦
      (w.exists_gal_comap_eq ·.1.symm)), card_aut_eq_finrank]))
  have := (Nat.cast_pos.2 Nat.card_pos).trans_le this
  use ‹_›, ?_, fun c H ↦ ((HasPrimeDensity.sum (· (.ofMul c⁻¹)) hm).re_le_re
    (hasPrimeDensity_const 0) (H.mono ?_)).not_gt ?_ <;> simp_all [← Nat.cast_sum, ← mul_sum,
    finrank_pos, ← map_add_eq_mul, sum_apply_eq_ite, neg_add_eq_sub, eq_iff_div_mem]

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Geometry.SeparatingPoints
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic geometry (textbook or folklore).

This file: Very general point of a holomorphic family by Baire; countable residue fields.
Schematically dense complex points determine functions, morphisms and maps to projective space. -/

open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.IsLocalRing _root_.GRHLean.PointFn _root_.Algebra _root_.CategoryTheory.Algebra _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.Limits _root_.Set _root_.CategoryTheory.Over _root_.GRHLean.LineBundle
  _root_.CategoryTheory.Limits.equalizer
variable {P} [FinComplexSpace P] {U : Set P} {X R} (s :
  X ⟶ Spec R) [Countable R] [LocallyOfFiniteType s]
include s

omit s
variable {Z ι} {X Y S : Scheme} {ξ : Z → (_ ⟶ X)} {η : Z → (Spec _ ⟶ S)} [Finite ι] {v : Z → ι → ℂ}

namespace IsSeparatingFamily

variable {X G : Over S} {e : ∀ z, mk (η z) ⟶ X} (he : IsSeparatingFamily (e · |>.left)) {p : ∀ z,
  mk (η z) ⟶ G}
include he

lemma hom_ext [IsSeparated G.hom] {f g : X ⟶ G} (h : ∀ z, e z ≫ f = e z ≫ g) : f = g := have := he.1
  have := he.2.surjective _ _ (congr($(lift_ι _ <| h ·).1))
  by ext; exact ext_of_isDominant_of_isSeparated G.hom (by simp) _ congr($(condition f g).1)

end IsSeparatingFamily

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.NumberTheory.UpsilonValues
attribute [-instance] _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.fact_embFin_injective _root_.GRHLean.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHLean.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFinite𝔸f _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeSubmoduleResFieldForall _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFree𝔸f _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInfiniteFinPlace _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarStable𝔸fÔ _root_.GRHLean.instIsStdStdSpace _root_.GRHLean.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNonarchimedeanGroupUnits𝔸f _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSemilocalFieldLocProd _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isCovolOneLattice_ratAdeles _root_.GRHLean.isCovolOneLattice_ratVectors _root_.GRHLean.isDualFamily_ratAdeles _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.FinPlace.mem_comap _root_.GRHLean.G.mat_ofMat _root_.GRHLean.G.mat_sum _root_.GRHLean.IsClassFunction _root_.GRHLean.IsScalarFrame _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.firstMinimum_le_one _root_.GRHLean.Space.isUnit_J _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleExtension_algebraMap _root_.GRHLean.adeleMap_adeleMap _root_.GRHLean.adeleMap_id _root_.GRHLean.adeleMap_mem_Ohat _root_.GRHLean.adeleNorm_algebraMap _root_.GRHLean.adeleNorm_star _root_.GRHLean.adelicTent _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.below_comap _root_.GRHLean.boxIndicator_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjTranspose_map_toAdele _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.det_star _root_.GRHLean.differentIdeal_eq_top _root_.GRHLean.entryMask _root_.GRHLean.finIdeleAbs_locIdele _root_.GRHLean.finIdeleAbs_principalIdele _root_.GRHLean.ideleAbs_det_map_toAdele _root_.GRHLean.ideleAbs_nonneg_and_ne_zero _root_.GRHLean.ideleAbs_pos _root_.GRHLean.ideleAbs_star _root_.GRHLean.ideleModule_pos _root_.GRHLean.ideleModule_principal_eq_one _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isBiInvariant_basicDoubleCoset _root_.GRHLean.isUnit_stdForm _root_.GRHLean.iwahoriDegree _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_localNorm _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.psi_toAdele _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.residueOrZero_eq_zero _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.star_normNegOne_mul_self _root_.GRHLean.stdForm_conjTranspose _root_.GRHLean.stdForm_mul_self _root_.GRHLean.stdForm_one _root_.GRHLean.stdSpace_embFin _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toAdele_half_add_half _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic number theory (textbook or folklore).

Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

Part of: Algebraic Hecke characters (type A₀); extension of the quadratic character of a CM field
(known result; see Lib.ClassField.HeckeCharacter.SplittingCharExists).

This file: Splitting character and Weil data: imaginary element, self-dual idele, inert sign. Local
values of Hecke characters, evaluation of splitting character; ideals principal in integral
adeles. -/

open _root_.GRHLean.Ideal _root_.Ideal _root_.NumberField _root_.Valued _root_.GRHLean.WithZero _root_.WithZero _root_.IsDedekindDomain.HeightOneSpectrum

variable (E) [Field E] [CMType E]

/-- A splitting character: a continuous unitary character υ of the ideles of E, trivial on E^×,
with υ(x̄) = υ(x)⁻¹, and equal to ∏ x_τ/|x_τ| when x_f is a unit of Ô. -/
class SplittingChar where
  υ : HeckeChar E
  υ_unit x : x.map (.snd ..) ∈ (Ô E).units → υ.1 x = ∏ w, x.1.1 w / ‖x.1.1 w‖
  υ_star x : υ.1 (star x) = (υ.1 x)⁻¹

/-- Weil data on a stably unramified E: ȷ = −ȷ̄ in E with Im τȷ > 0 and (1 − ȷ⁻¹)/2 integral, a
finite idele α making Ô self-dual for ψ_f(ȷαᾱzu), and a splitting character υ equal to −1 at
uniformisers of places w = w̄. -/
class WeilData extends StablyUnram E, SplittingChar E where
  j : E
  star_j : star j = -j
  im_pos w : 0 < (Φ w j).im
  α : (𝔸f E)ˣ
  self_dual w : v ((j * α.1 * star ↑α) w) = .exp (multiplicity w.1 (differentIdeal ℤ _))
  isIntegral_traceOne : IsIntegral ℤ ((1 - j⁻¹) / 2)
  υ_inert w : star w = w → υ.atUnif w = -1

attribute [simp] WeilData.star_j

namespace WeilData

export _root_.GRHLean.SplittingChar (υ υ_unit υ_star)

variable [WeilData E]

/-- The idele whose component at each infinite place τ is (2π Im τȷ)^(-1/2) and whose finite
part is α. -/
@[simps! -isSimp val_fst val_snd] noncomputable def scaleIdele : (𝔸 E)ˣ := MulEquiv.prodUnits.symm
    (MulEquiv.piUnits.symm fun w ↦ .mk0 ↑(√(2 * .pi * _))⁻¹ (mod_cast by positivity [im_pos w]), α)

variable {E}

/-- The element c₀ = (1 − ȷ⁻¹)/2 of E, ȷ from the Weil data; it is an algebraic integer with c₀
+ c̄₀ = 1. -/
def traceOne : E := (1 - j⁻¹) / 2

@[grind .] lemma j_ne_zero : (j : E) ≠ 0 := by cases ‹_›; aesop

attribute [-simp] multiplicity_eq_one_of_not_finiteMultiplicity

attribute [local simp] mem_span_singleton dvd_def locFullIdele

end WeilData

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.AbelianScheme.Specialisation
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic geometry (textbook or folklore).

Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion (known
result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Geometric points in locally closed sets; homogeneity and dimension of group schemes.
Properties at geometric specialisations; flat maps are injective on stalks. -/

open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry.Scheme _root_.CategoryTheory.Over _root_.CategoryTheory.Limits.pullback _root_.Pullback _root_.AlgebraicGeometry.Scheme.Pullback _root_.Set
variable {k X} [Field k] [IsAlgClosed k] (s : X ⟶ Spec ⟨k⟩) [l : LocallyOfFiniteType s]

/-- Let f : A → S be smooth and η_i dense complex points of S. If every complex point of A over
some η_i is one of the points ξ_z, then the ξ_z are dense in A. -/
lemma IsDenseFamily.of_fibres {A S κ Z η} (d : @IsDenseFamily κ S η) f [s : @Smooth A S f] {ξ : Z →
  _} (h : ∀ i y, y ≫ f =
  η i → ∃ z, ξ z = y) : IsDenseFamily ξ := (d.preimage f.isOpenMap).induction (fun x ⟨i, e⟩ ↦
  mem_closure_iff.2 fun U u m ↦ (exists_point_over (Opens.ι ⟨U, u⟩ ≫ f) (by tauto)).elim
  fun y e ↦ (h i (y ≫ Opens.ι _) e).elim fun z e ↦ ⟨_, (y _).2, z, congr($e _)⟩) (by simp)

open _root_.RingHom.FaithfullyFlat _root_.AlgebraicGeometry.Flat

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.GoodReduction.ThetaOrthogonality
attribute [-instance] _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instDiscreteTopologyDiscreteUnits _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFinite𝔸f _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFree𝔸f _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instGermClassAnalyticAtComplex _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.DiscreteUnits.val_ofBase _root_.GRHLean.IsClassFunction _root_.GRHLean.IsPullbackVia _root_.GRHLean.QZChar.abelianLift_mk _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.rescale_smul _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Good reduction of unitary PEL abelian varieties, in analytic form (no toric
degeneration) (known result; see Lib.Shimura.GoodReduction.ArcReduction).

This file: Valuations of theta values at torsion points, sup norm, boundedness, peak-shifting
defects. Orthogonality of translates of theta functions; stable integral lattices are
proportional. -/

open _root_.Complex _root_.Filter _root_.Module _root_.NNReal _root_.QuotientAddGroup _root_.Set _root_.Submodule _root_.GRHLean.thetaSpace _root_.ZSpan

variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} {v : Valuation ℂ ℝ≥0} {B B' :
  LatticeForm L} (B : LatticeForm L)

/-- (L, B, χ) is an Appell–Humbert datum with positive Riemann form, and χ has finite order on
L: χⁿ = 1 there for some n ≠ 0. -/
structure IsAmpleType (χ) extends isAppellHumbert : IsAppellHumbert B χ, isPosRiemann :
  IsPosRiemann B where finite_order : ∃ n ≠ 0, ∀ l ∈ L, χ l ^ n = 1

variable (v)

/-- The sizes of degree B: the functions `LatticeForm.sizeAt` of theta functions f for B and some
multiplier χ satisfying `IsAmpleType`. -/
inductive LatticeForm.sizes : Set (torsionPoints L → ℝ≥0) | of_mem_thetaSpace {χ f} :
  IsAmpleType B χ → f ∈ B.thetaSpace χ → sizes (B.sizeAt v f)

/-- Good reduction of V/L at v: for all polarisations B, C and twisted theta functions f, g of these
degrees, the sup norm of fg is the product of the norms. -/
def HasMultiplicativeNorm L := ∀ ⦃B C : @LatticeForm V _ L⦄ ⦃φ ψ⦄, φ ∈ B.sizes v → ψ ∈ C.sizes v →
  iSup (φ * ψ) = iSup φ * iSup ψ

/-- The conditions of `IsAmpleType`, with NL^∨ ⊆ L for some natural N with v(N) = 1, r > 1 with
v(r) = 1, and multiplicative sup norm (`HasMultiplicativeNorm`). -/
structure HasGoodReduction (χ) (v : Valuation ℂ ℝ≥0) (r : ℕ) extends IsAmpleType B χ where
  dual_torsion : ∃ N : ℕ, v N = 1 ∧ ∀ a ∈ B.dualLattice, N • a ∈ L
  val_eq_one : v r = 1
  one_lt : 1 < r
  hasMultiplicativeNorm : HasMultiplicativeNorm v L

variable {v : Valuation ℂ ℝ≥0} {B B' : LatticeForm L} {χ : V → ℂ} {g : V → ℂ}
  {φ : SubmoduleElem (torsionPoints L) → NNReal} {ψ : SubmoduleElem (torsionPoints L) → NNReal}
  {C : NNReal} {n : ℕ} {f : V → ℂ} {x y w : torsionPoints L}

lemma sizeAt_pow : (n • B).sizeAt v (f ^ n) = B.sizeAt v f ^ n := by ext; simp [LatticeForm.sizeAt]

lemma valuation_eq_one_of_pow_eq_one {ζ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
  v ζ = 1 := by simpa [hn] using congr(v $h)

lemma IsAppellHumbert.valuation_exp_riemannForm (hB : IsAppellHumbert B χ) : ∀ a b :
  torsionPoints L, v (exp (Real.pi * I * B.riemannForm a b)) = 1
  | ⟨_, _, _, h⟩, ⟨_, _, _, k⟩ =>
    valuation_eq_one_of_pow_eq_one (by aesop) (hB.exp_riemannForm_pow_eq_one h k)

lemma IsAppellHumbert.sizeAt_thetaShift (hB : IsAppellHumbert B χ) (w x : torsionPoints L) :
    B.sizeAt v (B.thetaShift w f) x = B.sizeAt v f (x + w) := by simp [LatticeForm.sizeAt,
  hB.thetaShift_thetaShift, hB.valuation_exp_riemannForm]

lemma factorsThrough_mkQ_of_mem_sizes : φ ∈ B.sizes v → Function.FactorsThrough φ (L.mkQ ·)
  | ⟨⟨A, _, n, o, c⟩, T⟩, x, y, h => add_sub_cancel y x ▸ A.sizeAt_thetaShift .. ▸ by
    simp [thetaShift_of_mem T, valuation_eq_one_of_pow_eq_one o, c, LatticeForm.sizeAt,
      SModEq.sub_mem.1 h]

variable [IsFullRankLattice L]

lemma finite_range_nsmul_torsion {α} {p : torsionPoints L → α} (hn : n ≠ 0) (h : p.FactorsThrough
  (L.mkQ ·)) : (range fun x : L.comap (n • (torsionPoints L).subtype) ↦ p x).Finite := .subset
  (.image _ (finite_of_fg_torsion (L.map (L.mkQ ∘ₗ ((n⁻¹ : ℂ) • 1))) fun ⟨_, l, k, rfl⟩ ↦
  ⟨⟨n, by simpa⟩, by simpa [← Quotient.mk_smul, ← smul_assoc, *]⟩)) (range_subset_iff.2
  (⟨_, ⟨_, ·.2, by simp [← Nat.cast_smul_eq_nsmul ℂ, *]⟩, h.extend_apply (p ∘ 0) _⟩))

/-- For a full lattice L in a finite-dimensional complex space V and an ℝ≥0-valued valuation v
on ℂ, every size φ of degree B is bounded above on the torsion points of V/L. -/
lemma bddAbove_of_mem_sizes : φ ∈ B.sizes v → BddAbove (range φ) :=
  fun (.of_mem_thetaSpace (f := g) G@⟨A, s, n, _⟩ T@⟨_, _⟩) ↦ by
  obtain ⟨Q, _⟩ := A.nsmul (4 * n), s.nsmul (by lia : 4 * n ≠ 0)
  obtain ⟨⟨N, p, k⟩, t, ht, c, H⟩ := Q.exists_nsmul_mem_of_mem_dualLattice,
    (mem_span_image_iff_exists_fun ℂ).1 ((eq_or_ne g 0).elim (by simp_all) fun h ↦
    Q.thetaSpace_le_of_thetaShift_mem ⟨by fun_prop, by
    simp_all [mul_pow, pow_mul', ofNat_smul_eq_nsmul, nsmul_mem, ← exp_nsmul]; grind⟩
    (pow_ne_zero n ((MulAction.surjective₀
    (two_ne_zero' ℂ)).injective_comp_right.ne h)) _ (image_subset_iff.1 subset_span) (pow T _))
  use 1 ⊔ iSup (v ∘ c), fun _ ⟨⟨x, m, q, o⟩, j⟩ ↦ j ▸ (fun b ↦ (b ⟨_, by
    simp [*, mul_smul, nsmul_mem]⟩).trans (le_max_iff.2 ((le_or_gt ..).imp_right fun h ↦
    (mul_le_mul_iff_right₀ (pow_pos h.pos n)).1 ((pow_le_pow_right₀ h.le (by omega : n < 4 * n)
    ).trans ((iSup_pow ..).trans_le (ciSup_le' fun z ↦ (sizeAt_pow.ge _).trans ?_))))))
    (le_ciSup (finite_range_nsmul_torsion (mul_ne_zero p q) (factorsThrough_mkQ_of_mem_sizes ⟨G,
    T⟩)).bddAbove)
  grw [← H, LatticeForm.sizeAt, map_sum, Finset.sum_apply, v.map_sum_le fun i _ ↦
    (fun K ↦ ?_) (k _ (ht i.2))]
  grw [← map_smul, ← LatticeForm.sizeAt, Q.sizeAt_thetaShift ⟨_, N, p, K⟩, ← Finite.le_ciSup _ i,
    ← b (2 • (z + ⟨⟨_, N, p, K⟩, by simp [mul_nsmul, nsmul_mem K]⟩))]
  simp [LatticeForm.sizeAt, thetaShift, ↓two_smul, mul_pow, ← map_pow, ← exp_nsmul]; ring; rfl

variable {B : LatticeForm L} {χ : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B]

/-- Let B be positive, a_s (s ∈ T finite) dual lattice points that each dual translation
permutes modulo L, and h = ⌊√[L^∨ : L]⌋. Theta functions f, g satisfy h·Σ_s
(U_{−a_s}g)(z)·(U_{a_s}f)(w) = |T|·f(z)g(w), with U = `RealComplexForm.thetaShift`.

Known result: Schur orthogonality for the theta group of a polarised complex torus. -/
lemma IsAppellHumbert.sum_shift_mul_shift T [Fintype T] (a : T → B.dualLattice) (ha : ∀ t, ∃ e :
  T ≃ T, ∀ s, (t + a s - a (e s)).1 ∈ L) (f g : B.thetaSpace χ) z w :
  (L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup).sqrt * ∑ s, B.thetaShift
  (-a s) g z * B.thetaShift (a s) f w = Fintype.card T * f.1 z * g.1 w := by
  have i s := by simpa using (hB.thetaShift_thetaShift (-s) s (f := ·))
  obtain ⟨⟨-, r, p⟩, c, E⟩ := hB.finrank_sq_eq_relIndex,
    schur_lemma (Q := ∑ s, (LinearMap.domRestrict (LinearMap.proj z ∘ₗ B.thetaShift (-a s))
    _).smulRight (thetaShiftEnd (a s) f)) fun t ↦ LinearMap.ext fun x ↦ (ha t).elim fun e j ↦ by
    simpa [Subtype.ext_iff] using Fintype.sum_equiv e _ _ fun s ↦
      i (-a s) x ▸ by simp [hB.thetaShift_thetaShift t, thetaShift_mem_of_dual, smul_smul, mul_comm,
      (by simpa using hB.thetaShift_add_mem (f := ·) · (a (e s)) (j s)), *]
  rcases finite_of_finrank_pos p, congr(($E g).1 w), congr(LinearMap.trace _ _ $E)
  simp_all [← r, -E, field]

/-- Let B be positive, N·L^∨ ⊂ L with N and all c(a)c(−a) units of the valuation ring O. For
finite non-zero theta families f_i, g_k and some γ ≠ 0, an O-module stable under the c(a)U_a
(a ∈ L^∨) contains all g_k iff all γf_i. -/
lemma IsAppellHumbert.exists_proportional_orbit_lattice {O} [CommRing O] [IsDomain O]
  [ValuationRing O] [Algebra O ℂ] [IsFractionRing O ℂ] {ι κ : Type} [Finite ι] [Finite κ] (f : ι →
  B.thetaSpace χ) (g : κ → B.thetaSpace χ) i k (c : V → ℂ) {N : ℕ} (n : IsUnit (N : O)) (t :
  ∀ a ∈ B.dualLattice, N • a ∈ L) (f0 : f i ≠ 0) (g0 : g k ≠ 0) (hc : ∀ a ∈ B.dualLattice, ∃ e : Oˣ,
  algebraMap O ℂ e = c a * c (-a)) : ∃ γ ≠ (0 : ℂ), ∀ M : Submodule O _, (∀ a ∈ B.dualLattice,
  ∀ x ∈ M, c a • B.thetaShift a x ∈ M) → ((∀ k, (g k).1 ∈ M) ↔ ∀ i, γ • (f i).1 ∈ M) := by
  let H := (L.submoduleOf B.dualLattice).toAddSubgroup
  obtain ⟨⟨z, j⟩⟩ := Function.ne_iff.1 (Subtype.ext.mt f0),
    H.fintypeOfIndexNeZero (by nlinarith! [hB.finrank_sq_eq_relIndex])
  let A (s : _ ⧸ H) := c (-s.out) • hB.thetaShiftEnd (-s.out)
  have P {ι k} [Finite ι] {g : ι → _} (h : g k ≠ 0) := let u (p : ι × _) := (A p.2 (g p.1)).1 z
    (@Finite.exists_max _ _ _ ⟨k, 0⟩ _ (ValuationRing.valuation O ℂ <| u ·)).imp fun a v ↦
    have o (M : Submodule O _) (x : thetaSpace ..) (s : ∀ r : _ ⧸ H, _ → c r.out • B.thetaShift
      r.out (u a • x) ∈ M) j : x.1 z • (g j).1 ∈ M := (M.smul_mem_iff_of_isUnit (isUnit_of_dvd_unit
      (card_dvd_exponent_nsmul_rank' (_ ⧸ H) (Quot.ind ((eq_zero_iff _).2 <| t _ ·.2))).natCast
      (by simp [n.pow]))).1 (Eq.subst (by
      ext; simp [← mul_assoc, A, u, @Algebra.smul_def O,
      ← sum_shift_mul_shift (_ ⧸ H) (·.out) (⟨.addLeft ·, fun _ ↦ eq_iff_sub_mem (N :=
      H).1 (by simp)⟩)]; congr!; grind [algebraMap.coe_eq_zero_iff, Units.ne_zero])
      (nsmul_mem (M.sum_smul_mem (fun r ↦ (hc _ r.out.2).choose⁻¹ * (v (j, r)).choose) s) _))
    And.intro (mt (fun _ : u a = 0 ↦ o ⊥ (f i) (by simp_all) k) (by simp_all)) o
  obtain ⟨⟨a, q, Q⟩, b, p, P⟩ := P f0, P g0
  exact ⟨_, by simpa using ⟨q, p⟩, fun M s ↦ ⟨fun h ↦ Q M _ ((smul_inv_smul₀ q _).substr
    (by bound)), fun h ↦ by simpa [*, inv_mul_eq_div] using P M _ ((smul_inv_smul₀ p (A _
    ((_ : ℂ) • _))).substr fun r _ ↦ s _ r.out.2 _ (s _ (-a.2.out).2 _ (h a.1)))⟩⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.HeckeTower.GroupRingOperators
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hecke algebra of a pair and its action by correspondences on the base of a tower (known
result; see Lib.Shimura.HeckeTower.WildType).

This file: spans in the group ring k[G]; elements sending K-fixed vectors to eigenvectors. -/

noncomputable section

open _root_.MonoidAlgebra _root_.Submodule _root_.MonoidAlgebra.Submodule _root_.QuotientGroup _root_.Representation


variable {G} (k) [Group G] [CommRing k] (K : Subgroup G)

variable {k} {a b W} [AddCommGroup W] [Module k W]

variable {K} {D D' D'' : Set G} (h : a ∈ spanOn k D)

include h

lemma spanOn.mul (h' : b ∈ spanOn k D') (H : ∀ g ∈ D, ∀ g' ∈ D', g * g' ∈ D'') : a * b ∈ spanOn k
  D'' := span_mono (by rintro _ ⟨⟩; grind) ((span_mul_span ..).le (mul_mem_mul h h'))
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.IntegralModel.NeatLevel
attribute [-instance] _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStdStdSpace _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Integral Kuga–Sato models for GU(1,n−1) with level covers and congruence relation
(known result; see Lib.Shimura.IntegralModel.ModelExistence).

Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number (known
result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Marked triples, orbital counts, local embeddings, Hecke operators at split places, local
terms. Frames determine forms, automorphisms are similitudes, levels of large norm are neat. -/

noncomputable section

open _root_.NumberField _root_.Cardinal _root_.Polynomial _root_.Classical _root_.Module _root_.Matrix.GeneralLinearGroup _root_.Prod _root_.MulAction

variable {E : Type}
  [Field.{0} E]
  [CMBase E]
  {n : Type}
  [Fintype.{0} n]
  {d₀ : ℕ}
  (t : E →+* ℂ)
  (K : Subgroup (GL n (𝔸f E)))
  (ε : Prop)
  (y : GL n E)
  {ν : ℕ}
  (α : Fin ν → 𝓞 E)
  (P : E[X])
  (μ : ℂ)
  (k : Type _)
  [CommRing k]
  (𝔑 : 𝓞 E)

section

variable {E : Type}
  [Field.{0} E]
  [NumberField E]
  [IsCMField E]
  {n : Type}
  [Fintype.{0} n]
  (K : Subgroup (GL n (𝔸f E)))
  (y : GL n E)

/-- Triples (xK, y, z) of a coset of K in GL_n of the finite adeles, an element y of GL_n(E) and
an element z of a type Z, by default ℂ. -/
def MarkedTriple (Z := ℂ) := (_ ⧸ K) × GL n E × Z

instance instMulActionGeneralLinearGroupMarkedTriple {Z} : MulAction (GL n E) (MarkedTriple K Z) := @mulAction _ _ _ _ (.compHom _ toFinGL)
  (@mulAction _ _ _ _ (.compHom _ MulAut.conj) (ofEndHom 1))

/-- For y in GL_n(E) and x in GL_n of the finite adeles of E, the element x⁻¹y⁻¹x of that adelic
group, with y embedded diagonally. -/
abbrev γ x := x⁻¹ * toFinGL y⁻¹ * x

end

variable (n)

section

variable {E : Type}
  [Field.{0} E]
  [NumberField E]
  [IsCMField E]
  (n : Type)
  [Fintype.{0} n]
  {d₀ : ℕ}
  (k : Type _)
  [CommRing k]
  (𝔑 : 𝓞 E)

/-- The principal level K(𝔑): the similitudes in GL_n(Ô) that are congruent to 1 modulo 𝔑Ô. -/
def levelGU := GU E n ⊓ congruenceGL (Ô E ∙ algebraMap _ _ 𝔑) id

end

open _root_.Fintype _root_.GRHLean.Matrix _root_.Matrix _root_.Multiset _root_.GRHLean.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.ComplexOrder _root_.AddMonoidHom _root_.Rat _root_.RingHom _root_.Algebra _root_.Ideal.Algebra

attribute [local simp] map_smul' IsIntegrallyClosed.isIntegral_iff mul_smul trace_mul_cycle

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.Uniformisation.PeriodLattice
attribute [-instance] _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceQuotientAddSubgroupToAddSubgroupInt_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFinite𝔸f _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFree𝔸f _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instGermClassAnalyticAtComplex _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStdStdSpace _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNonarchimedeanGroupUnits𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.DiscreteUnits.val_ofBase _root_.GRHLean.G.mat_ofMat _root_.GRHLean.IsClassFunction _root_.GRHLean.IsPullbackVia _root_.GRHLean.Kf.map_apply _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QZChar.abelianLift_mk _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.firstMinimum_le_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleExtension_algebraMap _root_.GRHLean.adeleNorm_algebraMap _root_.GRHLean.adeleNorm_star _root_.GRHLean.adelicTent _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.expU_zero _root_.GRHLean.hermitianForm_apply _root_.GRHLean.ideleModule_pos _root_.GRHLean.ideleModule_principal_eq_one _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.rescale_smul _root_.GRHLean.simClassOf_endOnSub_comap _root_.GRHLean.sizeAt_mul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Adelic frames give full lattices in (E⊗R)^n; density and compatibility lemmas. -/

open _root_.NumberField _root_.GRHLean.Matrix _root_.Matrix _root_.Function _root_.Submodule _root_.GRHLean.Set _root_.Set _root_.NumberField.Set


attribute [local simp] frameTorsionClass frameCoords LinearMap.compLeft comp_def RingHom.map_mulVec

variable {E n : Type} [Field E] [CMType E] [Fintype n] {g g' : GL n (𝔸f E)} {V : Type}
  {S : AddSubgroup (AdelicTorsion E n)} {A : Matrix n n E} {y : n → E} [FinComplexSpace V]
  {Q : RealVectors E n ≃L[ℝ] V}

instance instIsZLatticeRealClassLattice [DiscreteTopology (classLattice g S Q)] : IsZLattice ℝ (classLattice g S Q) :=
  ⟨eq_top_iff'.2 ((reindex_equiv Q).1.2 (isClosed_property denseRange_toRealVectors (comap ..
  ).closed_of_finiteDimensional fun y ↦ (exists_nsmul_adelicTorsion_eq_zero
  (frameTorsionClass g y)).elim fun m _ ↦ (smul_mem_iff (s := (m : ℝ)) _ (by aesop)).1
  (subset_span ⟨m • y, mod_cast by simp_all [-nsmul_eq_mul, -frameTorsionClass]⟩)))⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.Uniformisation.ThetaCoords
attribute [-instance] _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Rigid objects: theta coordinates span sections; theta law over local rings.
Multiplication by nonzero a is an isogeny; counting torsion points over C. Line bundles with theta
coordinates: pull-back, product, translation, uniqueness in Appell-Humbert. -/

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {R : Type} [CommRing R]

open _root_.GRHLean.Nat _root_.Nat _root_.GRHLean.AddSubgroup _root_.AddSubgroup _root_.AlgebraicGeometry _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.FractionalIdeal _root_.GRHLean.LinearMap _root_.LinearMap _root_.NumberField
  _root_.Submodule _root_.CategoryTheory.MonoidalCategory _root_.Complex _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.LineBundle

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {R : CommRingCat}
  {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} (y : ThetaObject X (Spec R)) [IsLocalRing R]

variable {O : Type} [CommRing O] [ValuativeArc O]
  {X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of O))} {ι κ V V' : Type}
  [FinComplexSpace V] [FinComplexSpace V'] {L : Submodule ℤ V} {B : LatticeForm L}
  {B' : LatticeForm L} {χ : V → ℂ} {χ' : V → ℂ} {θ : V → ι → ℂ} {θ' : V → κ → ℂ}
  {S : AlgebraicGeometry.Scheme} {e : V → (AlgebraicGeometry.Spec (CommRingCat.of ℂ) ⟶ S)}
  {N : LineBundle S ι} {M : LineBundle S κ} [AddObj X] (u : Uniformisation (O := O) X V)
  (h : @HasThetaCoords S ι V _ L e N B χ θ) (h' : HasThetaCoords (ι := κ) L e M B' χ' θ')

attribute [local simp, local grind] ofLinearComb IsHomogCoords atGeneric IsSection IsFrame

lemma Uniformisation.atGeneric_add a z : atGeneric u.expMap (z + a) =
  atGeneric u.expMap z ≫ (translation (u.expMap a)).1 := by simp [← Over.comp_left]

namespace HasThetaCoords

include h

lemma pull {S' L' e' f} F (he : ∀ z, e (F z) = e' z ≫ f) (hF : ∀ l ∈ L', F l ∈ L := by aesop) :
    @HasThetaCoords S' _ V' _ L' e' (N.pull f) (B.pullForm F) (χ ∘ F) (θ ∘ F) :=
  ⟨h.1.pull f, h.rec (by simp_all [isAppellHumbert_iff, riemannForm]),
  (h.3 · |>.imp (by fun_prop) (by aesop)), (he · ▸ h.4 _ :)⟩

/-- If θ gives theta coordinates of type (B, χ) for N along e, then the monomials of degree m in
θ give theta coordinates of type (mB, χ^m) for the m-th power of N. -/
lemma pow m : HasThetaCoords L e (N.pow m) (m • B) (χ ^ m) fun z i ↦ ∏ a, θ z (i a) := by
  obtain ⟨⟨⟩, ⟨⟩⟩ := forall_and.1 h.3, h
  constructor <;> simp_all [IsLinearSystem.pi, IsAppellHumbert.nsmul, thetaSpace, mul_pow,
    landsIn_iInf, LineBundle.pow, prod_eq_zero_iff, ← exp_nsmul, mul_div]; fun_prop

lemma pull_translate {f a} (he : ∀ z, e (z + a) = e z ≫ f) : HasThetaCoords L e (N.pull f) B
  (fun l ↦ χ l * B.riemannPhase l a) fun z i ↦ B.thetaShift a (θ · i) z := ⟨h.1.pull f,
  h.2.shift a, by simp [↓h.2.thetaShift_mem, h.3], (he · ▸ h.4 _ |>.smul (by simp))⟩

include h'

lemma mul : HasThetaCoords L e (N.mul M) (B + B') (χ * χ') fun z p ↦ θ z p.1 * θ' z p.2 := ⟨h.1.mul
  h'.1, h.2.add h'.2, fun _ ↦ thetaSpace.mul (h.3 _) (h'.3 _), fun _ ↦ (h.4 _).mul (h'.4 _)⟩

/-- Let e be holomorphic, and let θ, θ' be theta coordinates along e of N, M, of types (B, χ),
(B', χ') for L. A section w of N ⊗ M⁻¹, L-periodic along e, pulls back to Gθ'_a/θ_i where
θ_iθ'_a ≠ 0, for a theta function G of type (B − B', χ/χ'). -/
lemma exists_theta_of_isSection {w} (hw : (N.mul M.inv).IsSection w) (he : ∀ z,
  HolomorphicAt e z) (hL : ∀ᵉ (l ∈ L) (z) (i), w i
  _ (e (z + l)) = w i _ (e z) := by grind [atGeneric]) : ∃ G ∈ (B + -B').thetaSpace (χ * χ'⁻¹), ∀ i
  a z, θ z i ≠ 0 → θ' z a ≠ 0 → w (i, a) _ (e z) = G z * θ' z a / θ z i := by
  choose p hp using (exists_landsIn _ <| e ·)
  use! fun z ↦ w (p z) _ (e z) * θ z (p z).1 / θ' z (p z).2, fun z ↦ (he z (hw.1 _)
    (hp z)).elim fun a b ↦ ((b.differentiableAt.mul ((h.3 (p z).1).1 z)).mul (((h'.3 (p z).2).1
    z).inv ?_)).congr_of_eventuallyEq (a.mono ?_) <;> cases_type* HasThetaCoords <;>
    simp [thetaSpace, add_div, exp_add, exp_neg, neg_div, field] at * <;> grind

/-- Let N, M have theta coordinates θ, θ' of types (B, χ), (B', χ') for a full lattice L along a
holomorphic L-periodic e, and w trivialise N ⊗ M⁻¹. Then Riemann forms agree, χ = χ' on L,
and w_{ia}(e z) = c·exp((B(z,z) − B'(z,z))/2)·θ'_a(z)/θ_i(z) where both are non-zero, c
constant. -/
lemma riemannForm_eq_of_isFrame [IsFullRankLattice L] {w} (r : (N.mul M.inv).IsFrame w) (o : ∀ z,
  HolomorphicAt e z := by intro; apply (Uniformisation.immersive ..).1) (k : ∀ l ∈ L, ∀ z,
  e (z + l) = e z := by grind [atGeneric]) : B.riemannForm = B'.riemannForm ∧ (∀ l ∈ L, χ l =
  χ' l) ∧ ∃ c, ∀ i a z, θ z i ≠ 0 → θ' z a ≠ 0 → w (i, a) _ (e z) = c * exp ((B z z - B' z z) / 2) *
  θ' z a / θ z i := (h.exists_theta_of_isSection h' r.1 o).elim fun G H ↦ .imp_right
  (.imp_right (⟨G 0, ·⟩)) (by grind [by simpa using ((h.2.add h'.2.neg).eq_exp_of_ne_zero H.1 fun z
  ↦ by grind [(N.mul M.inv).exists_landsIn (e z), HasThetaCoords, landsIn_inf, mul_opens, inv_opens,
  isUnit_iff_ne_zero])])
end HasThetaCoords

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.ThetaGroup.ComplexComparison
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFinite𝔸f _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.wittAction
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Theta group of an ample line bundle: span of sections, K(L), symmetric theta structures
(known result; see Lib.Shimura.ThetaGroup.RigidFibres).

Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number (known
result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Sections over a valuation ring as theta functions; lifted translations, commutators,
orbit lattices. -/


open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Over _root_.GRHLean.ValuativeArc _root_.Function _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant
variable {V ι κ : Type} [FinComplexSpace V] {O} [CommRing O] [ValuativeArc O] {A : Over (Spec ⟨O⟩)}

/-- Let A be a smooth proper scheme over a valuation ring O with fraction field ℂ, and s a family
exhausting its sections. Then A is reduced and the complex points of the s(z) are dense in A. -/
lemma isSeparatingFamily_atGeneric [Smooth A.hom] [IsProper A.hom] {Z s} (h : @Surjective Z (_ ⟶ A)
  s) : IsSeparatingFamily (atGeneric s) := ⟨isReduced (Limits.pullback.fst A.3 genericPt),
  .of_fibres (eq_const_of_subsingleton ‹ValuativeArc O›.genericPt _ ▸ genericPt.denseRange) _ fun _
  y _ ↦ (bijective_restrict_genericPt.2.comp h (homMk y)).rec (⟨·, congr($(·).1)⟩)⟩

lemma HasThetaCoords.holomorphicAt [Finite κ] {Λ s L B χ θ} (h :
  @HasThetaCoords _ κ V _ Λ (atGeneric s) L B χ θ)
  (hL : L.IsProjEmbedding A.hom) z : HolomorphicAt (atGeneric s) z := .of_isHomogCoords hL
  (analyticAt_of_eventually_differentiable <| .of_forall <| h.3 · |>.1) (.of_forall h.4)

end GRHLean
end


