-- Prove2me | Definitions.hex_22.hex_6b.Def_GRHLeanT363
-- name    : GRHLeanT363
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-29T01:07:49.356259+00:00
-- url     : https://prove2.me/theorems/226b669b-f8f3-5fad-95f7-ae226beb8bf9
-- title:
--   Definitions bundle GRHLeanT363 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 11 declarations of that development: 5 definitions, 1 instance and 5 theorems. The definitions and types are `GRHLean.BaseLevel.localOps`, `GRHLean.BaseLevel.reindexAux`, `GRHLean.Data.EdgeTuple`, `GRHLean.Data.GridDatum`, `GRHLean.Data.GridForm`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.LocalGL.TaylorWiles.AuxPlaceOperators`, `Lib.SiegelWeil.Formula.SiegelWeilFormula`, `Lib.SiegelWeil.RallisInner.SharpData`, `Lib.Weil.CompactLift.RallisFormula`, `New.Exchange.GridMove`, `New.Seesaw.PairTensorData`.
--
--   **Imports.** It imports the bundles `GRHLeanT352`, `GRHLeanT353` and `GRHLeanT354` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT367`, `GRHLeanT368` and `GRHLeanT370`; the statements `GRHLean.BaseLevel.exists_localOps_aeval_hecke` and `GRHLean.BaseLevel.weightedSum_ext`; the proofs of `GRHLean.BaseLevel.exists_localOps_aeval_hecke`, `GRHLean.BaseLevel.weightedSum_ext`, `GRHLean.Data.auxLift_injective_and_hasSum_inner`, `GRHLean.LValueData.inner_trivialLift_self_eq_L`, `GRHLean.carrierForm_ne_zero` and `GRHLean.reproducing_formula_modKernel`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Matrix
import Mathlib.Algebra.Algebra.Subalgebra.Unitization
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Under.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Subring
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ExactSequence
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Group.Ideal
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Monoid.Unbundled.Units
import Mathlib.Algebra.Order.PUnit
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Cone
import Mathlib.Algebra.Order.Ring.Opposite
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.Algebra.Regular.Pi
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Semireal.Defs
import Mathlib.Algebra.Ring.Subring.IntPolynomial
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.PointsPi
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.RCLike.Inner
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Functor.Functorial
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Final.Type
import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Indization.LocallySmall
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.SingleObj
import Mathlib.CategoryTheory.Limits.Types.Multicoequalizer
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Multifunctor
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Preadditive.EndoFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.CategoryTheory.Subfunctor.Equalizer
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.CategoryTheory.Subfunctor.Subobject
import Mathlib.CategoryTheory.Subobject.Types
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.WithTerminal.Lemmas
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Control.Traversable.Equiv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.FP.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Notation
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Intervals
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Num.Lemmas
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsPerfectClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.MonoidLocalization.Finite
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FixedSubmodule
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PID
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.SModEq.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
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
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Duality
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
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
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
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.AddChar
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Grade
import Mathlib.Order.SetNotation
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Maschke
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
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.Artinian.Instances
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
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Fintype
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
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
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.LocalSubring
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Pullback
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Pi
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.GaussNorm
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Perfection
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.Spectrum.Prime.IsOpenComapC
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Teichmuller
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Topology.Algebra.Algebra.Rat
import Mathlib.Topology.Algebra.AsymptoticCone
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.CompactOpen
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.ProperConstSMul
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.LocallyConstant
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Germ
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.VectorBundle.Basic
import Definitions.hex_7c.hex_39.Def_GRHLeanT352
import Definitions.hex_8d.hex_0f.Def_GRHLeanT353
import Definitions.hex_a5.hex_5a.Def_GRHLeanT354

section
-- module Solutions.GRHLean.Lib.SiegelWeil.Formula.SiegelWeilFormula
attribute [-instance] _root_.GRHLean.BaseLevel.instFiniteDimensionalComplexSubmoduleElemForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntFormsFormsOfLevel _root_.GRHLean.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHLean.Data.instFiniteComplexSubmoduleElemFormERowIndexTypeKernelParamWPrincipalForms _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.Filling.instSigmaFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁OrbitMeasureVolume _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Grading.instIsClosedGCoeSubgroupRg _root_.GRHLean.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHLean.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHLean.Grading.isFiniteMeasure_besselMeasure _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHLean.LValueData.a_hasWeight _root_.GRHLean.LValueData.b_hasWeight _root_.GRHLean.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHLean.Level.isMulRightInvariant_groupMeasure _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHLean.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_levelSpace_smoothFormRep _root_.GRHLean.finite_torsionBy _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceQuotientAddSubgroupToAddSubgroupInt_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNonemptyWeylIndex _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isHermInvolution_J₁ _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p _root_.GRHLean.sigmaFinite_G₁
attribute [-simp] _root_.GRHLean.AuxPair.fockDatum _root_.GRHLean.AuxPair.tensorPoly_vecMulVec _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_inl _root_.GRHLean.Grading.gradeOf_inr _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.Grading.mem_unipotent _root_.GRHLean.IsClassFunction _root_.GRHLean.IsScalarFrame _root_.GRHLean.IsSplitLevel.atPlaces_embedGL _root_.GRHLean.Kernel.integrand_mem_smoothInvariants _root_.GRHLean.Level.floorMeasure_top _root_.GRHLean.Level.upperMeasure _root_.GRHLean.Parameters.norm_map_psi₀ _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.arrowProduct_vacElem _root_.GRHLean.besselGraph_fst_mem_besselS _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.graphSplitting _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.holMinorsPi_one _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.levelGU_inf_one _root_.GRHLean.modDatum_vacVector _root_.GRHLean.modulusResidue_reduction _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_flipSpace _root_.GRHLean.ratCoordMatrix_onHom _root_.GRHLean.ratCoordMatrix_stdSpace _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.reductionK₀_liftMod _root_.GRHLean.reductionK₀_map_modulusResidue _root_.GRHLean.reductionK₀_surjective _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.residueOverN_apply _root_.GRHLean.scalarFin_atPlace _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Siegel–Weil formula in the convergent range. Here a split space of rank 2p is
paired with a hermitian space of rank above 2p, both unimodular at every finite place, over a CM
field with the 5040th roots of unity. The Eisenstein series is a sum over Lagrangians, and the proof
uses one Hecke operator at a split place against the positive Eisenstein series. Source: A. Weil,
Sur la formule de Siegel dans la théorie des groupes classiques, Acta Math. 113 (1965), n° 52 Thm 5;
method of proof after Andrianov (1979), Harris (1981), P. Garrett, The Siegel-Weil formula in the
convergent range (notes, 2005). -/

open _root_.GRHLean.Set _root_.Set _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.Filter _root_.Fintype _root_.GRHLean.Space _root_.GRHLean.Space.Splitting _root_.GRHLean.Lagrangian _root_.Metric _root_.Subsingleton _root_.Set.Subsingleton _root_.Filter.Subsingleton
  MatMul

/-- Siegel–Weil formula: for S split of rank 2p and rk T > 2p, the norms of the zero terms ev_L
are summable over the Lagrangians L of S, and for every f, h ↦ θ(ω(1,h)f) is integrable on
[U(T)] with mean ∑_L ev_L f.

Known result: Siegel–Weil formula in the convergent range. -/
lemma siegel_weil {E n m p} [Field E] [CMType E]
    [WeilData E] [Fintype n] [Fintype m] [Fintype p] {s t} {S : Space E n s} (T : Space E m t) (P :
  CompleteSplitting S p) (hm : 2 * card p < card m) : Summable (‖Lagrangian.zeroTerm (S :=
  S) T ·‖) ∧ ∀ f, Integrable (θ _ <| splitWeil S T ⟨1, ·⟩ f) T.quotMeasure ∧ ∫ h, θ _ (splitWeil S T
  (1, h) f) ∂T.quotMeasure = T.quotMeasure.real univ * tsum (Lagrangian.zeroTerm T · f) := by
  induction' h : card n using Nat.strongRec with _ IH generalizing n p
  obtain ⟨⟨N, mN, hN, B⟩, ⟨Ω, hΩ, H⟩, b, u, hB⟩ := theta_normalisedTorus_le T P hm,
    exists_siegel_set P, exists_summable_zeroTerm_bound T P hm
  have hs := u.of_nonneg_of_le (by simp) (normalisedTorus_zero T P ▸ hB 0)
  have i f : Integrable _ T.quotMeasure := ⟨by fun_prop, (lintegral_mono
    (normalisedTorus_zero T P ▸ B · 0 f)).trans_lt (lintegral_mul_const _ mN ▸ by finiteness)⟩
  have sm f : Summable (‖Lagrangian.zeroTerm T · f‖) := (hs.of_norm.mapL (.apply ℂ _ f)).norm
  refine let ℓ : _ →L[ℂ] ℂ := T.quotMeasure.real univ • _ - strongIntegral ..
    have hℓ f : ℓ f = _ - integral .. := congrArg₂ (_ * · - ·) (ContinuousLinearMap.map_tsum
      (.apply ℂ _ f) hs.of_norm) (strongIntegral_apply _ (θ _ ∘L splitWeil S T ⟨1, ·⟩) i f)
    ⟨hs, (⟨i ·, ?_⟩)⟩
  cases isEmpty_or_nonempty n
  simp [Lagrangian.zeroTerm, mixedValue, Splitting.zeroTerm_apply, pairWeil, eq_one (G.onHom _),
    eq_zero (_ + _), sum_subsingleton _ P.lagrangian]
  have key {C} (c : IsCompact C) ι : (atTop.comap (·.1 ι)).Tendsto (fun z : _ × C ↦ ℓ
    (normalisedTorus T P z.1 z.2.1)) (nhds 0) := by
    obtain ⟨⟨_, _, _, D₁, e⟩, ⟨R, hR⟩, Ω, hΩ, H⟩ := S.exists_splitting (.of_ne_zero (ne_of_apply_ne
      (_ ⬝ᵥ ·) (congr($P.gram_lk ι ι).trans_ne (by simp)))) congr(submatrix $P.gram_kk _ _),
      c.isBounded.exists_norm_le,
      IsCovolOneLattice.exists_compact_cover (_root_.GRHLean.ratVectors E (m × Unit))
    choose τ hσ using exists_lagrangian_equiv_containing T D₁
    let σ := τ.trans (.subtypeEquivRight fun _ ↦ by simp [range_mulVecLin, range_unique, e]; rfl)
    have D₂ := (σ.symm ⟨P.lagrangian, _, mulVec_single_one ..⟩).completeSplitting.1.2
    choose _ I J using IH _ (h ▸ by simp [D₁.card_eq]) D₂ (by bound [P.card_eq, D₂.card_eq,
      D₁.card_eq]) rfl
    conv in ℓ _ => erw [hℓ, ← (sm _).of_norm.tsum_subtype_add_tsum_subtype_compl,
      mul_add, add_sub_right_comm, ← σ.tsum_eq, funext (hσ · _), ← J, ← integral_sub (I _) (i _)]
    let w : C(𝔸 E × G E t, _) := ⟨_, (hΩ.prod c).continuous_sSup (f := fun a y ↦ ‖ϱ _ ((a.2⁻¹.mat
      * T.dualFrame.2).kronecker D₁.lCoordᵀ *ᵥ a.1 • y.1) y.2 - y.2‖ₑ) (by fun_prop [kronecker,
      kroneckerMap])⟩
    refine .trans' (by simp) (Tendsto.add (EMetric.tendsto_nhds.2 fun _ _ ↦
      (mem_nhds_zero_finAdele_iff.1 ((tendsto_lintegral_filter_of_dominated_convergence (F :=
      fun a h ↦ N h * w (.swap a, h)) _ (.of_forall (by fun_prop)) (.of_forall fun _ ↦
      .of_forall fun _ ↦ mul_right_mono (sSup_le (forall_mem_image.2 fun _ y ↦ by grw
      [← ofReal_norm, norm_sub_le, (heisRep _).3, hR _ y.2]))) (by
      rw [lintegral_mul_const] <;> finiteness) ((ae_lt_top mN hN).mono fun _ _ ↦ Continuous.tendsto
      (by fun_prop (disch := order)) 0)).eventually_lt_const (by simpa [w, sSup_image])).curry_nhds
      ).elim fun M ⟨hM, k⟩ ↦ .mono (tendsto_comap ((summable_geometric_two.smul_const ↑M
      ).tendsto_atTop_zero (k 1 (by simp)))) fun (x, f) v ↦ (edist_zero_right _).trans_lt
      (v.trans_le' ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun h ↦ ?_))))
      (.const_mul _ (tendsto_tsum_of_dominated_convergence ((u.mul_right _).subtype _) (g := 0) (fun
      ⟨L, l⟩ ↦ ?_) (.of_forall fun z L ↦ hB _ L |> (_ ∘L _).le_of_opNorm_le_of_le <| hR _ z.2.2))))
    have : D₁.lCoord * (P.levi (dyadicDiag (x ·), 1)).mat = star (twoAtInfinity E ^ x ι)⁻¹.1 •
      D₁.lCoord := by ext1; simpa [dyadicDiag, ← map_inv, lCoord, kAdelic,
      e] using! congr($(P.lCoord_mul_mat (P.levi_mul_kAdelic (dyadicDiag (x ·)) 1)) ι _)
    rw [← (by simpa using D₁.sourceTerm_levi T _ 1 1 1 h 0 _ :
      _ = splitWeil _ T _ _), θ_apply, Splitting.zeroTerm_apply, ← edist_eq_enorm_sub]
    refine (convex_closedEBall ..).integral_mem isClosed_closedEBall (.of_forall fun q ↦ (((by
      simpa : (M : E) ≠ 0).isUnit.map toAdele).smul_bijective.2 q.out).elim fun b e ↦ (H b).elim
      fun c r ↦ .trans (.trans_eq' (B h x _) (.trans ?_ congr(edist $((isContPeriodic_along_k ..).2
      _ (nsmul_mem r.1 M) _) _))) (mul_right_mono (le_sSup ⟨(_, _), ⟨r.2, f.2⟩, congr(‖ϱ _ (_ *ᵥ
      $(show _ = star (twoAtInfinity E ^ x ι)⁻¹.1 • (M • c + q.out) by ext <;> simp [← e,
      twoAtInfinity, mul_add])) _ - _‖ₑ)⟩))) (isContPeriodic_along_k ..).integrable_out
    simp [-mulVec_add, normalisedTorus, varrho_pairWeil, -θ_apply, *, ← mul_sub, ← θ_ϱ, splitWeil,
      D₁.card_eq,
      ↓mulVec_smul, kronecker_mulVec_eq_matToVec, homSource_kAdelic, edist_eq_enorm_sub]; rfl
    obtain ⟨⟨_, D'⟩, rfl⟩ := L.completeSplitting
    choose Y hY hv using (reindex_equiv toLin').2.1.1
      (((D'.lᴴ * S.J).toLin'.domRestrict _).exists_extend_of_notMem l 0)
    use (exists_zeroTerm_normalisedTorus_le T P D' (Y.map toAdele * S.x.1) ?_
      isCompact_singleton).elim fun _ h ↦
      squeeze_zero_norm (fun x ↦ .trans ?_ ((h 1 rfl x.1 (indicator {ι}ᶜ x.1) ?_ _).trans (by
      grw [hR _ x.2.2]))) ?_ <;> simp [indicator, kAdelic, dyadicDiag, ← Finset.sum_sub_distrib,
      apply_ite, ite_sub, ← ext_iff, ← Matrix.mul_assoc, ← Matrix.map_mul,
      mul_apply.trans congr($hv _), by simpa [← ext_iff_mulVec] using (congr($hY ⟨_, ·, rfl⟩))]
    apply ((tendsto_pow_atTop hm.ne_bot).comp ((tendsto_pow_atTop_atTop_of_one_lt
      (mod_cast by simp)).comp tendsto_comap)).const_div_atTop
  refine (sub_eq_zero.1 (hℓ _ ▸ eq_zero_of_le_tsum_zeroTerm P hm ?_ sm fun f ↦ ?_)).symm
  intros; simpa [hℓ, Lagrangian.zeroTerm, mixedValue_splitWeil] using! thetaIntegral_pairWeil _ 1
  have c : Continuous (splitWeil S T ⟨·, 1⟩ f) := by fun_prop
  apply ((((Finite.pi' fun ι ↦ Nat.cofinite_eq_atTop.le (eventually_comap.1 (key (hΩ.image (.smul
    (.inv₀ (by fun_prop) (norm_zeroTerm_vacElem_pos T P · |>.ne')) c)) ι (closedBall_mem_nhds 0
    one_pos)))).image _).isCompact.mul hΩ).image (ℓ.2.comp c)).isBounded.exists_pos_norm_le.imp
  rintro B hB _ ⟨g, rfl⟩
  obtain ⟨γ, x, κ, k, ⟨⟩⟩ := H g
  refine (exists_lagrangian_equiv_containing T (isometrySplitting γ)).elim fun σ o ↦
    sub_le_iff_le_add'.2 (.trans' (by_contra fun h ↦ h
    ((hB.2 _ ⟨_, mul_mem_mul ⟨x, fun _ j ↦ h ?_, rfl⟩ k, rfl⟩).trans (by simp [tsum_nonneg]))) ?_)
  grw [← hB.1.le, ← (sm _).le_tsum (σ P.lagrangian) (by simp)]
  simpa [o, zeroTerm_isometrySplitting, normalisedTorus,
    norm_zeroTerm_parabolic_mul (levi_mul_kAdelic ..), rep_apply_apply, field,
    div_le_iff₀ (norm_zeroTerm_vacElem_pos ..), mul_assoc] using j ⟨x, _, κ, k, rfl⟩ rfl
  rw [hℓ, ← (σ.trans (.subtypeUnivEquiv (by simp [isometrySplitting, colSpan]))).tsum_eq]
  simp [hℓ, o, zeroTerm_isometrySplitting, rep_apply_apply, mul_assoc, splitWeil,
    (pairThetaKer ..).theta_rat_mul _ ⟨γ, rfl⟩]

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.SiegelWeil.RallisInner.SharpData
attribute [-instance] _root_.GRHLean.BaseLevel.instFiniteDimensionalComplexSubmoduleElemForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntFormsFormsOfLevel _root_.GRHLean.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHLean.Data.instFiniteComplexSubmoduleElemFormERowIndexTypeKernelParamWPrincipalForms _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.Filling.instSigmaFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁OrbitMeasureVolume _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHLean.Grading.isFiniteMeasure_besselMeasure _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHLean.LValueData.a_hasWeight _root_.GRHLean.LValueData.b_hasWeight _root_.GRHLean.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHLean.Level.isMulRightInvariant_groupMeasure _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHLean.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_torsionBy _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHLean.instIsDirectedOrderCoeffRing _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p _root_.GRHLean.sigmaFinite_G₁
attribute [-simp] _root_.GRHLean.AuxPair.fockDatum _root_.GRHLean.AuxPair.tensorPoly_vecMulVec _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.IsClassFunction _root_.GRHLean.IsScalarFrame _root_.GRHLean.IsSplitLevel.atPlaces_embedGL _root_.GRHLean.Level.floorMeasure_top _root_.GRHLean.Level.upperMeasure _root_.GRHLean.Parameters.norm_map_psi₀ _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.arrowProduct_vacElem _root_.GRHLean.besselGraph_fst_mem_besselS _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.levelGU_inf_one _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.ratCoordMatrix_flipSpace _root_.GRHLean.ratCoordMatrix_onHom _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.residueOverN_apply _root_.GRHLean.scalarFin_atPlace _root_.GRHLean.sizeAt_mul _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Rallis inner product formula by doubling. Only Weil's range is treated here, and
the forms are rapidly decreasing, not cuspidal. The boundary orbits are removed by the test datum,
and the unramified integrals are left as a convergent sum over cosets. Source: S. Rallis,
L-functions and the oscillator representation, LNM 1245 (1987); J.-S. Li, Crelle 428 (1992); unitary
unfolding written out in Y. Liu (2011) Prop 2.3 and Eischen–Harris–Li–Skinner 4.1.4.

Known result: Critical Hecke L-values of CM fields as squared norms of theta lifts from U(1).
Source: G. Shimura, On some arithmetic properties of modular forms of one and several variables,
Ann. of Math. 102 (1975); method: T. Yang, Theta liftings and Hecke L-functions, J. reine angew.
Math. 485 (1997); Harris, Li, Skinner, The Rallis inner product formula and p-adic L-functions
(2005); Finis, Ann. of Math. 163 (2006). Form here: Values at integers k at least 2. The trivial
character of U(1) is lifted to a definite U(2k), the tame Hecke character entering through the
splitting; the squared norm is an explicit constant times the L-value, the lift is integral, and
Galois conjugates belong to conjugate characters.

Part of: Non-vanishing of theta lifts in large rank (known result; see
Lib.Weil.CompactLift.RallisFormula).

Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

Part of: Joint harmonics and global theta lifts between discrete series types (known result; see
Lib.Weil.Lift.Edge).

This file: Doubling: inner product of theta lifts as integral of matrix coefficients; dual datum.
Reversing a pair: kernel equals reversed kernel with finite Fourier transformed datum. Lifts and
descents between discrete series types for families of characters; other polynomials scale. Rank-one
unramified doubling sum as Euler factor; sharpness of level data. -/
seal Finset.univ Finset.sum Finset.prod

noncomputable section

section

open _root_.ComplexConjugate _root_.ContinuousLinearMap _root_.Filter _root_.Fintype _root_.GRHLean.Gf _root_.Kronecker _root_.GRHLean.Lagrangian _root_.GRHLean.stdLattice MatMul
  _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.GRHLean.Space _root_.Valued _root_.GRHLean.WeilData _root_.GRHLean.Space.Splitting _root_.GRHLean.Std _root_.Std _root_.GRHLean.Weil _root_.NumberField _root_.CompactlySupported
variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype m] {s t}
  {S : Space E n s} {T : Space E m t} (b : AutChar E)

attribute [local simp] add_mem localLevel mem_stdLattice coordMatrix add_mul doubleDatum ite_mem
  mem_Kf_iff mem_LocInt mul_add mul_assoc pos_iff_ne_zero finMultiplier_inv rep_apply_apply

attribute [-simp] conjTranspose_map_toAdele

/-- Rallis inner product formula, doubling form. Let rk T > 2 rk S, f clean (`IsClean`), f′
arbitrary, y, y′ rapidly decreasing automorphic. Then ⟨f′, ω(g,1)f⟩⟨y′, R(g)y⟩ is integrable
on U(S)(𝔸), and ⟨θ_{f′}y′, θ_f y⟩ is vol[U(T)] times its integral.

Known result: Rallis inner product formula by doubling. -/
lemma inner_product_formula (h : 2 * card n < card m) a b {f} (hf : IsClean f) {y y'} (hy :
  y ∈ S.rapidFunctions) (hy' : y' ∈ S.rapidFunctions) (f' :=
  f) : let k g := weilMatrixCoeff b f f' g * S.petersson y' (rightRegular ℂ _ ℂ g y); Integrable k ∧
    T.petersson (lift (pairThetaKer S T a b) f' y') (lift (pairThetaKer S T a b) f y) =
    T.quotMeasure.real .univ * ∫ g, k g := by
  choose _ η hη hB using ((pairThetaKer S T 1 b).swap.exists_rat_norm_le_height 1).exists
  let u (y : _ → ℂ) g := y g • (pairThetaKer S T 1 b).swap.ω (1, η g * g)
  let d g g' := doubleDatum (u y' g' f') (u y g f)
  have q g g' h : θ _ (splitWeil _ T (1, h) (d g g')) =
    conj (θ _ (pairWeil S T a b (g', h) f') * y' g') * (θ _ (pairWeil S T a b (g, h) f) * y g) := by
    dsimp [d, u, -θ_apply]; rw [show ∀ c, splitWeil _ T _ =
      pairWeil _ T (a * (a⁻¹ * upsilonU1 ^ card n)) c (.sum (1, G.neg 1), h) by simp [pairWeil,
      ← two_mul], pairWeil_boxProd_source, theta_boxProd_source, mul_comm, _root_.smul_apply,
      map_smul, pairWeil_negSource a b, (exists_theta_negSource ..).choose_spec.2,
      ← (pairThetaKer ..).theta_rat_mul _ (hη g') g', ← (pairThetaKer ..).theta_rat_mul _ (hη g) g]
    simp [pairWeil, ← map_mul]; ring_nf
  obtain ⟨⟨V, W⟩, ⟨N, i, o, H⟩, _, _⟩ := siegel_weil T (graphSplitting S 1) h,
    theta_normalisedTorus_le T (graphSplitting S 1) h, hy.1.1, hy'.1.1
  let Φ := fun (x, g) ↦ weilMatrixCoeff b f f' g * (conj (y' x) * y (x * g))
  let ε g g' := Equiv.trans (β := S.Γ) (.ofInjective _ S.ratEmbed_injective) (.trans
    (.mulLeft ⟨_, hη g'⟩⁻¹) (.mulRight ⟨_, hη g⟩))
  have e g g' δ : (graphSplitting S δ⁻¹).lagrangian.zeroTerm T (d g g') =
    Φ (g', g'⁻¹ * (ε g g' δ * g)) := by
    rw [zeroTerm_graphSplitting b, weilMatrixCoeff, ← dataInner_pairWeil _ _ 1 b ((η g' * g')⁻¹, 1)]
    simp [Φ, u, hy.1.2]; erw [Equiv.trans_apply]; simp; ring!
  have k {y} (r : S.IsRapid y) g := show ‖u y g‖ₑ ≤ .ofReal _ by
    grw [← ofReal_norm, norm_smul, hB, mul_left_comm, (r _).choose_spec]
  have l {c} (_ : c ≠ ⊤) : ∫⁻ g, c * ‖d g.2 g.1‖ₑ ∂S.quotMeasure.prod S.quotMeasure < ⊤ := by
    grw [le_opENorm₂, le_opENorm, le_opENorm, k hy.2, k hy'.2, lintegral_const]; finiteness
  have P := (measurePreserving_prod_inv_mul S.quotMeasure _).comp (.comp (.prod (.id _)
    measurePreserving_orbitMeasure) (measurePreserving_prodAssoc _ S.quotMeasure _))
  have J : Integrable Φ _ := ⟨Continuous.aestronglyMeasurable (by fun_prop),
    (l (tsum_enorm_ne_top_iff_summable_norm.2
    (V.comp_injective graphSplitting_lagrangian_injective))).trans_le' (by
    grw [← P.lintegral_comp (by fun_prop), lintegral_prod_le]; gcongr
    grw [lintegral_count, ← (ε ..).tsum_eq, ← ENNReal.tsum_mul_right, ← le_opENorm]
    simp_rw [e]; rfl)⟩
  simp_rw [petersson, lift, ← integral_const_mul (dataInner _ f' _), ← integral_conj,
    ← integral_prod_mul]
  use J.integral_prod_right; erw [← integral_prod_symm _ J, ← (P.fubini J).2,
    ← integral_integral_swap ⟨by fun_prop, (l o).trans_le' (by
    simp_rw [← lintegral_mul_const _ i]; grw [lintegral_prod_le, ← H _ 0]; simp [q])⟩]
  simp_rw [← q, integral_count_eq_tsum, ← integral_const_mul, W]
  congr!; rw [← (ε ..).tsum_eq, ← graphSplitting_lagrangian_injective.tsum_eq fun L ↦ by
    simpa [d, u, -doubleDatum] using fun _ _ ↦ exists_graph_eq_of_zeroTerm_ne_zero hf L,
    funext (e _ _)]; rfl

attribute [local simp] G.mat_scalarFin Modulus.disjoint_places_star dataInner_name coe_divStar
  matToVec

attribute [-simp] boxIndicator_apply

end

attribute [local simp↓] Modulus.disjoint_places_star Modulus.localInner_liftFn Space.dataInner_name

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.CompactLift.RallisFormula
attribute [-instance] _root_.GRHLean.BaseLevel.instFiniteDimensionalComplexSubmoduleElemForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntFormsFormsOfLevel _root_.GRHLean.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHLean.Data.hasWeight_liftChar _root_.GRHLean.Data.instFiniteComplexSubmoduleElemFormERowIndexTypeKernelParamWPrincipalForms _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.Filling.instSigmaFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁OrbitMeasureVolume _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHLean.LValueData.a_hasWeight _root_.GRHLean.LValueData.b_hasWeight _root_.GRHLean.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHLean.Level.isMulRightInvariant_groupMeasure _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHLean.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_torsionBy _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFintypeElemFinPlacePlacesDividing _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHLean.instIsOpenUnitsLocProd _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p _root_.GRHLean.sigmaFinite_G₁
attribute [-simp] _root_.GRHLean.AuxPair.fockDatum _root_.GRHLean.AuxPair.tensorPoly_vecMulVec _root_.GRHLean.Data.omega_eq_one_of_not_isChosen _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.IsSplitLevel.atPlaces_embedGL _root_.GRHLean.Level.floorMeasure_top _root_.GRHLean.Level.upperMeasure _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.Parameters.norm_map_psi₀ _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.arrowProduct_vacElem _root_.GRHLean.below_comap _root_.GRHLean.besselGraph_fst_mem_besselS _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.iwahoriDegree _root_.GRHLean.levelGU_inf_one _root_.GRHLean.mul_mem_partialCosets_iff _root_.GRHLean.partialHecke_top_eq_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.ratCoordMatrix_flipSpace _root_.GRHLean.ratCoordMatrix_onHom _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.relEval _root_.GRHLean.residueOverN_apply _root_.GRHLean.scalarFin_atPlace _root_.GRHLean.sizeAt_mul _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.star_mem_placesAboveG _root_.GRHLean.star_mem_placesDividing _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Theta lift for a definite unitary pair as a class sum on algebraic modular forms.
The pair here is U(n)×U(n′) over a CM field with n < n′. The kernel is the matrix of Taylor
coefficients of the theta function against Schur polynomials, and the constant is left unspecified.
Source: B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999); Kashiwara–Vergne 1978; R.
Howe, Transcending classical invariant theory, JAMS 2 (1989).

Known result: Seesaw identity for periods of theta lifts. The form here is for any two unitary pairs
whose kernels agree up to moderate factors for a spanning set of Fock polynomials. If finite sums of
periods of the lift are proportional to a fixed family of numbers at all real translates, so are
those of the descent. Source: S. Kudla, Seesaw dual reductive pairs, in Automorphic forms of several
variables (Katata 1983), Progr. Math. 46, Birkhäuser 1984, 244–268.

Known result: Non-vanishing of theta lifts in large rank. The form here is for unitary groups with
target rank more than twice the source rank and for finite data sharp at a level, and it uses no
L-functions. If the lift vanishes, the real matrix coefficient of the datum convolves the form to
zero. Source: S. Rallis, Injectivity properties of liftings associated to Weil representations,
Compositio 52 (1984); J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic
quotients, Crelle 428 (1992).

This file: Definite theta lift equals class-sum lift of algebraic forms; matching of parameters.
Seesaw: periods of a descent are read on periods of a lift. Rallis inner product formula for sharp
data; injectivity of the lift in Weil's range. -/
seal Finset.univ Finset.sum Finset.prod

open _root_.GRHLean.Set _root_.Set _root_.Fintype _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.NumberField _root_.GRHLean.Space _root_.Submodule

variable {E n n' : Type} [Field E]

variable {E n m n' m' : Type} [Field E] [CMType E] [Fintype n] [Fintype m] [Fintype n']
  [Fintype m'] {s t s' t'} {S : Space E n s} {T : Space E m t} {S' : Space E n' s'}
  {T' : Space E m' t'}

attribute [local simp] measureReal_univ_ne_zero indicator partialIntegral mem_localLevel

variable [WeilData E]

variable {a b S₀ J c} {T : Space E m t} {F γ' ψ y} (hF : IsSharp b S₀ F J c) [hb : b.HasWeight γ' ψ]
  (v : PairFock E s t) (hJ : HasLevel y J) (hy : y ∈ S.rapidFunctions) (hM : 2 * card n < card m)
  (h0 : lift (pairThetaKer S T a b) (((S.hom T).integrated v) F) y = 0)

include ψ hF hJ hy hM h0 in
/-- Let S, T have ranks n, m with 2n < m, φ = v ⊗ F with F sharp for J, and y, y' automorphic
and rapidly decreasing, y fixed by J with zero lift by φ. With Ω = `realPairWeil` γ γ',
∫⟨v, Ω(x)v⟩⟨y', R(x)y⟩ dx =
0, x over real points.

Known result: Non-vanishing of theta lifts in large rank. -/
lemma integral_eq_zero_of_lift_eq_zero γ {y'} (hy' : y' ∈ S.rapidFunctions) : ∫ x,
  realInner v (realPairWeil γ γ' (x, 1) v) * S.petersson y' (y <| · * (x, 1)) = 0 := have P :=
    (inner_product_formula hM a b (hF.clean v) hy hy' ·)
  by simpa [by simpa using hF.partialIntegral_eq v hJ γ y' 1] using (tendsto_partialIntegral S₀
          (P (integrated _ v F)).1).congr (f₂ :=
    fun _ ↦ 0) (exists_dual_datum b hM (hF.vacuum_off _ v disjoint_sdiff_right)
    ·.finite_toSet.sdiff |>.elim fun f' _ ↦ by simpa [petersson, *, ↓← (integral_indicator
    (isOpen_localLevel _).measurableSet)] using (P f').2)

/-- Rallis inner product formula, rk T > 2 rk S, v an edge from type e: there is A ≠ 0 such
that, for F sharp for J of mass c, the lift L by v ⊗ F kills no nonzero J-invariant form y,
and ⟨Ly', Ly⟩ = Ac∑ρ(γ)⟨y', R(γ)y⟩ over cosets off S₀ (`cosetTerm`).

Known result: Rallis inner product formula by doubling. -/
lemma rallis_inner_product_euler {γ v e e'} (K : IsEdge (realPairWeil γ γ') e e' v) (hM : 2 * card
  n < card m) : ∃ A ≠ 0, ∀ (a b : AutChar E) {ψ ψ' S₀ J F c} [a.HasWeight γ ψ] [b.HasWeight γ' ψ'],
  IsSharp b S₀ F J c → ∀ y : S.Form e, HasLevel y
  J → let L := formLift (pairThetaKer S T a b) e e' (integrated _ v F); (L y = 0 → y = 0) ∧ ∀ y',
    HasSum (A * c * cosetTerm (card m) b S₀ᶜ y' y ·) (T.petersson (L y') (L y)) :=
  ⟨T.quotMeasure.real univ * _, by simpa using K.inner_ne_zero, fun a b ↦
  fun hF y hJ ↦ have A := (K.isArrow a b hF.mem_finitePart).1
  by simp [A.coe_formLift]; use fun e ↦ by
       simpa [y.2.petersson_real_translate K.isCuspKernel_source y.2, ← mul_assoc, K.inner_ne_zero,
                            ← inner_eq_petersson] using (integral_eq_zero_of_lift_eq_zero hF v hJ
         (A y).1 hM (A.coe_formLift y ▸ congr($e.1)) γ (A y).1), fun y' ↦ (inner_product_formula hM
    _ _ (hF.clean v) (A y).1 (A y').1).rec fun I e ↦ e ▸ .congr_fun (.mul_left _ (by
    simpa [↓hF.partialIntegral_eq v hJ γ, y'.2.petersson_real_translate K.isCuspKernel_source
      (y.2.comp_mul_right _), ← mul_assoc] using hasSum_partialIntegral_coset ∅ cosetRep
      (hF.vacuum_off _ v disjoint_compl_right) I nofun (left_eq_inf.2 nofun) ((existsUnique_congr
      (by simp +contextual [cosetRep, Quotient.eq_mk_iff_out, QuotientGroup.leftRel_apply])).1 <|
      @existsUnique_eq _ ⟦·⟧))) fun _ ↦ by rw [cosetTerm]; ring!⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.LocalGL.TaylorWiles.AuxPlaceOperators
attribute [-instance] _root_.GRHLean.Data.instFiniteComplexSubmoduleElemFormERowIndexTypeKernelParamWPrincipalForms _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHLean.LValueData.a_hasWeight _root_.GRHLean.LValueData.b_hasWeight _root_.GRHLean.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHLean.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHLean.Lift.DiagTensor.instModule _root_.GRHLean.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHLean.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHLean.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHLean.Lift.KummerChart.instFintypeLetter _root_.GRHLean.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHLean.Lift.instCoeSortGalLatticeType _root_.GRHLean.Lift.instFinitePadicIntCarrier _root_.GRHLean.Lift.instFreePadicIntCarrier _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.instMulActionPlaceAboveS _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions
attribute [-simp] _root_.GRHLean.AuxPair.fockDatum _root_.GRHLean.AuxPair.tensorPoly_vecMulVec _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.IsSplitLevel.atPlaces_embedGL _root_.GRHLean.Lift.DiagTensor.map_mk _root_.GRHLean.Lift.DiagTensor.pair_mk _root_.GRHLean.Lift.DiagTensor.smul_mk _root_.GRHLean.Lift.FrobGroup.snd_inr _root_.GRHLean.Lift.FrobGroup.snd_φ _root_.GRHLean.Lift.KummerChart.Letter.stepBack _root_.GRHLean.Lift.KummerChart.coord₀_one _root_.GRHLean.Lift.phiInvToBdR_eq_zero_iff _root_.GRHLean.Parameters.norm_map_psi₀ _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.arrowProduct_vacElem _root_.GRHLean.intDiagonal _root_.GRHLean.ratCoordMatrix_flipSpace _root_.GRHLean.ratCoordMatrix_onHom _root_.GRHLean.residueOverN_apply _root_.GRHLean.scalarFin_atPlace _root_.GRHLean.star_evalPlaces _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Taylor–Wiles freeness at auxiliary primes, up to the orders of the stabilisers.
This file treats integral forms of principal level on a definite unitary group, for any finite
subgroup of the product of the finite general linear groups at the auxiliary places. Freeness is
obtained only up to a fixed integer and is expressed as one Higman operator. Source: Taylor–Wiles,
Ann. Math. 141 (1995); Clozel–Harris–Taylor, Publ. IHES 108 (2008).

This file: Finite groups at auxiliary places act on forms; Higman operator up to stabiliser
orders. -/

noncomputable section

attribute [-simp] mul_apply one_apply

namespace BaseLevel

open _root_.Pi _root_.Fintype _root_.Polynomial _root_.Algebra _root_.GRHLean.Gf _root_.GRHLean.Kf _root_.MonoidHom _root_.GRHLean.Subgroup _root_.Subgroup _root_.MulAction _root_.Module
variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  {n : Type} [Fintype n] {V : Space E n 1} {κ : Weight E}
  {J : Type} [Fintype J] {ν : ℕ} {c : ℕ} (D : BaseLevel V κ c) [Algebra E Ω]
  (Q : TaylorWilesPlaces E J (ℓ ^ ν)) (j : J)

/-- The isomorphism ∏_j GL_N(k_{w_j}) ≅ ∏_j GL_n(k_{w_j}), N = |n|, that relabels rows and
columns along a chosen ordering of the index set n. -/
abbrev reindexAux {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {n : Type}
    [Fintype n] {J : Type} {ν : ℕ} [Algebra E Ω] (Q : TaylorWilesPlaces E J (ℓ ^ ν)) :=
  MulEquiv.piCongrRight fun j ↦
  (reindexGL (R := ResField (Q.w j)) (equivFin n)).symm

/-- The lattice-preserving operators on forms of principal level that are restrictions of
O-combinations of translations by elements of G_f supported at w_j and its conjugate. -/
def localOps : Subalgebra EllAdicIntegers (D.integralEnd Q.w) := ⟨⟨⟨⟨{a | ∃ b : localGroupAlgebra
  (Q.w j), ∀ y, (a.1 y).1 = b.1 y}, fun ⟨a, _⟩ ⟨b, _⟩ ↦ ⟨a * b, by simp [*]⟩⟩, 1, by simp⟩,
  fun ⟨a, _⟩ ⟨b, _⟩ ↦ ⟨a + b, by simp [*]⟩, 0, by simp⟩, (⟨· • 1, by simp⟩)⟩

end BaseLevel
end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Seesaw.PairTensorData
attribute [-instance] _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instUnramCMFieldE _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.intDiagonal _root_.GRHLean.relEval _root_.GRHLean.star_mem_placesAboveG
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Integral branching pairing for interlacing weights; definite periods as class sums, norm
bound. Names for spaces, characters, levels, lifts and descents on the two grids. -/

noncomputable section

open _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.Finset _root_.Finset _root_.Fintype _root_.GRHLean.PolyRep _root_.GRHLean.Space _root_.Real
variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] {κ κ' e e'}

attribute [local grind] hcParameter diagramWeight_apply Ioo_eq_empty

namespace Data

variable {P} {D : Data P P.c} (ϑ : D.MFoldTwist) {z : Bool} {i j a b} (c :
  Bool) (l : ℕ) (n : Type) [Fintype n]

/-- The forms on the unitary group of the node (a, b) of grid z whose type has the doubled
parameter −`Data.gridParam`. -/
abbrev GridForm z a b := (gridSpace ..).Form (D.gridKernel z a b true)

lemma isConjKernelPair_gridKernel (h : i ≤ D.m ∧ j ≤ D.m) : IsConjKernelPair (D.gridKernel z i j) :=
  isConjKernelPair_kernelPair (d := false) (D.hasGap_gridParam · .. |>.mono
  (by grw [gapThreshold, card_gridIndex_le _ h]; simpa using D.le_of_hasLogBound))

instance gridChar_hasWeight : (gridChar ϑ c l n).HasWeight (D.gridWeight c l n)
  (gridTamePart ϑ c l) := D.hasWeight_liftChar.mul_upsilonU1_pow _

end Data

end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Exchange.GridMove
attribute [-instance] _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instUnramCMFieldE _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Part of: Crude rows: integral twisted lifts and bounded conjugates (see New.Exchange.CrudeRows).

This file: Tuples of matrices, tidy data on paths, and the periods of the staircase. Weights,
levels, kernels and final period along the definite edges of the grids. -/

noncomputable section

open _root_.BigOperators _root_.GRHLean.Finset _root_.Finset _root_.Fintype _root_.Function _root_.GRHLean.Matrix _root_.Matrix

variable {P} {D' : Data P P.c} (ϑ : D'.MFoldTwist) {ϑ' : D'.MFoldTwist} (g :
  ∀ p, GL (D'.NodeIndex p) (Data.gridModulus ϑ').ResRing) (n : ℕ)

namespace Data

/-- Tuples: for each ordered pair of nodes (P, P′), a matrix over the residue ring of
`Data.gridModulus`, columns indexed by the basis of P, rows by that of P′. -/
abbrev EdgeTuple := ∀ e : _ × _,
  Matrix (D'.NodeIndex e.2) (D'.NodeIndex e.1) (gridModulus ϑ).ResRing

/-- Data: complex linear functionals on the space of complex functions of tuples of matrices
(`Data.EdgeTuple`). -/
abbrev GridDatum := (EdgeTuple ϑ → ℂ) →ₗ[ℂ] ℂ

end Data
end

end GRHLean
end


