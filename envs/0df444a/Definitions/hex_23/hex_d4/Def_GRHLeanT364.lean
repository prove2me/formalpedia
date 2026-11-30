-- Prove2me | Definitions.hex_23.hex_d4.Def_GRHLeanT364
-- name    : GRHLeanT364
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-29T01:10:02.296137+00:00
-- url     : https://prove2.me/theorems/23d4fa9d-d2bf-5d8e-aade-70a9244e6cc9
-- title:
--   Definitions bundle GRHLeanT364 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 22 declarations of that development: 13 definitions, 1 instance and 8 theorems. The definitions and types are `GRHLean.Data.MemberIndex`, `GRHLean.Data.TriForm`, `GRHLean.Data.datumY`, `GRHLean.Data.iotaAtLevel`, `GRHLean.Data.liftChainY`, `GRHLean.Data.liftY`, `GRHLean.Data.thetaKernelY`, `GRHLean.Data.translatedUpsilon`, `GRHLean.Data.triangleOrder`, `GRHLean.Data.upsilonY`, `GRHLean.Data.Θ`, `GRHLean.Data.ι`, `GRHLean.tupleProj`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Weil.Periods.UnfoldingStep`, `New.Exchange.TriangleArrows`, `New.Exchange.TriangleLevelExponent`, `New.Filling.PoincareSeries`, `New.Rows.LineCoordinates`, `New.Rows.MemberKernels`, `New.Rows.RowVolume`, `New.Seesaw.GradingsOfY`, `New.Seesaw.PairTensorData`, `New.Selmer.AptTupleDefs`, `New.Selmer.HeckeStableSubspaces`.
--
--   **Imports.** It imports the bundles `GRHLeanT328`, `GRHLeanT354`, `GRHLeanT355`, `GRHLeanT357` and `GRHLeanT358` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT368`, `GRHLeanT369`, `GRHLeanT370`, `GRHLeanT371` and `GRHLeanT372`; the statements `GRHLean.Data.crude_rows`, `GRHLean.Data.goodProjTranslate_mem_integralForms`, `GRHLean.Data.iotaAtLevel_injective`, `GRHLean.Data.normSqAt_goodProjTranslate_le`, `GRHLean.Data.stdLevelIndex_lastResLevel_eq`, `GRHLean.IsApt.isSymmetric_tupleProj`, `GRHLean.IsApt.tupleProj_eq_self_of_mem_range` and `GRHLean.exists_baseLevel`; the proofs of `GRHLean.Data.Pair.exists_isIntegralMeasure`, `GRHLean.Data.hasRigidLabels_spaceY_zero`, `GRHLean.Data.stdLevelIndex_lastResLevel_eq`, `GRHLean.IsApt.isSymmetric_tupleProj`, `GRHLean.IsApt.tupleProj_eq_self_of_mem_range`, `GRHLean.exists_inertia_eigenvalues` and `GRHLean.obeyingCocycles.mem_selmerModule`.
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
import Mathlib.Algebra.Star.UnitaryStarAlgAut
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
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
import Mathlib.Analysis.Complex.SqrtDeriv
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
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.Trace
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
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.RCLike.Inner
import Mathlib.Analysis.RCLike.Sqrt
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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.Computability.Primrec.Basic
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
import Mathlib.Data.Matrix.Diagonal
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
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.LinearAlgebra.Matrix.ZPow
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
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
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
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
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
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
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
import Mathlib.RingTheory.Idempotents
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
import Mathlib.Tactic.NormNum.RealSqrt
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
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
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
import Definitions.hex_c3.hex_2c.Def_GRHLeanT328
import Definitions.hex_a5.hex_5a.Def_GRHLeanT354
import Definitions.hex_66.hex_a1.Def_GRHLeanT355
import Definitions.hex_6e.hex_d5.Def_GRHLeanT357
import Definitions.hex_a5.hex_61.Def_GRHLeanT358

section
-- module Solutions.GRHLean.Lib.Weil.Periods.UnfoldingStep
attribute [-instance] _root_.GRHLean.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHLean.AutChar.HasWeight.inv _root_.GRHLean.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHLean.AutChar.HasWeight.one _root_.GRHLean.AutChar.finite_tameChars _root_.GRHLean.BaseLevel.instFiniteDimensionalComplexSubmoduleElemForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntFormsFormsOfLevel _root_.GRHLean.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHLean.Data.instFiniteComplexSubmoduleElemFormERowIndexTypeKernelParamWPrincipalForms _root_.GRHLean.Data.instFintypeChosenPlace _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.Filling.instSigmaFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁OrbitMeasureVolume _root_.GRHLean.FrobGal.smulCommClass_gal _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHLean.LValueData.a_hasWeight _root_.GRHLean.LValueData.b_hasWeight _root_.GRHLean.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHLean.Level.isMulRightInvariant_groupMeasure _root_.GRHLean.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHLean.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHLean.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHLean.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHLean.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instCMTypeE _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Parameters.instStablyUnramE _root_.GRHLean.Parameters.instWeilDataE _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHLean.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHLean.Space.Splitting.instMulActionMatrixOfForall _root_.GRHLean.SplitTameChar.tameLocalChar _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.WeilData.hasWeight_upsilonU1_pow _root_.GRHLean.WeilData.hasWeight_upsilonU1_zpow _root_.GRHLean.WeilData.upsilonU1_hasWeight _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_u1_classGroup _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHLean.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHLean.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeStdClasses _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHLean.instIsAdelicLocProdO _root_.GRHLean.instIsBaseAdaptedSumComp _root_.GRHLean.instIsBaseAdaptedSymm _root_.GRHLean.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexLevel _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHLean.instIsStarStable𝔸ClosureIntegers _root_.GRHLean.instIsZLatticeRealClassLattice _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivialLocProdS _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHLean.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHLean.instSMulCommClassFrobGalPadicBcris _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p _root_.GRHLean.sigmaFinite_G₁
attribute [-simp] _root_.GRHLean.AuxPair.fockDatum _root_.GRHLean.AuxPair.tensorPoly_vecMulVec _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.HeckeChar.norm_atUnif _root_.GRHLean.IsClassFunction _root_.GRHLean.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHLean.IsScalarFrame _root_.GRHLean.IsSplitLevel.atPlaces_embedGL _root_.GRHLean.Level.floorMeasure_top _root_.GRHLean.Level.upperMeasure _root_.GRHLean.Lift.KummerChart.JumpLattice.frobExponent _root_.GRHLean.Lift.KummerChart.JumpLattice.improvedExponent _root_.GRHLean.Modulus.factor_reductionK₀ _root_.GRHLean.Parameters.norm_map_psi₀ _root_.GRHLean.Parameters.phi_algebraMap _root_.GRHLean.Parameters.star_ζ _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.Space.Splitting.comp_lCoord _root_.GRHLean.Space.Splitting.mat_radicalCentre _root_.GRHLean.Space.Splitting.radicalCentre_mem _root_.GRHLean.Space.Splitting.symm_adelic _root_.GRHLean.Space.constantCoeff_jetSeries _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.WeilData.baseChange_upsilonU1 _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.apply_vecAtPoint _root_.GRHLean.coe_conjForm _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.evalPlaces_adeleOfLocal _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.graphSplitting _root_.GRHLean.heisenbergMeasure_eq_dirac_one _root_.GRHLean.holMinorsPi_one _root_.GRHLean.idemAdele_cj_mul_self _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_iff_residueAt_ne_zero _root_.GRHLean.isUnit_reduceAt_unitary _root_.GRHLean.levelGU_inf_one _root_.GRHLean.localChar_det _root_.GRHLean.mat_closurePart _root_.GRHLean.modDatum_vacVector _root_.GRHLean.modKernelBilin_apply _root_.GRHLean.modulusResidue_reduction _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.norm_unitary_fst _root_.GRHLean.normalisedTorus_zero _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.realVecAction_apply _root_.GRHLean.realVecAction_toRealVectors _root_.GRHLean.reductionK₀_liftMod _root_.GRHLean.reductionK₀_map_modulusResidue _root_.GRHLean.reductionK₀_surjective _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.residueOverN_apply _root_.GRHLean.scalarFin_atPlace _root_.GRHLean.scaleIdele_ne_zero _root_.GRHLean.sizeAt_mul _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_idemAdele_cj _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toBesselH_mem _root_.GRHLean.toRealVectors_smul _root_.GRHLean.torsionClass_eq_zero _root_.GRHLean.twoPowDiagConj _root_.GRHLean.upsilonU1_det_of_mem_Kf _root_.GRHLean.volume_codifferent
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: the transfer of Bessel and Fourier–Jacobi periods under a theta lift (one
unfolding step). This file treats unitary pairs and hook orbits with a definite complement, with the
Bessel and Fourier–Jacobi cases together. The period is taken against any continuous automorphic
function with the generic unipotent character, for a rapidly decreasing form, with absolute
convergence. Source: B. Wang Peng Jun, Global theta lifting and automorphic periods associated to
nilpotent orbits, J. Number Theory 271 (2025) 122–149, Prop. 3.2 and Thm. 4.5; for the local case,
R. Gomez, C.-B. Zhu, GAFA 24 (2014) 796–853; for unitary hooks, M. Furusawa, K. Morimoto, Math. Ann.
391 (2025) §3.

This file: Surviving rational orbit by Witt's theorem, its stabiliser, twists killing other terms.
Constant terms along graded isotropic subspaces: substitution rules, Fourier expansion, next generic
function. One unfolding step transferring Bessel or Fourier-Jacobi periods across a theta lift. -/

noncomputable section

section

open _root_.GRHLean.Finite _root_.Finite _root_.GRHLean.Finset _root_.Finset MatMul _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.Space _root_.GRHLean.WeilData

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero IsOrderedRing.toIsStrictOrderedRing

attribute [-simp] Matrix.one_apply

attribute [local grind] HasDegreeGe sum_eq_zero Grading.hasDegreeGe_neg_one_stringMap
  Grading.gradeOf_stringReversal Matrix.sub_apply star_zero

attribute [local simp] HasDegreeGe Fin.val_inj mulVec_neg mul_vecMulVec eichlerMap mul_sub star_form

end

attribute [-instance] IsAddTorsionFree.of_isDomain_charZero instCharZeroOfIsSemireal

open _root_.GRHLean.Matrix _root_.Matrix _root_.QuotientAddGroup _root_.Subtype _root_.GRHLean.WeilData _root_.Function _root_.GRHLean.Space _root_.GRHLean.Space.Splitting _root_.Circle _root_.GRHLean.Set _root_.Set _root_.GRHLean.Heisenberg MatMul
  _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.GRHLean.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.MulAction _root_.ProbabilityTheory _root_.ENNReal _root_.ContinuousLinearMap
variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [Fintype ι'] [Fintype X] [Fintype X']
  {s : ℕ} {s' : ℕ} {N : E} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
  (Y : Grading V N X s) (Y' : Grading V' N X' s') (d : ι' → ℤ) [WeilData E]
  (α : (n : Type) → [Fintype n] → AutChar E) (f : 𝒮 (V.hom V'))

namespace Grading

variable {d} {α} {f} {Y} {P : G E ε → ℂ} {Y' : Grading V' N X' (s - 1)}
  (hd : ∀ b, d (Y'.stringReversal b) = -d b) {γ x : G E ε} {δ : G E ε'}

include hd

omit hd

/-- Let s' = s − 1 and let Y, Y' have the same constant c. If P is continuous, invariant under
rational points of B and follows the character on degree ≥ 2 unipotents (`Grading.IsGeneric` for
Y), then the unfolded function `Grading.unfoldStep` has these properties for Y'.

Known result: Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding
step). -/
lemma isGeneric_unfoldStep (hP : Y.IsGeneric P) (hc : Y'.c = Y.c) :
  Y'.IsGeneric (Y.unfoldStep Y' α f P x) := by
  obtain ⟨_, _, _, U, D, _, _, L⟩ := hP.1, Y.exists_splitting_constTerm Y'.gradeOf_stringReversal
  use .congr (by fun_prop) fun h ↦ (strongIntegral_apply Y.besselMeasure (fun r ↦
    P (r * x) • θ _ ∘L D.zeroTerm ∘L homHeisOp (Y.stringMap Y') ∘L twistedPairWeil α (r * x, 1))
    (fun f ↦ integrable_of_cocompact Y.isCocompact_ratBessel (by simp; fun_prop) fun
    γ o r ↦ by simp [← L, mul_assoc, hP.2 γ o, ← constTermAtT_rat_mul ⟨_, o⟩ 1 (r * x)])
    (twistedPairWeil α (1, h) f)).trans (by simp [unfoldStep, L, rep_apply_apply]), fun _ o ↦
    (by simp [unfoldStep, ← constTermAtT_rat_mul 1 ⟨_, o⟩ _ ·]), fun _ _ _ hb ↦ ?_
  erw [← integral_const_mul, unfoldStep]; congr! 2
  rw [constTermAtT, constTerm_eq_homBicharacter_mul Y'.gradeOf_stringReversal _ _
    (by simpa using hb.mul Y.hasDegreeGe_neg_one_stringMap), ← one_mul (_ * x), constTerm_mul
    Y'.gradeOf_stringReversal] <;> simp_all [homBicharacter_eq, formAdjoint_stringMap_mul_stringMap,
    ← Matrix.mul_assoc, ← map_mul, trace_mul_comm _ (Y.stringMap Y'), field]

attribute [local simp] compHom_smul_def mul_assoc

end Grading
end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Seesaw.GradingsOfY
attribute [-instance] _root_.GRHLean.BaseLevel.instFiniteDimensionalComplexSubmoduleElemForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntFormsFormsOfLevel _root_.GRHLean.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHLean.Data.Pair.instHasLogUpperCastRealZOfT _root_.GRHLean.Data.instFactNeRingOfIntegersEHPowGbOfNat _root_.GRHLean.Data.instNeZeroNatB₁ _root_.GRHLean.Data.instNeZeroNatM _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHLean.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_hodgeTateMaps _root_.GRHLean.finite_torsionBy _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousStarLocProd _root_.GRHLean.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinPlacePlacesDividing _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAdelicLocProdO _root_.GRHLean.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHLean.instIsOpenUnitsLocProd _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHLean.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStablyUnramSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.instUnramCMFieldE _root_.GRHLean.isProper_pi _root_.GRHLean.localChart _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.CutsOutLocus.evalForms_map _root_.GRHLean.CutsOutLocus.evalForms_smul _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.IsPullbackVia _root_.GRHLean.Lift.KummerChart.JumpLattice.frobExponent _root_.GRHLean.Lift.KummerChart.JumpLattice.improvedExponent _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.below_comap _root_.GRHLean.besselGraph_fst_mem_besselS _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.iwahoriDegree _root_.GRHLean.levelGU_inf_one _root_.GRHLean.mul_mem_partialCosets_iff _root_.GRHLean.partialHecke_top_eq_zero _root_.GRHLean.placeTorsionMap_comp _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.relEval _root_.GRHLean.relLength_bot _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.star_mem_placesAboveG _root_.GRHLean.star_mem_placesDividing _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: general results applied to the objects of this proof.

This file: Levels, finite data, Weil actions and tame characters of the row lifts. Defines the
indefinite chain of theta lifts, its levels, character and equivariance law. Gradings of the spaces
Y_k and evaluated finite data for each pair. -/

noncomputable section

open _root_.Fin _root_.GRHLean.Kf MatMul _root_.GRHLean.Matrix _root_.Matrix _root_.NeZero

section

variable {P} {D : Data P P.c} (ϑ : D.TameChar) (j) (s : D.G) (N T : Type) [Fintype N] [Fintype T] {E}
  [Field E] [CMType E] (X : LevelPlaces E)

/-- The finite datum on Hom(Y_j, Y_{j+1}) named, on the vacuum, by the indicator of the block
inclusion (1;0) modulo the product of the chosen places and those of Q. -/
def Data.upsilonY := delta% vacuumDatum (D.spaceY j) (D.spaceY _) (D.𝔪 ϑ 1)
  (Pi.single (inclMatrix _ (D.inclY j)) 1)

/-- The theta kernel of the pair (Y_j, Y_{j+1}), with the characters νυ^⌊n/2⌋, νυ^⌊n'/2⌋ for the
ranks n, n' of Y_j, Y_{j+1} and ν = μ⁰_{j+1}ϑ^{j+1}. -/
abbrev Data.thetaKernelY := pairThetaKer (D.spaceY j) (D.spaceY (j + 1))
  (rankTwist (D.chainChar ϑ (j + 1)) (D.Y j)) (rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1)))

/-- Let k, k' in K₀ for Y_j, Y_{j+1} have reductions g, g' with g'(1;0) = (1;0)g at all chosen
places and places of Q. Then (k, k') multiplies `Data.upsilonY` by ∏ ψ(det g')/ψ(det g) over
these places, ψ = `Data.liftTame`. -/
lemma Data.thetaKernelY_omega_upsilonY {k k' g g'} (e : reduceFamily _ k = g) (e' :
  reduceFamily (D.levelPlaces ϑ).placeAt k' = g') (h : ∀ x, (g' x).1.submatrix id (D.inclY j) =
  inclMatrix _ (D.inclY j) * (g x).1) : (thetaKernelY ϑ j).ω ((1, k), 1, k') (upsilonY ϑ j) =
  (∏ x, liftTame ϑ j _ (g' x).1.det / liftTame ϑ j _ (g x).1.det) • upsilonY ϑ j := by
  subst_vars; simp [upsilonY, ← modDatum_vacVector]
  rw [pairWeil_modDatum_single _ _
    ((Modulus.matrix_ext_modulusResidue (D.levelPlaces ϑ).apart.1).2 fun x ↦ ?_)]
  simp [D.hasWeight_liftChar.hasWeight_rankTwist.apply_det_eq_prod (auxPair ..).apart.1
    (AuxPair.tame_eq_one _), -_root_.mul_inv_rev]; rfl
  simp [← map_inv, map_inclMatrix]
  erw [← h, ← mul_inclMatrix]; simp [reduceFamily]

/-- The datum φ ⊗ Υ on Hom(Y_j, Y_{j+1}) of lift j + 1: the joint harmonic at infinity and the
finite datum `Data.upsilonY`. -/
abbrev Data.datumY := ((D.spaceY j).hom (D.spaceY (j + 1))).integrated
  (polyVector _ (D.gridHarmonic 0 false true j false 0 j 0 _)) (upsilonY ϑ j)

/-- For j < m the datum of lift j + 1 satisfies `IsArrow` both ways: the kernel has moderate
growth, forms are rapid, the lift sends forms on Y_j to forms on Y_{j+1}, and the descent
sends conjugate forms on Y_{j+1} to conjugate forms on Y_j. -/
lemma Data.isArrow_datumY {j} (hj : j < D.m) : IsArrow (thetaKernelY ϑ j) (typeKernel (D.paramY j)
  _) (typeKernel (D.paramY _) _) (datumY ϑ j) ∧ IsArrow (thetaKernelY ϑ j).swap
  (star (typeKernel (D.paramY _) _)) (star (typeKernel (D.paramY j) _)) (datumY ϑ j) :=
  (D.paramsCorrespond_grid false _ _ _ _ rfl).isEdge_jointHarmonic.isArrow _ _ (upsilonY ..).2

/-- Lift j + 1, from forms on Y_j to forms on Y_{j+1}: the theta lift with datum `Data.datumY`,
multiplied by the index [K₀ : 𝒥_j], 𝒥_j = `Data.levelY`. -/
def Data.liftY : D.FormY j →ₗ[ℂ] D.FormY (j + 1) :=
  (stdLevelIndex (levelY ϑ j) : ℂ) • formLift (thetaKernelY ϑ j) _ _ (datumY ϑ j)

/-- The composite of the first j theta lifts along Y₀, …, Y_j for the twist ϑ, from forms of
principal level g on Y₀ to forms on Y_j. -/
def Data.liftChainY : D.principalForms (D.spaceY 0) →ₗ[ℂ] D.FormY j :=
  compUpTo (liftY ϑ) j ∘ₗ (D.principalForms _).subtype

/-- The chain of lifts ι_μ, on all forms of principal level g on Y₀. -/
def Data.ι := (Space.toAlgForm _ D.isHCParam_Y).1 ∘ₗ liftChainY ϑ _

/-- If k ∈ K₀ on Y_m is block upper triangular at all chosen places, with block 0 equal to s ∈ 𝖦
above g, then k·ι_μ y = ∏_w ∏_{l≥1} μ_{l,w}(det k_{ll}) · ι_μ(s·y). -/
lemma Data.algFormRep_iota y k g (e : reduceFamily (D.levelPlaces ϑ).placeAt k = g) (h : ∀ x, (g
  x).1.BlockTriangular (blockNumber _)) (h' : ∀ x, (g (.inl x)).1.submatrix (BlockIndex.firstBlock
  _) (BlockIndex.firstBlock _) = (s x).1) : algFormRep _ _ k.1 (ι ϑ y) = (∏ x, ∏ l : Fin _, liftTame
  ϑ l _ ((g x).1.toSquareBlock (blockNumber _) l.succ).det) • ι ϑ (D.principalRep _ s y) := by
  erw [← Space.toAlgForm_formRep D.isHCParam_Y, ← map_smul]; apply congrArg
  have a := @isArrow_datumY _ D ϑ; generalize D.m = j at *
  induction' j with j ih
  simpa [prod_univ_zero] using! (apply_liftResidue_eq y k (funext (Units.ext <| (e ▸ h') ·))).symm
  have b x l : ((g x).1.toBlocks₁₁.toSquareBlock (blockNumber j) l).det = _ :=
    (det_submatrix_equiv_self · ((g x).1.toSquareBlock (blockNumber _) l.castSucc)) (.trans
    (.ofInjective _ (Sum.inl_injective.comp (by simp))) (.subtypeEquivRight (by simp! [eq_comm])))
  have t x : (g x).1.toBlocks₁₁.BlockTriangular (blockNumber j) := by tauto
  have d x := by simpa [prod_univ_castSucc, ← b, ← by simpa using (t x).det_fintype] using (h
      x).det_fintype
  have u x := left_ne_zero_of_mul (d x ▸ (g _).det_ne_zero)
  have e' := reduceFamily_liftResidue (.mkOfDetNeZero _ <| u ·)
  erw [LinearMap.map_smul, (a .refl).1.formRep_formLift, pairWeil_integrated_fin,
    thetaKernelY_omega_upsilonY _ _ e' e fun x ↦ (eq_inclMatrix_mul_iff .inl).2
    (·.rec (by simp) fun _ _ _ ↦ h _ (castSucc_lt_last _)),
    ih _ _ e' t h' (a <| Nat.lt_succ_of_lt ·)]
  simp [prod_univ_castSucc, *, MulChar.apply_eq_zero_iff, smul_comm (Nat.cast _), mul_smul]; rfl

/-- The map ι_μ with its target restricted to the space of algebraic forms on Y_m
of level `Data.lastResLevel` and its character `Data.lastLevelChar`. -/
def Data.iotaAtLevel : D.principalForms (D.spaceY 0) →ₗ[ℂ] LevelPlaces.LevelForm _ _ (lastLevelChar
  ϑ) D.columnsY (D.lastEntry D.m) :=
  (ι ϑ).codRestrict _ fun y ↦ mem_levelSpace.2 fun k ↦ have h := (mem_levelOf.1 k.2).2
  by simpa [lastLevelChar] using! algFormRep_iota ϑ 1 y _ _ rfl (h · ⟨⟩ |>.1) fun x ↦
    (h (.inl x) ⟨⟩).2 ▸ submatrix_one_embedding _

end

variable {P} {D : Data P P.c}

/-- For a tuple y of finite adelic group elements of the Y_k, the family of finite data Υ on
Hom(Y_k, Y_{k+1}) moved by y under the twisted Weil action. -/
def Data.translatedUpsilon ϑ (y : ∀ _, _) k :=
  liftWeilFin (D.chainChar ϑ (k + 1)) (y k, y _) (upsilonY ϑ k)

end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Rows.MemberKernels
attribute [-instance] _root_.GRHLean.BaseLevel.instFiniteDimensionalComplexSubmoduleElemForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntFormsFormsOfLevel _root_.GRHLean.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHLean.Data.Pair.instHasLogUpperCastRealZOfT _root_.GRHLean.Data.hasGap_paramW _root_.GRHLean.Data.hasGap_signsY_paramW _root_.GRHLean.Data.instFactNeRingOfIntegersEHPowGbOfNat _root_.GRHLean.Data.instFiniteComplexSubmoduleElemFormERowIndexTypeKernelParamWPrincipalForms _root_.GRHLean.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHLean.Data.instIsStdERowIndexSpaceWM _root_.GRHLean.Data.instNeZeroNatB₁ _root_.GRHLean.Data.instNeZeroNatM _root_.GRHLean.Data.instNonemptyGridIndex _root_.GRHLean.Data.instNonemptyY _root_.GRHLean.Data.isStd_spaceY _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHLean.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHLean.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHLean.Grading.isFiniteMeasure_besselMeasure _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.LValueData.a_hasWeight _root_.GRHLean.LValueData.b_hasWeight _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.addCommGroupH _root_.GRHLean.finite_torsionBy _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousStarLocProd _root_.GRHLean.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHLean.instFintypeElemFinPlacePlacesDividing _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAdelicLocProdO _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenUnitsLocProd _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTraceOne𝔸f _root_.GRHLean.instUnramCMFieldE _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.localChart _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.Filling.basisScale_ne_zero _root_.GRHLean.Filling.finAdeleMat_smul _root_.GRHLean.Filling.frameScaleSq_pos _root_.GRHLean.Filling.kappa_ne_zero _root_.GRHLean.Filling.norm_selfDualChar _root_.GRHLean.Filling.ratToFin_mem_besselU _root_.GRHLean.Filling.ratToInf_apply _root_.GRHLean.Filling.realFrameGram_ratToInf _root_.GRHLean.Filling.simpleRootSum_ratToAdelic _root_.GRHLean.Filling.unipotentChar_one _root_.GRHLean.Filling.varpi_ne_zero _root_.GRHLean.Grading.J_inv_eq_gradedGram _root_.GRHLean.Grading.gradeOf_stringReversal _root_.GRHLean.Lift.KummerChart.JumpLattice.frobExponent _root_.GRHLean.Lift.KummerChart.JumpLattice.improvedExponent _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.arrowProduct_vacElem _root_.GRHLean.below_comap _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.graphSplitting _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.iwahoriDegree _root_.GRHLean.levelGU_inf_one _root_.GRHLean.mul_mem_partialCosets_iff _root_.GRHLean.partialHecke_top_eq_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.ratCoordMatrix_flipSpace _root_.GRHLean.ratCoordMatrix_onHom _root_.GRHLean.relEval _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.star_mem_placesAboveG _root_.GRHLean.star_mem_placesDividing _root_.GRHLean.toBesselH_mem _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Crude denominators and conjugate bounds for theta jets. For theta kernels between definite
unitary groups given by jets of finite sums of translates of the standard theta function, one
non-zero constant makes the values integral away from the denominators of the data and all
conjugates obey a Cauchy-type bound, and this bounds lifts, crude rows and test forms. Algebraicity
and integrality of jets of CM theta functions are known, and the crude clearing of denominators with
a Cauchy bound on conjugates is a standard computation, up to the explicit constants. Related work:
Bannai–Kobayashi, Algebraic theta functions and Eisenstein–Kronecker numbers, 2010; Kings–Sprang,
Eisenstein–Kronecker classes and integrality of critical values, 2019; Katz, p-adic L-functions for
CM fields, 1978.

Part of: Integral comparison forms seeing the twist through one number (see
New.Rows.ComparisonForms).

This file: Cauchy-type bounds for all conjugates of theta jets and Schur jets. Regular parameters
come from weights; bounds for rows and boxes. Integrality and conjugate bounds for theta kernels of
definite pairs; rational automorphy law. Point forms with prescribed residue datum: pairing, and
theta descent as a kernel. Kernel as a vector, the free level, and one class sum at that level. -/
seal Finset.univ Finset.sum Finset.prod

open _root_.NumberField.InfinitePlace _root_.RingHom _root_.ComplexConjugate _root_.GRHLean.Finset _root_.Finset _root_.Fintype MatMul _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.MeasureTheory _root_.MeasureTheory
  _root_.MvPolynomial _root_.NeZero _root_.GRHLean.Parameters _root_.Real _root_.GRHLean.Space

variable {E L N : Type} [Field E] [CMType E] [Fintype L] [Fintype N] (P : Parameters)

attribute [local grind] HasGap hcParameter diagramWeight_apply

variable {E : Type} {r n} [Field E] [CMType E] [Fintype r]
  [Fintype n] {O : AuxPair E r n} (h : Gf E n) {Y : ∀ i,
  Matrix n r (ResField (O.placeAt (.inl i)))} (hY : ∀ i, (Y i).mulVec.Injective) (e : r ↪ n)
  (L N : Type) [Fintype L] [Fintype N] {E' r' n'} {m : Type} [Field E'] [CMType E'] [Fintype r']
  [Fintype n'] [Fintype m] [WeilData E'] (O' : AuxPair E' r' n') (b)

/-- For each d some c ≠ 0 serves all kernels θ of definite pairs with Q homogeneous of degree d, qg²
∈ 𝔪, Ψ integral off q: c·θ is p-integral for p ∤ q, Q and points integral at p; for q = 1, ranks ≤
40k, d ≤ g, |σ(c·θ)| ≤ exp(x₁)MB if M bounds all conjugates of Ψ and B bounds σQ on entries ≤ g⁴.

Crude denominators and conjugate bounds for theta jets. -/
lemma exists_modKernel_integral_bound {P} (D : Data P P.c) d : ∃ c ≠ 0, ∀ {a b ea eb ψ ψ'} 𝔪 q Ψ,
  a.HasWeight ea ψ → b.HasWeight eb ψ' → ↑(q * D.gProd ^ 2) ∈ 𝔪.ideal →
  (∀ x, Ψ x ∈ integralAway q) → ∀ Q g h, (∀ c ≠ (0 : ℂ), Q.aeval (c • X ·) = c ^ d • Q) →
  let v := c * modKernelI (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h; (∀ p [Fact p.Prime] [PadicPlace p],
  p.Coprime q → g ∈ integralAbove L p → h ∈ integralAbove N p → Q ∈ (MvPolynomial.map
  embValRing.subtype).range → ‖ιₚ v‖ ≤ 1) ∧ (card L ≤ 40 * D.k → card N ≤ 40 * D.k → d ≤ D.gProd →
  q = 1 → ∀ (σ : ℂ ≃+* ℂ) (M : ℕ) B, (∀ (σ : ℂ ≃+* ℂ) x, ‖σ (Ψ x)‖ ≤ M) → (∀ z, (∀ i, ‖σ (z i)‖ ≤
  D.gProd ^ 4) → ‖σ (Q.eval z)‖ ≤ B) → ‖σ v‖ ≤ exp D.x₁ * M * B) := by
  repeat constructor
  swap; introv ha hb hk hΨ hQ v; rw [← (?_ : _ = v)]
  use fun p _ _ hp hg hh ⟨_, k⟩ ↦ norm_jet_jetSeries_le_one ?_
    (pairWeil_mem_standardData ha hb (smul_vacuumDatum_mem_standardData hk hΨ hp) hg hh) k
  rintro l n hd rfl σ M B hM hB; have := (norm_nonneg _).trans (hB 0 (by simp))
  grw [map_smul, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul,
    (P.norm_jet_le_of_isAdmissibleComb (isAdmissibleComb_vacuumDatum M
    hM) g h).1 Q d 0 this fun z R e ↦ by simpa [exp_nat_mul, field, mul_comm B, ↓hQ] using (
    comp_aeval_apply (σ.symm (exp R)⁻¹ • X ·) (aeval z) Q ▸ hB _ fun i ↦ le_of_sq_le_sq (by
      simp [field]; grw [(single_le_sum (by simp) (mem_univ i)).trans e, mul_comm]; gcongr
      nlinarith [add_one_le_exp R]; grw [hd]
      simpa [exp_log_eq_abs, bigOmega_pos.ne', ne] using D.le_of_hasLogBound) (by simp) :)]
  simp [mul_right_comm _ (M : ℝ), ← mul_assoc]
  grw [@card_eq_nat_card 𝔪.ResRing, 𝔪.card_resRing_le hk one_le, ← le_exp_of_log_le]
  simp [ne, log_mul]; norm_cast; grw [le_abs_self P.c, hd, l, n]; use D.le_of_hasLogBound
  swap; simp [↓hQ, ne, ← pairWeil_integrated_fin, ← mul_assoc]; rfl
  all_goals simp [ne]

attribute [-simp] Sum.elim_inl Sum.elim_inr

end GRHLean
end

section
-- module Solutions.GRHLean.New.Rows.LineCoordinates
attribute [-instance] _root_.GRHLean.BaseLevel.instFiniteDimensionalComplexSubmoduleElemForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntFormsFormsOfLevel _root_.GRHLean.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHLean.Data.Pair.instHasLogUpperCastRealZOfT _root_.GRHLean.Data.instFactNeRingOfIntegersEHPowGbOfNat _root_.GRHLean.Data.instNeZeroNatB₁ _root_.GRHLean.Data.instNonemptyY _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHLean.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHLean.Grading.isFiniteMeasure_besselMeasure _root_.GRHLean.LValueData.a_hasWeight _root_.GRHLean.LValueData.b_hasWeight _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAdelicLocProdO _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instUnramCMFieldE _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Part of: Twisted theta forms lie on one line (see New.Rows.LineArithmetic).

This file: Names for index sets, characters, moduli and polynomials of the comparison construction.
Column counts of the weight add up to w_j − j − ⌊(t+k−1)/2⌋. Index sets, determinant data and
coefficient vectors for the one-line identity. Degree, denominator and size of coordinates of the
determinant product in Weyl's lattice. -/
seal Finset.univ Finset.sum Finset.prod

noncomputable section

open _root_.GRHLean.Finset _root_.Finset _root_.Complex _root_.ComplexOrder _root_.Equiv _root_.Fintype _root_.GRHLean.PolyRep _root_.GRHLean.Ideal _root_.Ideal _root_.GRHLean.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHLean.LevelPlaces _root_.Sum
  _root_.GRHLean.WeilData _root_.Matrix.Module

namespace Data

variable {P} (D : Data P P.c) (ϑ : D.TameChar) (j : D.LiftIndex) (h : ℕ)

variable {D}

/-- The choices indexing the functions F♮: a matrix modulo M² with 3m rows and columns
`Data.BigIndex`, M the product of the places `Data.chosen`, and an element of `Data.LineChoice`. -/
abbrev MemberIndex :=
  Matrix D.CarrierIndex (BigIndex j) (D.untwistedModulus 2).ResRing × D.LineChoice

attribute [local grind .] reducedHalfGap auxPair rowParameter

attribute [local simp↓] card_rowIndex detRows Matrix.mul_apply inclMatrix ite_apply

open _root_.Matrix.Norms.L2Operator

end Data
end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Seesaw.PairTensorData
attribute [-instance] _root_.GRHLean.BaseLevel.instFiniteDimensionalComplexSubmoduleElemForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntFormsFormsOfLevel _root_.GRHLean.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHLean.Data.Pair.instHasLogUpperCastRealZOfT _root_.GRHLean.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHLean.Filling.instFintypeClasses _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHLean.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAdelicLocProdO _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instUnramCMFieldE _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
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

/-- The order of the general linear group over the residue ring of `Data.triangleModulus`, of the
rank of the space at node (0, n) of grid z. -/
abbrev triangleOrder z ϑ n := Fintype.card (GL (D.GridIndex z 0 n) (D.triangleModulus z ϑ).ResRing)

end Data

end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Exchange.TriangleLevelExponent
attribute [-instance] _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instUnramCMFieldE _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: size bookkeeping for the data of this proof.

Also holds known results stated on this proof's data: Critical Hecke L-values of CM fields as
squared norms of theta lifts from U(1) (known result; see Lib.SiegelWeil.RallisInner.SharpData).

Also holds known results stated on this proof's data: Integral group-ring elements interpolating
twisted Hecke L-values, with norm relations (known result; see New.Selmer.ValueFamilies).

This file: Integrality of the lift; integral group-ring element interpolating tame twists of
L-values. Normalised squared norm of a character's theta lift is constant times Hecke L-value.
Exchange constant for a twist rewritten through L-value ratios and conductor norms. Spaces and
characters of the triangle of lifts. -/

open _root_.Circle _root_.Complex _root_.GRHLean.Finset _root_.Finset _root_.Fintype _root_.GRHLean.LValueData _root_.GRHLean.Parameters _root_.GRHLean.LevelPlaces

variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}

namespace Data

variable (p)

instance instNeZeroNatCondB₁OfNat (D : Data P P.c) (z) : NeZero (cond z D.b₁ 1) := z.rec .one D.instNeZeroNatB₁
end Data

end GRHLean
end

section
-- module Solutions.GRHLean.New.Exchange.TriangleArrows
attribute [-instance] _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instUnramCMFieldE _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Injectivity and norm of a chain of theta lifts. The chain of m theta lifts from U(Y_0) to the
definite U(Y_m), mostly outside the range of Rallis's formula, is injective at level g, and on rows
its Gram determinant is the product of the determinants of m Hecke-type operators times a power of
one scalar that costs little height at the chosen twists. Norm and injectivity of one cuspidal theta
lift, also below Weil's range, are known. Related work: Gan–Qiu–Takeda, Regularized Siegel–Weil
formula and Rallis inner product formula (Thm 1.3), 2014; Bruinier–Funke, Injectivity of the
Kudla–Millson lift, 2010; He, Compositions of theta correspondences, 2005.

Set-up for this proof: general results applied to the objects of this proof.

This file: The lifts and descents of the data form a triangle with two laws. -/

noncomputable section

open _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.GRHLean.Matrix _root_.Matrix _root_.Complex _root_.ComplexConjugate _root_.Fintype _root_.GRHLean.LinearMap _root_.LinearMap


open _root_.GRHLean.WeilData _root_.GRHLean.Space _root_.GRHLean.Modulus _root_.ComplexInnerProductSpace
variable {E N N'} [Field E] [CMType E] [WeilData E] [Fintype N] [Fintype N'] {s s'}
  (S : Space E N s) (T : Space E N' s') {I} {a : I → _} {P} (D : Data P P.c) (z ϑ i n)

namespace Data

seal U w Int.add instInv

/-- The space of forms on the hermitian space at position (i, n) of the triangle whose type has
the doubled parameter `Data.gridParam` z i 0 n. -/
abbrev TriForm := (D.gridSpace i ..).Form (typeKernel (D.gridParam z i 0 n) _)

attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

end Data
end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Filling.PoincareSeries
attribute [-instance] _root_.GRHLean.BaseLevel.instFiniteDimensionalComplexSubmoduleElemForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntFormsFormsOfLevel _root_.GRHLean.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHLean.IsHermitianAction.instFintypeMulKernel _root_.GRHLean.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHLean.Level.isMulRightInvariant_groupMeasure _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHLean.PeriodMap.isAppellHumbert_periodLattice _root_.GRHLean.ThetaObject.smoothOfRelativeDimension _root_.GRHLean.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHLean.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHLean.addCommGroupH _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousStarLocProd _root_.GRHLean.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHLean.instFintypeCosets _root_.GRHLean.instFintypeElemFinPlacePlacesDividing _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAdelicLocProdO _root_.GRHLean.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexLevel _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsOpenUnitsLocProd _root_.GRHLean.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHLean.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStablyUnramSubtypeΩMemIntermediateFieldStepField _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.isProper_pi _root_.GRHLean.localChart _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.Gauge.one_le_Lambda _root_.GRHLean.IntegralPlace.IsStdLevel.gauge _root_.GRHLean.Level.floorMeasure_top _root_.GRHLean.Level.floorWeight_mul_left _root_.GRHLean.Level.floorWeight_ne_zero_and_ne_top _root_.GRHLean.Level.invWeight_mul _root_.GRHLean.Level.isNear_mul_iff _root_.GRHLean.Level.unipotentMass_ne_zero_and_ne_top _root_.GRHLean.Level.upperMeasure _root_.GRHLean.Level.volume_floorValues_ne_zero_ne_top _root_.GRHLean.Lift.KummerChart.JumpLattice.frobExponent _root_.GRHLean.Lift.KummerChart.JumpLattice.improvedExponent _root_.GRHLean.PeriodMap.mem_latticeOver _root_.GRHLean.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHLean.PeriodMap.torsionLift_zero _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleNorm_adeleNorm _root_.GRHLean.adeleOfLocal_mem_integralOff _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.below_comap _root_.GRHLean.conjAtSplit_mem_GU _root_.GRHLean.conjAtSplit_unitary _root_.GRHLean.dualComponent_conjAtSplit _root_.GRHLean.evalAt_conjAtSplit _root_.GRHLean.frameTorsionClass_ratLift _root_.GRHLean.intAdeleMap_iterate _root_.GRHLean.iwahoriDegree _root_.GRHLean.levelGU_inf_one _root_.GRHLean.mul_mem_partialCosets_iff _root_.GRHLean.partialHecke_top_eq_zero _root_.GRHLean.polarisationForm_toRealVectors _root_.GRHLean.relEval _root_.GRHLean.star_evalPlaces _root_.GRHLean.star_mem_placesAbove _root_.GRHLean.star_mem_placesAboveG _root_.GRHLean.star_mem_placesDividing _root_.GRHLean.translatePairing _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: dictionaries between two encodings of the same objects.

Also holds known results stated on this proof's data: Poincaré series along a Bessel subgroup,
unfolding; unipotent strong approximation (known result; see Lib.Adelic.Poincare.BesselSubgroup).

This file: Poincaré series from cut-off Bessel function: convergence, being a form, unfolding, inner
products. -/

noncomputable section

open _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.GRHLean.Matrix _root_.Matrix _root_.Complex _root_.GRHLean.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHLean.Finset _root_.Finset _root_.PiLp

namespace Filling

variable {E 𝔰 ε} [Field E] [CMType E] [p : Frame 𝔰 ε] (S : Filling E 𝔰) (V :
  Space E _ ε)

namespace Fits

variable {S V l kw Y η} (X : S.Fits V l kw Y η) (a a' : S.Classes × S.BesselCoord)
  (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : _root_.GRHLean.G E ε)
attribute [local simp] mul_assoc termPosition Set.subset_def map_splitGram_ratMiddle

variable {X} [S.IsAdmissible]

attribute [local simp] _root_.GRHLean.Filling.Fits.poincare
/-- For a = (c, i) and adelic y, the sum over u ∈ 𝖴_c(g) of the cut-off function of a at uy
equals W_i(y_∞) if h_c⁻¹ η f(y_f) ∈ K(g), and 0 otherwise; f = `Filling.Fits.finiteEquiv`. -/
lemma tsum_cutBessel_classUnip [StablyUnram E] : ∑' u : S.classUnip a.1,
  X.cutBessel a (X.ratEquiv u * g) = if (S.h a.1)⁻¹ * (S.inclHFin η * X.finiteEquiv g.2)
  ∈ S.principalLevel then S.besselFn (X.realHomeo g.1) a.2 else 0 := by
  convert tsum_toReal_smul_of_tsum_eq_one (S.tsum_classCutoff_eq_one _ (X.realHomeo g.1)) _ with u
  simp [cutBessel_ratEquiv_mul, besselFn_mul_of_mem_classUnip,
    ← S.principalLevel.mul_mem_cancel_left u.2.2 (y := _ * (_ * X.finiteEquiv _))]

/-- The sum over γ ∈ Γ of |`cutBessel` a (γg)| is bounded uniformly in g.

Known result: Poincaré series along a Bessel subgroup, unfolding; unipotent strong
approximation. -/
lemma tsum_cutBessel_le [StablyUnram E] :
    ∃ M : NNReal, ∀ g, ∑' γ : V.Γ, ‖X.cutBessel a (γ * g)‖ₑ ≤ M :=
  ((amplitudeAbs_lt_top_and_cut_le .univ a.1 1).1 _).1.imp fun _ h g ↦ by
  choose! δ d using
    @id (∃ γ, (S.h a.1)⁻¹ * (S.ratToFin γ * (S.inclHFin η * X.finiteEquiv g.2)) ∈ S.principalLevel)
  grw [← h (S.ratToInf δ * X.realHomeo g.1), ← ((Equiv.divLeft δ).symm.trans X.ratEquiv.1).tsum_eq,
    ← tsum_subtype_eq_of_support_subset]; gcongr; all_goals simp [cutBessel_ratEquiv_mul, -map_mul,
    besselFn]
  split; grw [← real_smul, enorm_toReal_smul_le]; simp [enorm]; grw [nnnorm_apply_le]; simp
  use fun _ _ e _ _ ↦ (mul_mem (d ⟨_, e⟩) (inv_mem e)).imp (by simp)

end Fits
end Filling
end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Rows.RowVolume
attribute [-instance] _root_.GRHLean.BaseLevel.instFiniteDimensionalComplexSubmoduleElemForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntFormsFormsOfLevel _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: The rows repay the cost of the idle directions (see New.Rows.LiftVolumeHeight).

This file: Volume of the chain on rows factors into volumes of single lifts. -/

open _root_.GRHLean.Finset _root_.Finset Fint _root_.GRHLean.LinearMap _root_.LinearMap _root_.Module

variable {U V} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] {P} (D : Data P P.c)

/-- The lift Θ_ϑ: the composite `Data.iotaAtLevel` of the m theta lifts for the twist ϑ, restricted
to the rows. -/
noncomputable abbrev Data.Θ (ϑ : D.MFoldTwist) := D.iotaAtLevel ϑ ∘ₗ D.rows.subtype

end GRHLean
end

section
-- module Solutions.GRHLean.New.Selmer.AptTupleDefs
attribute [-instance] _root_.GRHLean.BaseLevel.instFiniteDimensionalComplexSubmoduleElemForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntFormsFormsOfLevel _root_.GRHLean.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHLean.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHLean.Lift.DiagTensor.instModule _root_.GRHLean.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHLean.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHLean.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHLean.Lift.KummerChart.instFintypeLetter _root_.GRHLean.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHLean.Lift.instCoeSortGalLatticeType _root_.GRHLean.Lift.instFinitePadicIntCarrier _root_.GRHLean.Lift.instFreePadicIntCarrier _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.instAlgebraEllAdicIntegersComplex _root_.GRHLean.instIsAdelicLocProdO _root_.GRHLean.instMulActionPlaceAboveS _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Part of: Galois representations of theta lifts: irreducible block plus string (see
New.Selmer.RowsExist).

This file: here (unlike New.Rows, New.Columns, where they are forms) a column is a conjugate
self-dual ℓ-adic representation with prescribed jumps, unramified off S and ℓg, and a row is one
with S empty whose lattices span all matrices. Also the Selmer length bound and the unit cr_ℓ.
Apt labels, idempotents, normalising character, labelled columns, row-plus-string predicate. -/

noncomputable section

variable {ℓ} [ThePrime ℓ] {P} (D : Data P P.c) [PadicIso ℓ] {n} [Fintype n] (t)
  (J : (D.E →+* ℂ) → Multiset ℤ) (ψ : AbsGal D →* PadicAlgCl ℓ) (S) (R : GalRep ℓ D.E n)

open _root_.Polynomial _root_.Fintype _root_.GRHLean.Set _root_.Set _root_.GRHLean.AlgHeckeChar _root_.GRHLean.AutChar
variable {ℓ : _} [ThePrime ℓ] {P : _} {D : Data P P.c} [PadicIso ℓ] {r} {n : _} {m} [Fintype r] [Fintype
  n] [Fintype m] (O : AuxPair D.E r n) (k) (J : _) (c : ∀ i, (ResField (O.chosenPlace i))[X]) (S :
  _) (z) (R : _)

/-- The endomorphism of the space of forms given by the action of the group-algebra idempotent
attached to the tuple of labels c. -/
abbrev tupleProj := O.groupAlgAction (tupleIdem r c)

end

end GRHLean
end

section
-- module Solutions.GRHLean.New.Selmer.HeckeStableSubspaces
attribute [-instance] _root_.GRHLean.BaseLevel.instFiniteDimensionalComplexSubmoduleElemForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntFormsFormsOfLevel _root_.GRHLean.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHLean.Filling.instFintypeGRes _root_.GRHLean.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHLean.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHLean.Lift.DiagTensor.instModule _root_.GRHLean.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHLean.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHLean.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHLean.Lift.KummerChart.instFintypeLetter _root_.GRHLean.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHLean.Lift.instCoeSortGalLatticeType _root_.GRHLean.Lift.instFinitePadicIntCarrier _root_.GRHLean.Lift.instFreePadicIntCarrier _root_.GRHLean.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHLean.instIsAdelicLocProdO _root_.GRHLean.instMulActionPlaceAboveS _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instStarRingLocProd
attribute [-simp] _root_.GRHLean.Lift.DiagTensor.map_mk _root_.GRHLean.Lift.DiagTensor.pair_mk _root_.GRHLean.Lift.DiagTensor.smul_mk _root_.GRHLean.Lift.FrobGroup.snd_inr _root_.GRHLean.Lift.FrobGroup.snd_φ _root_.GRHLean.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHLean.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHLean.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHLean.Lift.KummerChart.JumpLattice.frobExponent _root_.GRHLean.Lift.KummerChart.JumpLattice.improvedExponent _root_.GRHLean.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHLean.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHLean.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHLean.Lift.KummerChart.Letter.stepBack _root_.GRHLean.Lift.KummerChart.coord₀_one _root_.GRHLean.Lift.phiInvToBdR_eq_zero_iff _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.intDiagonal _root_.GRHLean.star_evalPlaces
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! This file: the auxiliary pairs have apt labels; representations attached to eigenforms are
conjugate self-dual, and local conditions pass to the conjugate place; a Hecke-stable space of forms
has a Hecke-stable complement and is spanned by its isotypic vectors.

Also holds known results stated on this proof's data: Potentially crystalline representations,
Hodge–Tate weights, Weil–Deligne Frobenius (known result; see
Lib.PadicHodge.Crystalline.RegularityFrobenius).

Also holds known results stated on this proof's data: Galois representations attached to forms on
definite unitary groups (known result; see Lib.GaloisRep.Main.AvatarCompatibility). -/

open _root_.GRHLean.Finset _root_.Finset Fint _root_.Fintype _root_.GRHLean.Matrix _root_.Matrix _root_.NumberField _root_.Polynomial _root_.Submodule _root_.GRHLean.LevelPlaces.LevelForm

variable {P} (D' : Data P P.c) (ϑ' : D'.Twist) {D : Data P P.c} (ϑ : D.Twist) {p : D.Pair} {j} (H :
  p.IsRankOne j) {r n} [Fintype r] [Fintype n] {O : AuxPair D.E r n} {Z : Submodule ℂ O.FormV}

attribute [local simp] Units.ext_iff Units.smul_def cycInv in
/-- Let R satisfy `IsConjSelfDual` for j and `IsFiniteTypeAt` at the conjugate of A. Then it
satisfies `IsFiniteTypeAt` at A, the jumps of weight κ and rank j pass to A, and a polynomial
killing inertial s at the conjugate kills (s⁻¹)^c at A. -/
lemma local_clauses_of_conjPlace {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {R : GalRep ℓ D.E r} {A :
  ClosurePlace} (hd : IsConjSelfDual j R) (hf : IsFiniteTypeAt R (conjPlace A)) : IsFiniteTypeAt R A
  ∧ (∀ κ, HasJumpsAt R (conjPlace A) (jumps κ j) → HasJumpsAt R A (jumps κ j)) ∧ ∀ s ∈ inertiaGroup
  _ (conjPlace A), ∀ Q, PolyKillsAt R (conjPlace A) s Q → PolyKillsAt R A (conjGal s⁻¹) Q := by
  let r' := twistByChar (cycCharIn _ Ω ℓ ^ j.pred)⁻¹ (.mk' (transposeGL <| R ·⁻¹) (by simp))
  choose P h using (.twist (fun x hx h ↦ transpose_injective (hd.2 _ (span_mono (by simp [-map_inv])
    (apply_mem_span_image_of_mem_span (transposeLinearEquiv ..).1 hx))
    (by simpa [← trace_transpose_mul x] using h ·⁻¹))) _ :
    IsTraceNondeg r').exists_conj_of_trace_eq _ (.id ..)
    (hd.2.comp conjGal ⟨fun _ _ _ ↦ ⟨_, conjGal_conjGal _⟩⟩).hasSemiprimeSpan (by simp [hd.3])
  choose a b d using local_clauses_of_retract cmConj starRingAut.toRingHom (by simp)
    (by simp [conjGal]) (Homeomorph.mk
    ⟨_, _, conjGal_conjGal, conjGal_conjGal⟩).isOpenEmbedding Filter.univ_mem (fun g _ ↦ h g) P.4
  choose z q t using fun [H : PadicPlaceEmbedding D.E (conjPlace A) ℓ] ↦
    (fun e ↦ And.intro (jump_eq_of_pairing (σ := decompRep r' _) hf.2 (dotProductEquiv ..) (-j.pred)
    e (γ := ·) (u := ·)) (hf.2.of_pairing le_rfl _ _ e)) (by simp [r', H.cyclotomicGp_eq_cycChar,
    mulVec_transpose, ← dotProduct_mulVec, @Algebra.smul_def ℤ_[ℓ]])
  refine ⟨a ⟨(hf.1 · |>.mono fun s b h ↦ by simp [b h, cycChar_of_mem_inertiaGroup ℓ h ‹_›]), @q⟩,
    fun κ h ↦ b P.3 fun H γ τ hτ u ↦ ?_, fun s hs Q h ↦ d _ ⟨⟩ ⟨fun l ↦ ?_, @fun H _ n w ↦ ?_⟩⟩
  erw [@z H, ← h hτ]
  simp [jumps, Multiset.count_map, conjPlace]
  erw [← IsCMField.isConj_complexConj]
  clear * -; congr! 2
  grind [Φ_eq_or, InfinitePlace.mk_conjugate_eq, Multiset.mem_range]
  simpa [cycChar_of_mem_inertiaGroup ℓ hs l, aeval_eq_sum_range,
    transpose_sum] using congr($(h.1 l)ᵀ)
  cases (ℓ.pow_right_inj Fact.out).1 (w.eq_pow_of_isFrob (H.isWeilPair_zero_iff.2 (inv_mem hs)))
  apply @t H _ _ w.inv (@h.2 H _ _ w.inv)

end GRHLean
end


