-- Prove2me | Definitions.hex_02.hex_a3.Def_GRHPackT332
-- name    : GRHPackT332
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-11T07:07:19.169794+00:00
-- url     : https://prove2.me/theorems/02a392ca-4cb0-5116-9c18-da8eb662b9f2
-- title:
--   Definitions bundle GRHPackT332 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHPack.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHPack.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHPack). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 30 declarations of that development: 19 definitions, 1 instance and 10 theorems. The definitions and types are `GRHPack.AuxPair.Lifts`, `GRHPack.AuxPair.chosenGLRep`, `GRHPack.AuxPair.conjKernel`, `GRHPack.AuxPair.formAction`, `GRHPack.AuxPair.heckePolyOnForms`, `GRHPack.AuxPair.levelIndicator`, `GRHPack.AuxPair.testValue`, `GRHPack.AuxPair.θ`, `GRHPack.Data.Column`, `GRHPack.Data.Translations`, `GRHPack.Data.borderU`, `GRHPack.Data.branchExp`, `GRHPack.Data.branching`, `GRHPack.Data.chainComb`, `GRHPack.Data.lastIndexEquiv`, `GRHPack.Data.translateDatum`, `GRHPack.LevelPlaces.TwistGL`, `GRHPack.Parameters.intVacuum`, `GRHPack.isometrySplitting`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.ProjectiveLine.NormalizationPullback`, `Lib.Cohomology.SmoothBaseChange.SmoothBaseChange`, `Lib.SiegelWeil.Formula.SiegelSets`, `Lib.SiegelWeil.Formula.ZeroTermHeight`, `New.Columns.ColumnDefs`, `New.Curve.IntegralVacuum`, `New.Data.ChosenPlaceLevels`, `New.Exchange.CrudeModularData`, `New.Forms.AuxiliaryPair`, `New.Rows.StackedDeterminants`.
--
--   **Imports.** It imports the bundles `GRHPackT320` and `GRHPackT322` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHPackT341`, `GRHPackT342`, `GRHPackT343`, `GRHPackT344`, `GRHPackT345`, `GRHPackT346`, `GRHPackT347`, `GRHPackT348`, `GRHPackT349` and `GRHPackT350`; the statements `GRHPack.AuxPair.descentsVanish_of_reflectionSum`, `GRHPack.AuxPair.lift_auxDatum_eq_lift_modDatum`, `GRHPack.DividedSplitting.stdClassSum_inner_productForm_eq_zero`, `GRHPack.LValueData.inner_trivialLift`, `GRHPack.LValueData.theta_eq_inner_kernelForm`, `GRHPack.descentsVanish_hypSum` and `GRHPack.stdClassSum_period_eq_zero`; the proofs of `GRHPack.AuxPair.descentsVanish_of_reflectionSum`, `GRHPack.LValueData.inner_trivialLift` and `GRHPack.LValueData.theta_eq_inner_kernelForm`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLeanT332 (28797717-6360-569f-b0a0-29e16d3ab0be).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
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
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Under.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Defs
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
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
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
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Monoid.Unbundled.Units
import Mathlib.Algebra.Order.PUnit
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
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
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Semireal.Defs
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.PointsPi
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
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
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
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
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.RCLike.Inner
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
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
import Mathlib.CategoryTheory.Limits.Lattice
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
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Num.Lemmas
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Defs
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
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsPerfectClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.PartitionOfUnity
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
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.KleinFour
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
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PID
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.SModEq.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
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
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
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
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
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
import Mathlib.RingTheory.Discriminant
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
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Finsupp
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
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.IsGaloisGroup.Defs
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
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Perfection
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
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
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Prime.IsOpenComapC
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Teichmuller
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
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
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
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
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
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.LocallyConstant
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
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
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.VectorBundle.Basic
import Definitions.hex_c2.hex_9e.Def_GRHPackT320
import Definitions.hex_7b.hex_a3.Def_GRHPackT322

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.Cohomology.ProjectiveLine.NormalizationPullback
attribute [-instance] _root_.GRHPack.Data.instFintypeChosenPlace _root_.GRHPack.Filling.instFintypeGRes _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Modulus.instFintypeResRing _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.adeleAlgebra _root_.GRHPack.finite_torsionBy _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroMeasureQms _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNontrivial𝔸f _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.HodgeH.map_zero _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.affineSpace.snoc _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detCochain _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pi_comp_detCocycle _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Known result: The Kummer sequence, the Chern class of O(1) and the projective line formula
(tilted O/p coefficients). Here the formula H(P¹×S) = H(S) ⊕ H(S)·η is given in Leray–Hirsch form
for a coefficient theory on test rings. For tilted O/p coefficients it comes from the perfected
projective line, glued from two perfect discs. Source: SGA 4½; SGA 5 VII (Jouanolou); Milne, Étale
Cohomology VI.10; Scholze, p-adic Hodge theory for rigid-analytic varieties.

Comparison of cohomology theories by duality, using a diagonal kernel on products of P¹. For torsion
coefficient theories in which the projective line is computed, a class supported on the diagonal of
(P¹)^d carries finiteness and comparison from the point to standard étale charts over affine space.
Source: for the known theorems, SGA 4, SGA 4½ Finitude/Dualité; Faltings, Scholze primitive
comparison; the route is in the spirit of Dold–Puppe dualisability.

Part of: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles (known
result; see Lib.Cohomology.PointClass.GaloisRep).

This file: Projective line formula for tilted O/p coefficients via a left inverse of cup with η.
Projective line formula for mod-l cohomology over bases mapping to fields or C_p. Loci keeping
coincidences among finitely many maps to a proper functor form a cover. Comparison property for
opens of affine space in (P¹)^d and standard étale charts. Pull-back along a finite linear
projection to projective space is injective (transfer). -/
seal CategoryTheory.Abelian.Ext CategoryTheory.Abelian.Ext.instAddCommGroup
  CategoryTheory.Abelian.Ext.comp CategoryTheory.Abelian.Ext.mk₀ CategoryTheory.Abelian.Ext.homEquiv
  CategoryTheory.Abelian.Ext.mapExactFunctor

noncomputable section

namespace ComparedTheory
open _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.CommAlgCat _root_.Finsupp _root_.GRHPack.Ideal _root_.Ideal _root_.GRHPack.TotalH _root_.CategoryTheory.MonoidalCategory

open _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHPack.Finset _root_.Finset _root_.IsLocalRing _root_.GRHPack.projLine _root_.GRHPack.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHPack.relFreeAb

open _root_.Polynomial hiding comp

set_option backward.isDefEq.respectTransparency false

variable {Γ} [Category Γ] {ℓ d} {A B R T : Type} [CommRing A] {g : Γ ⥤ TestOver A} [CommRing B]
  [CommRing R] {E Y : TestOver A ⥤ Type 1} {U V : Subfunctor Y} [CommRing T] [Algebra A T]
  (e : MvPolynomial (Fin d) A ≃ₐ[A] T)

variable [InvertsPrime A ℓ] (D : ComparedTheory g)

variable (L : D.IsGood (relFreeAb IdealFamily.ofMaximalIdeal.topLocus)) [Algebra A R] (P :
  StandardEtalePair R)

open _root_.AdjoinRoot _root_.Ideal.Quotient _root_.GRHPack.testSpec _root_.Finsupp

include L

/-- Let O be the locus where 𝔪_A generates the unit ideal, R[X] ≅ A[X_1,…,X_d], and (f, g) a
standard étale pair over R. If `ComparedTheory.IsGood` holds for ℤ[pt]/ℤ[O], it holds for
ℤ[Y]/ℤ[Y × O], Y = Spec (R[X]/f)[1/g].

Step in comparing cohomology theories by duality, using a diagonal kernel on products of P¹. -/
lemma isGood_standard_etale (e : MvPolynomial (Fin d) A ≃ₐ[A] R[X]) :
  D.IsGood (relFreeAb (offClosedFibre (testUnitLocus (AdjoinRoot.mk P.f P.g)).toFunctor)) := by
  let v : (rootPairs P).toFunctor ⟶ _ ⊗ projLineAlong (𝟭 (TestOver A)) :=
    ⟨fun c ↦ ↾fun ⟨(w, ψ), _⟩ ↦ (w, affinePt (asAlgHom ψ.1 X - asAlgHom w.1 (root _))),
    fun _ _ f ↦ congr(↾fun _ ↦ (_, $(by erw [map_affinePt, map_sub]; rfl)))⟩
  have n c : (⇑(v c)).Injective := fun ⟨⟨_, ⟨_⟩, _⟩, _, j⟩ ⟨_, _, i⟩ e ↦ by
    cases congr($e.1); congr; simp; ext; simp [j, ← i]
    simpa [j, ← i] using affinePt_injective congr($e.2)
  refine D.isGood_of_prod_projLine (Iff.mp (D.isGood_iff_of_locally_bijective v fun c ⟨w, (q :
    projLine (.of c.1))⟩ m M ↦ by_cases (fun h : (unimodularRow
    q).1 ∈ m ↦ (exists_idempotent_dvd_of_notMem c.2.2 M (g := (unimodularRow q).2) (fun _ ↦ by
    simp_all [unimodularRow, ← eq_zero_iff_mem])).elim fun ε ⟨n, i, z, l⟩ ↦
    exists_notMem_of_rootPairs _ (aevalTower ((asAlgHom w.1).comp (ofAlgHom ..)) (asAlgHom w.1
    (root _) + z * (unimodularRow q).1)) (.inl w.2) n (m.mul_mem_left z h) fun _ f _ _ u k ↦ .inl
    ⟨⟨_, k⟩, congrArg _ (affinePt_eq_map _ _ _ (by
    simpa [mul_assoc, asAlgHom, l] using! congr($(u.mul_eq_left.1 (i.map
    _)) * _).symm))⟩) (⟨_, ·, fun _ _ ↦ .inr ∘ .inr ∘ isUnit_unimodularRow_map _ _⟩)) (cast
    (by congr 2 with c ψ; exact .or .rfl (ψ.2.1.isUnit_iff.trans (.symm
    isUnit_unimodularRow_affinePt_iff))) ((D.isGood_iff_of_locally_bijective (U :=
    (offClosedFibre _ ⊔ testUnitLocus P.f).preimage (ι _)) ((rootPairs P).ι ≫ snd ..) (fun c ψ m M ↦
    by_cases (fun k ↦ (c.2.exists_root_map_eq (P.monic_f.map _) (by erw [eval₂_map, ← hom_eval₂,
    ← hom_eval₂, eval₂_C_X, eq_zero_iff_mem.2 k])).elim fun y e ↦ exists_notMem_of_rootPairs
    (liftAlgHom _ ((asAlgHom ψ.1).comp CAlgHom) y ((eval₂_eq_eval_map _).trans e.1)) _ (.inr ψ.2)
    m.one_notMem (Ideal.Quotient.eq.1 e.2.symm) fun _ _ _ _ _ k ↦ .inl ⟨⟨_, k⟩, rfl⟩)
    (⟨_, ·, by tauto⟩)) fun c ⟨⟨⟨(w, ψ), a, j⟩, (χ, _), b, i⟩, rfl⟩ m M ↦ by_cases (fun n ↦
    exists_notMem_of_rootPairs _ ((asAlgHom w.1).comp (.restrictScalars A (mkₐ _))) (.inl χ.2)
    m.one_notMem (m.mem_of_dvd (b.dvd.sub a.dvd) n) fun _ _ _ _ _ k ↦ congr(relFreeAb.mk _ ⟨(⟨⟨ofHom
    $(by ext; exacts [(k.2 _).symm, by simpa [asAlgHom] using! k.1.dvd])⟩, _⟩, _), _⟩)) (⟨_, ·,
    fun _ _ h ↦ .trans (relFreeAb.mk_eq_zero (.inr h)) (.symm (relFreeAb.mk_eq_zero (.inr h)))⟩)).2
    (Eq.mpr ?_ (D.isGood_of_shortExact (shortExact_triple ((testUnitLocus P.g).ι ≫ affineToLines e)
    _).2 (D.isGood_principal_open e L (P.g * P.f)) (cast ?_ (D.isGood_principal_open e L P.g)))))))
    <;> congr 2 with _ <;> simp [range_comp, (injective_of_mono _).eq_iff, testUnitLocus] <;> grind

end ComparedTheory

end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.Cohomology.SmoothBaseChange.SmoothBaseChange
attribute [-instance] _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Data.instFintypeChosenPlace _root_.GRHPack.Filling.instFintypeGRes _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Modulus.instFintypeResRing _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.adeleAlgebra _root_.GRHPack.finite_torsionBy _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNonemptyWeylIndex _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.HodgeH.map_zero _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.affineSpace.snoc _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.detCochain _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pi_comp_detCocycle _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Known result: Smooth base change, stating that restriction to the generic fibre is bijective on
cohomology. Here it is proved for schemes covered by finitely many pieces étale over tori, not
assumed proper, over the valuation ring of a place above p of an algebraic closure of Q, with
constant coefficients F_ℓ and ℓ invertible. It is deduced from proper base change and duality on
products of projective lines. Source: Artin, SGA 4 Exp. XV 2.1, XVI 1.2 (1973); Stacks Project Tag
0EYQ; for the route through the class of the diagonal Zavyalov, Poincaré duality in abstract
6-functor formalisms (arXiv 2301.03821) and Li-Reinecke-Zavyalov (arXiv 2410.08200).

Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Duality comparison globalised; smooth schemes over valuation rings keep cohomology on the
generic fibre. -/

open _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.ObjectProperty _root_.GRHPack.Function _root_.Function _root_.GRHPack.Ideal _root_.Ideal _root_.AlgebraicGeometry.Ideal _root_.nonZeroDivisors _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra
  _root_.PrimeSpectrum _root_.AlgebraicGeometry.PrimeSpectrum _root_.CommRingCat _root_.Set _root_.Localization _root_.CategoryTheory.Localization _root_.GRHPack.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Algebra.IsSmoothAt _root_.GRHPack.Comparison
set_option backward.isDefEq.respectTransparency false

section

variable {C} [Category C] {ℓ A} [CommRing A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A}
  (D : ComparedTheory g)

lemma ComparedTheory.mem_of_isClosedClass_of_isCharting [PreValuationRing A] {P} (c : IsClosedClass
  P) (b : ∀ {X}, P (freeAb X) ↔ D.IsGood (relFreeAb (offClosedFibre X))) {k} [CommRing k] [Algebra k
  A] {X} (T : ∃ V, @IsCharting k _ X V) (h : P (freeAb (reprBy (.ofSelf A)))) : P (freeAb ((ι _ ⋙
  restrictAlg k A) ⋙ X)) := T.elim fun V T ↦ b.2 ((D.isGood_iff_of_locally_bijective (V.whisker _).ι
  (T.1.whisker _ · · · · |>.imp (by simp; tauto))).1 (b.1 (T.2 _ (c.comap (restrictAlong _)) fun e
  _ ↦ ((c.comap (restrictAlong _)).of_bijective _ (pointMap_algBaseChange_unit_bijective _) (by
  choose a n d _ _ k using (exists_isStandardEtale_mvPolynomial (R := A) (p := @asIdeal (A ⊗[k] e.R)
    _ ·))
  have ⟨s, e⟩ := finite_cover_nhds (isOpen_basicOpen.mem_nhds ∘' n)
  exact b.2 ((D.isGood_iff_of_locally_bijective (⨆ p : s, testUnitLocus (a p)).ι fun c φ m M ↦
    (iUnion₂_eq_univ_iff.1 e (comap φ.1.1.1 ⟨m, M.isPrime⟩)).elim fun _ ↦ (⟨_, ·.2, by aesop⟩)).1
    (b.1 (c.freeAb_iSup {testUnitLocus (a p * f) | (p) (f)} (fun | _, ⟨p, f, rfl⟩ => ((fun x ↦ (k
    p).of_isLocalizationAway (Sₛ := Away x) x) (algebraMap _ _ f)).1.elim fun P ↦ ⟨(c.iff_of_isIso
    (freeAb.map ((testUnitLocus.nonempty_iso_away _).some.2 ≫ (ι _).whiskerLeft (reprMap
    (CommAlgCat.isoMk ((P.equivRing.trans P.equivAwayAdjoinRoot).restrictScalars A)).1) ≫
    (testUnitLocus.nonempty_iso_away _ _).some.1))).1 (b.2 (D.isGood_standard_etale
    (b.1 (c.of_bijective _ pointMap_ofSelf_bijective h)) _ (MvPolynomial.finSuccEquiv ..))), fun _
    ⟨q, g, _⟩ ↦ ⟨p, f * a q * g, by aesop (add simp testUnitLocus)⟩⟩) (⟨·, 1, by simp⟩))))) :))))

end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.SiegelWeil.Formula.ZeroTermHeight
attribute [-instance] _root_.GRHPack.Data.instFintypeChosenPlace _root_.GRHPack.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHPack.Filling.instFintypeClasses _root_.GRHPack.Filling.instFintypeGRes _root_.GRHPack.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHPack.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHPack.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHPack.Grading.isFiniteMeasure_besselMeasure _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHPack.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHPack.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHPack.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.Parameters.instWeilDataE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHPack.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instTraceOne𝔸f _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p
attribute [-simp] _root_.GRHPack.AuxPair.fockDatum _root_.GRHPack.AuxPair.tensorPoly_vecMulVec _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.Filling.basisScale_ne_zero _root_.GRHPack.Filling.finAdeleMat_smul _root_.GRHPack.Filling.frameScaleSq_pos _root_.GRHPack.Filling.kappa_ne_zero _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.Filling.varpi_ne_zero _root_.GRHPack.Grading.J_inv_eq_gradedGram _root_.GRHPack.Grading.gradeOf_inl _root_.GRHPack.Grading.gradeOf_inr _root_.GRHPack.Grading.gradeOf_stringReversal _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.HeckeChar.norm_atUnif _root_.GRHPack.IsClassFunction _root_.GRHPack.IsScalarFrame _root_.GRHPack.IsSplitLevel.atPlaces_embedGL _root_.GRHPack.Kernel.integrand_mem_smoothInvariants _root_.GRHPack.Parameters.norm_map_psi₀ _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.Parameters.star_ζ _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.Splitting.comp_lCoord _root_.GRHPack.Space.Splitting.symm_adelic _root_.GRHPack.Space.constantCoeff_jetSeries _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adeleNorm_adeleNorm _root_.GRHPack.adeleOfLocal_mem_integralOff _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.arrowProduct_vacElem _root_.GRHPack.besselGraph_fst_mem_besselS _root_.GRHPack.coe_conjForm _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.heisenbergMeasure_eq_dirac_one _root_.GRHPack.holMinorsPi_one _root_.GRHPack.idemAdele_cj_mul_self _root_.GRHPack.intAdeleMap_iterate _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.levelGU_inf_one _root_.GRHPack.mat_closurePart _root_.GRHPack.modDatum_vacVector _root_.GRHPack.modulusResidue_reduction _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_flipSpace _root_.GRHPack.ratCoordMatrix_onHom _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realVecAction_apply _root_.GRHPack.realVecAction_toRealVectors _root_.GRHPack.reductionK₀_liftMod _root_.GRHPack.reductionK₀_map_modulusResidue _root_.GRHPack.reductionK₀_surjective _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.residueOverN_apply _root_.GRHPack.scalarFin_atPlace _root_.GRHPack.star_evalPlaces _root_.GRHPack.star_idemAdele_cj _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.toRealVectors_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Siegel–Weil formula in the convergent range (known result; see
Lib.SiegelWeil.Formula.SiegelWeilFormula).

This file: Lagrangians, their zero terms, torus action and integrable bound for the theta integral.
Height bounds for zero terms under the parabolic and along the torus. -/

open _root_.ContinuousLinearMap _root_.ENNReal _root_.GRHPack.Filling _root_.Fintype _root_.GRHPack.Matrix _root_.Matrix _root_.Real _root_.GRHPack.Space _root_.Subsingleton _root_.GRHPack.Space.Splitting

attribute [-simp] map_zero

variable {E n m n₁ r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype m] [Fintype n₁]
  [Fintype r] {s t s₁} {S : Space E n s} {S₁ : Space E n₁ s₁} (T : Space E m t) {p : Type}
  [Fintype p] (D₁ : S.Splitting S₁ r) {A : Matrix n r E} (S' : Space E n s) (T' : Space E m t)

variable (P : CompleteSplitting S p)
  (γ : U S.J)

section

attribute [local simp] Splitting.comp splitWeil star_mulVec_dotProduct

attribute [simp] ideleAbs_det_dyadicDiag_natCast sqrt_sq_eq_abs abs_of_nonneg

attribute [local simp ←] ext_iff Matrix.mul_assoc

/-- For a rational isometry γ of S, the splitting of S with no hyperbolic planes whose
complement is S itself, mapped in by γ. -/
def isometrySplitting : S.Splitting S Empty := by use 0, 0, γ <;> simp [↓← mem_U]

lemma zeroTerm_isometrySplitting f : ((isometrySplitting γ).homSource T).zeroTerm f = splitWeil S T
  (S.ratEmbed γ⁻¹, 1) f := by ext; erw [Splitting.zeroTerm_apply, pairWeil_of_mem_Gamma,
  homSource_iAdelic, iCoord, eq_zero (kAdelic _), ← (S.ratEmbed γ).mat_inv] <;> simp [Γ]

lemma exists_isometry_orthogonal (l : HasLeftInv A) (h : Aᴴ * S.J * A = 0) : ∃ γ : U S.J,
  Aᴴ * S.J * (γ.1.1 * P.k) = 0 := (Function.Embedding.nonempty_of_card_le (by grind [Splitting,
  S.exists_splitting l h, card_empty])).elim fun ι ↦
  (S.witt ⟨_, congr(submatrix $P.gram_lk ι ι).trans (by simp)⟩ l (h ▸ congr(submatrix $P.gram_kk _
  _))).elim (⟨·, · ▸ (U.gram_invariant ..).trans congr(submatrix $P.gram_kk _ _)⟩)

end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.SiegelWeil.Formula.SiegelSets
attribute [-instance] _root_.GRHPack.Data.instFintypeChosenPlace _root_.GRHPack.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHPack.Filling.instFintypeClasses _root_.GRHPack.Filling.instFintypeGRes _root_.GRHPack.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHPack.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHPack.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHPack.Grading.isFiniteMeasure_besselMeasure _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHPack.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHPack.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHPack.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.Parameters.instWeilDataE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHPack.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instTraceOne𝔸f _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p
attribute [-simp] _root_.GRHPack.AuxPair.fockDatum _root_.GRHPack.AuxPair.tensorPoly_vecMulVec _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.Filling.basisScale_ne_zero _root_.GRHPack.Filling.finAdeleMat_smul _root_.GRHPack.Filling.frameScaleSq_pos _root_.GRHPack.Filling.kappa_ne_zero _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.Filling.varpi_ne_zero _root_.GRHPack.Grading.J_inv_eq_gradedGram _root_.GRHPack.Grading.gradeOf_inl _root_.GRHPack.Grading.gradeOf_inr _root_.GRHPack.Grading.gradeOf_stringReversal _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsScalarFrame _root_.GRHPack.IsSplitLevel.atPlaces_embedGL _root_.GRHPack.Kernel.integrand_mem_smoothInvariants _root_.GRHPack.Parameters.norm_map_psi₀ _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.Parameters.star_ζ _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.Splitting.comp_lCoord _root_.GRHPack.Space.Splitting.symm_adelic _root_.GRHPack.Space.constantCoeff_jetSeries _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adeleNorm_adeleNorm _root_.GRHPack.adeleOfLocal_mem_integralOff _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.arrowProduct_vacElem _root_.GRHPack.besselGraph_fst_mem_besselS _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.heisenbergMeasure_eq_dirac_one _root_.GRHPack.holMinorsPi_one _root_.GRHPack.idemAdele_cj_mul_self _root_.GRHPack.intAdeleMap_iterate _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.levelGU_inf_one _root_.GRHPack.mat_closurePart _root_.GRHPack.modDatum_vacVector _root_.GRHPack.modulusResidue_reduction _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_flipSpace _root_.GRHPack.ratCoordMatrix_onHom _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realVecAction_apply _root_.GRHPack.realVecAction_toRealVectors _root_.GRHPack.reductionK₀_liftMod _root_.GRHPack.reductionK₀_map_modulusResidue _root_.GRHPack.reductionK₀_surjective _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.residueOverN_apply _root_.GRHPack.scalarFin_atPlace _root_.GRHPack.star_evalPlaces _root_.GRHPack.star_idemAdele_cj _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.toRealVectors_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Siegel–Weil formula in the convergent range (known result; see
Lib.SiegelWeil.Formula.SiegelWeilFormula).

Part of: Reduction theory: Mahler-Godement compactness, finite covolume, adelic Minkowski theorems
(known result; see Lib.Adelic.Reduction.Defs).

This file: Invariant functional small against the positive Eisenstein series vanishes, by one Hecke
operator. Normal form, Siegel sets and uniform convergence of the Siegel Eisenstein series. -/

open _root_.GRHPack.Finset _root_.Finset _root_.GRHPack.Matrix _root_.Matrix _root_.Real _root_.Fintype _root_.ComplexOrder _root_.GRHPack.WeilData _root_.GRHPack.Space _root_.GRHPack.Space.Splitting _root_.GRHPack.AutChar _root_.GRHPack.HeckeChar _root_.GRHPack.G
  _root_.Complex

attribute [-simp] Matrix.coe_units_inv

open _root_.ENNReal _root_.GRHPack.Set _root_.Set _root_.MonoidHom _root_.Int _root_.Finset.Int _root_.Classical _root_.Subsingleton _root_.Set.Subsingleton
variable {E n m p} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype m] [Fintype p] {s t}
  {S : Space E n s} (T : Space E m t) (P : CompleteSplitting S p)

attribute [local simp] radicalElt_mul_kAdelic levi_mul_kAdelic Matrix.mul_assoc _root_.zpow_add
  dyadicDiag mul_assoc

attribute [local simp↓ ←] radicalElt_zero_mul Matrix.map_mul

attribute [local simp] _root_.GRHPack.radicalElt_eq_conj_levi
lemma exists_compact_parabolic_normal_form : ∃ Ω, IsCompact Ω ∧ ∀ g γ, ∃ δ x y ν,
  (ν, P.levi (dyadicDiag x, 1) * (radicalElt P 0 ν)⁻¹ *
  S.ratEmbed δ⁻¹ * g) ∈ Ω ∧ P.ActsOnFrame (S.ratEmbed (δ⁻¹ * γ)) ((y : GL p E).map toAdele).1 := by
  obtain ⟨⟨N, hN, H⟩, M, _, hM, h⟩ := IsCovolOneLattice.exists_compact_cover (ratMatrices E p p),
    exists_isCompact_profileBases E p
  exact ⟨_, hN.prod (isCompact_maxCompact.mul (hM.image_auto (P.levi ⟨·, 1⟩) (by
    simp [↓continuous_iff, Splitting.levi]; fun_prop))).inv, fun g γ ↦
    (P.iwasawa ((S.ratEmbed γ)⁻¹ * g)).elim fun κ ⟨hκ, a, _, _, c, z, u, e⟩ ↦
    (h a).elim fun x ⟨y, hy, _⟩ ↦ let a := y⁻¹.map toAdele; (H (a * z * a.1ᴴ)).elim fun r ⟨hr, hb⟩ ↦
      (mul_mem (P.radicalElt_mem_Gamma 0 hr) (P.levi_mem_Γ y⁻¹ ⟨1,
    rfl⟩)).elim fun δ hδ ↦ ⟨γ * δ⁻¹, x, y⁻¹, _, ⟨hb, _, hκ, _, ⟨_, hy, rfl⟩, by simp [*, a, eq_zero
      c, eq_mul_inv_of_mul_eq e, ← inl_apply, eq_one u]⟩, by simp [*, ← (mat _).mul_assoc]⟩⟩

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Rows.StackedDeterminants
attribute [-instance] _root_.GRHPack.Data.instFintypeChosenPlace _root_.GRHPack.Data.isConjApart_chosen _root_.GRHPack.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHPack.Filling.instFintypeClasses _root_.GRHPack.Filling.instFintypeGRes _root_.GRHPack.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHPack.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHPack.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHPack.Grading.isFiniteMeasure_besselMeasure _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.Parameters.instWeilDataE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_torsionBy _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHPack.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinPlacePlacesDividing _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsOpenUnitsLocProd _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHPack.instSMulCommClassFrobGalPadicBcris _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStablyUnramSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instTraceOne𝔸f _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p
attribute [-simp] _root_.GRHPack.CutsOutLocus.evalForms_map _root_.GRHPack.CutsOutLocus.evalForms_smul _root_.GRHPack.Data.omega_eq_one_of_not_isChosen _root_.GRHPack.Filling.basisScale_ne_zero _root_.GRHPack.Filling.finAdeleMat_smul _root_.GRHPack.Filling.frameScaleSq_pos _root_.GRHPack.Filling.kappa_ne_zero _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.Filling.varpi_ne_zero _root_.GRHPack.Grading.J_inv_eq_gradedGram _root_.GRHPack.Grading.gradeOf_inl _root_.GRHPack.Grading.gradeOf_inr _root_.GRHPack.Grading.gradeOf_stringReversal _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.HeckeChar.norm_atUnif _root_.GRHPack.IsClassFunction _root_.GRHPack.IsPullbackVia _root_.GRHPack.IsScalarFrame _root_.GRHPack.IsSplitLevel.atPlaces_embedGL _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.Parameters.norm_map_psi₀ _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.Parameters.star_ζ _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.Space.Splitting.comp_lCoord _root_.GRHPack.Space.Splitting.symm_adelic _root_.GRHPack.Space.constantCoeff_jetSeries _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adeleNorm_adeleNorm _root_.GRHPack.adeleOfLocal_mem_integralOff _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.arrowProduct_vacElem _root_.GRHPack.below_comap _root_.GRHPack.besselGraph_fst_mem_besselS _root_.GRHPack.coe_conjForm _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.heisenbergMeasure_eq_dirac_one _root_.GRHPack.idemAdele_cj_mul_self _root_.GRHPack.intAdeleMap_iterate _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.iwahoriDegree _root_.GRHPack.levelGU_inf_one _root_.GRHPack.mat_closurePart _root_.GRHPack.modDatum_vacVector _root_.GRHPack.mul_mem_partialCosets_iff _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.normalisedTorus_zero _root_.GRHPack.partialHecke_top_eq_zero _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_flipSpace _root_.GRHPack.ratCoordMatrix_onHom _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realVecAction_apply _root_.GRHPack.realVecAction_toRealVectors _root_.GRHPack.reductionK₀_map_modulusResidue _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.rescale_smul _root_.GRHPack.residueOverN_apply _root_.GRHPack.scalarFin_atPlace _root_.GRHPack.simClassOf_endOnSub_comap _root_.GRHPack.sizeAt_mul _root_.GRHPack.star_evalPlaces _root_.GRHPack.star_idemAdele_cj _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.star_mem_placesDividing _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.toRealVectors_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Records of the data and parameters used below, and names for their objects.

Dictionaries between two encodings of the same objects.

Set-up for this proof: Exchange of theta kernels with explicit determinant polynomials. A fixed
multiple of a theta kernel summed over a definite unitary group equals a kernel integrated over a
unitary group of no larger rank, with explicit determinant polynomials on both sides, times a
non-zero factor sized by Hecke L-values and the conductor. A block form moves the twist onto a
square block. Known: the first term identity between theta integrals of complementary
spaces, and determinant harmonics. See Gan–Qiu–Takeda, The regularized Siegel–Weil
formula, 2014 (after Kudla–Rallis, 1994; Ichino, 2004); Kashiwara–Vergne, On the Segal–Shale–Weil
representations and harmonic polynomials, 1978; Böcherer–Schulze-Pillot, Siegel modular forms and
theta series attached to quaternion algebras, 1991.

This file: Record of auxiliary dual pair: levels, characters, data, theta descent, Hecke test
polynomial. Record of the splitting of V, residue rings modulo squared level, generator idele.
Bordered determinant, trivial modulus, the carrier lift and the summing form. Products of bordered
determinants, their substitution law, and coordinates in a Schur basis. -/

noncomputable section

open _root_.GRHPack.Matrix _root_.Matrix _root_.NumberField _root_.ComplexConjugate _root_.Fintype _root_.GRHPack.Subgroup _root_.Subgroup _root_.GRHPack.Space _root_.GRHPack.WeilData _root_.Sum MatMul

variable (E r n : Type) [Field E] [CMType E] [Fintype r] [Fintype n] (S : LevelPlaces E) (u : r ↪ n)
  [WeilData E]

namespace AuxPair

variable {E r n} (O : AuxPair E r n)

/-- The representation of ∏_{w∈M} GL_r(k_w) on the vectors of π of level `O.levelGroup` and
character `O.levelChar`: g acts by ∏ ψ_w(det g_w) times π of a lift of diag(g, 1). -/
def chosenGLRep {W} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ _ W) :
  Representation ℂ (O.ChosenGL r) (levelSpace π _ O.levelChar) :=
  ⟨⟨fun g ↦ (∏ i, O.ψ _ (g i).1.det) • levelRep π _ (firstBlockHom _ O.incl) (by
  delta auxLevelChar firstBlockHom auxLevel LevelPlaces.placeAt Sum.elim
  simp [mem_pi, ↓mem_stabilizer_col_iff, inv_mul_eq_iff_eq_mul_of_invertible]
  simp_all [← Matrix.mul_assoc]) g, by simp⟩, by simp [← smul_mul_smul]⟩

/-- The representation of ∏_M GL_r(k_w) on the forms on V in which s acts by ∏ψ_w(det s_w) times
translation by diag(s,1). -/
def formAction : Representation ℂ (O.ChosenGL r) O.FormV := chosenGLRep ..

/-- For g in U(W)(𝔸) and finite h in U(V), the linear form ξ ↦ conj θ(ω_{a,b}(g, h)(v_{P_ξ̄} ⊗
Υ)), with ξ̄ the complex conjugate of ξ. -/
def conjKernel g h := IsLinearMap.mk' (R := ℂ) (fun ξ ↦ conj
  (pairTheta _ _ O.a O.b (O.fockDatum (star ξ)) (g, 1, h))) (by constructor <;> simp [pairTheta])

/-- The linear map from forms Ξ on V to functions on U(W)(𝔸): θΞ(g) is the class sum, at the
level of O, of h ↦ `AuxPair.conjKernel` g h (Ξ(h)). -/
def θ : O.FormV →ₗ[ℂ] G E O.signs → ℂ := by use ⟨fun Ξ g ↦ stdClassSum O.levelGroup fun h ↦
  O.conjKernel g h (Ξ h), ?_⟩ <;> simp [apply_eq_evalForm, classSum, Finset.mul_sum, funext_iff]

variable {w : FinPlace E} (hw : _ ≠ w) (hS : w ∉ O.places.conjClosure)

/-- The operator H_w(X) = ∑_{i≤n} (−X)^i q^{i(i−1)/2} T_{w,i} on the forms on V, with q the norm
of w. -/
def heckePolyOnForms (X : ℂ) : Module.End ℂ O.FormV :=
  (heckePolyOp (algFormRep ..) hw X).restrict fun _ h ↦ have := (heckeSplit_mem_levelSpace
    hw · (LevelPlaces.LevelForm.mem_sphericalAt ⟨_, h⟩ hS) levelOf_le_Kf h)
  by simp [heckePolyOp, heckePolyEval, sum_mem, Submodule.smul_mem, *]

/-- The complex number q^{1−n+r/2} υ(ϖ_w)^{r−2r₋}, with q the norm of w, ϖ_w the chosen
uniformiser, r₋ the number of minus signs of W. -/
def testValue w := (O.a.frobValue r w * w.q ^ (O.rankDiff - 1))⁻¹

/-- At each split w with w, w̄ off the places, y is spherical with Hecke polynomial ∏_{l<n−r}(1
− q^l νT) · H_{z(w)}(q^{n−r} νT/ν'), ν, ν' the `AutChar.frobValue` of a, b in ranks r, n. -/
def Lifts (y : O.FormV) (z : _ → _) := ∀ w (hw : _ ≠ w), w ∉ O.places.conjClosure →
  IsSphericalWith (rightRegular ..) hw (fun T ↦ trivialHecke w.q O.rankDiff (O.a.frobValue r w *
  T) * heckePolyEval r w (z w) (w.q ^ O.rankDiff * O.a.frobValue r w / O.b.frobValue n w * T)) y.1.1

end AuxPair

end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Curve.IntegralVacuum
attribute [-instance] _root_.GRHPack.Data.finite_pair _root_.GRHPack.Data.hasLogBound_add _root_.GRHPack.Data.hasLogBound_mul _root_.GRHPack.Data.hasLogBound_natCast _root_.GRHPack.Data.hasLogBound_rootDisc _root_.GRHPack.Data.hasLogBound_varpi _root_.GRHPack.Data.hasWeight_liftChar _root_.GRHPack.Data.instCoeTwistTameChar _root_.GRHPack.Data.instCoeTwsTwist _root_.GRHPack.Data.instFactPrimeN _root_.GRHPack.Data.instFintypeChosenPlace _root_.GRHPack.Data.instHasLogBoundCastRealAHAddLogBLogXIteEqBoolTrueOfNat _root_.GRHPack.Data.instHasLogBoundCastRealB₁HAddLogBIteEqBoolTrueOfNatNeg _root_.GRHPack.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHPack.Data.instHasLogBoundCastRealCeilIteEqBoolTrueOfHasLogUpperHAddAbsOfNat _root_.GRHPack.Data.instHasLogBoundCastRealGHMulIteEqBoolTrueOfNatLogB _root_.GRHPack.Data.instHasLogBoundCastRealGProdHMulIteEqBoolTrueOfNatLogB _root_.GRHPack.Data.instHasLogBoundCastRealHAddNat _root_.GRHPack.Data.instHasLogBoundCastRealHHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHPack.Data.instHasLogBoundCastRealHMulNat _root_.GRHPack.Data.instHasLogBoundCastRealHPowNat _root_.GRHPack.Data.instHasLogBoundCastRealH₂HAddHMulOfNatLogXIteEqBoolTrue _root_.GRHPack.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHPack.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHPack.Data.instHasLogBoundCastRealNMHAddHMulOfScientificTrueLogXIteEqBoolOfNat _root_.GRHPack.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHPack.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHPack.Data.instHasLogBoundCastRealTowerDegSHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB _root_.GRHPack.Data.instHasLogBoundExp _root_.GRHPack.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHPack.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHPack.Data.instHasLogBoundHPowRealNatOfNatS _root_.GRHPack.Data.instHasLogBoundLogBLog _root_.GRHPack.Data.instHasLogBoundLogX₁Log _root_.GRHPack.Data.instHasLogBoundNominalWeightHAddRealLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHPack.Data.instHasLogBoundOfNatReal _root_.GRHPack.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHPack.Data.instHasLogBoundPiIteRealEqBoolTrueOfNat _root_.GRHPack.Data.instHasLogBoundSqrtHDivRealOfNat _root_.GRHPack.Data.instHasLogLowerCastRealWOfNominalWeight _root_.GRHPack.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHPack.Data.instHasLogUpperAbsReal _root_.GRHPack.Data.instHasLogUpperCastRealSLogLogX₁ _root_.GRHPack.Data.instHasLogUpperCastRealWOfNatNatHAddLogB _root_.GRHPack.Data.instHasLogUpperInvRealNegOfHasLogLower _root_.GRHPack.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHPack.Data.instHasLogUpperLogHPowRealNatOfHMulCast _root_.GRHPack.Data.instHasLogUpperLogLogB _root_.GRHPack.Data.instOneTwist _root_.GRHPack.Data.instOneTws _root_.GRHPack.Data.isConjApart_chosen _root_.GRHPack.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHPack.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHPack.Grading.isFiniteMeasure_besselMeasure _root_.GRHPack.addCommGroupH _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Tight frames and an integral standard theta function (see New.Curve.FrameSections).

Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Function mod m names an admissible sum of vacuum translates, with explicit denominator.
Integrally scaled vacuum and the module of standard data at p. Scaled vacuum has integral values
with bounded conjugates; some value is non-zero. -/

open _root_.GRHPack.Ideal _root_.Ideal _root_.Fintype _root_.Int _root_.GRHPack.Modulus _root_.NumberField

variable {P s n} [Fintype n] {ε} (V : Space (Parameters.E P s) n ε)

/-- The scaled vacuum θ° = κ₀^n·vac of V, with n the rank of V. -/
noncomputable def Parameters.intVacuum := P.vacuumScale s ^ card n • V.vacElem

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Data.ChosenPlaceLevels
attribute [-instance] _root_.GRHPack.Data.finite_pair _root_.GRHPack.Data.instCoeTwsTwist _root_.GRHPack.Data.instOneTws _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHPack.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHPack.Grading.isFiniteMeasure_besselMeasure _root_.GRHPack.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHPack.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHPack.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHPack.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFintypeElemFinPlacePlacesDividing _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsOpenUnitsLocProd _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p
set_option maxSynthPendingDepth 3

open GRHPack

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Chosen places above g, the integer `Data.chosenGroupOrder`, principal level, trivial
stabilisers, sizes. -/

noncomputable section

variable {P} {D : Data P P.c} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n] {K :
  Subgroup (Gf D.E n)}

namespace Data

lemma principalLevel_le_chosenLevel {a} (h : D.piGBar ∣ a) : principalLevel n a ≤ D.chosenLevel :=
  principalLevel_le_levelOf (Ideal.mem_of_dvd _ h ·.2.2.1)

lemma IsChosen.not_star : D.IsChosen w →
  ¬D.IsChosen (star w) := by grind [isChosen_iff, isChosen_star_iff]

end Data
end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Columns.ColumnDefs
attribute [-instance] _root_.GRHPack.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHPack.Filling.instFintypeClasses _root_.GRHPack.Filling.instFintypeGRes _root_.GRHPack.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHPack.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHPack.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHPack.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHPack.Grading.isFiniteMeasure_besselMeasure _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHPack.Level.isMulRightInvariant_groupMeasure _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHPack.addCommGroupH _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHPack.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsHermUnitBesselIndexSplitGramOfMiddleIndex _root_.GRHPack.instIsHermUnitComplexBesselIndexJ₁ _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHPack.instIsUnimodularHaarBesselHaar _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHPack.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHPack.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instTraceOne𝔸f _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isHermInvolution_J₁ _root_.GRHPack.isProper_pi _root_.GRHPack.isUnimodularHaar_besselHaar₀ _root_.GRHPack.not_isUnit_p _root_.GRHPack.sigmaFinite_G₁
attribute [-simp] _root_.GRHPack.Filling.basisScale_ne_zero _root_.GRHPack.Filling.det_paddedLeading _root_.GRHPack.Filling.finAdeleMat_smul _root_.GRHPack.Filling.frameScaleSq_pos _root_.GRHPack.Filling.kappa_ne_zero _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.Filling.varpi_ne_zero _root_.GRHPack.Gauge.one_le_Lambda _root_.GRHPack.IntegralPlace.IsStdLevel.gauge _root_.GRHPack.IsFreeEntry₀ _root_.GRHPack.Level.floorMeasure_top _root_.GRHPack.Level.floorWeight_mul_left _root_.GRHPack.Level.floorWeight_ne_zero_and_ne_top _root_.GRHPack.Level.invWeight_mul _root_.GRHPack.Level.isNear_mul_iff _root_.GRHPack.Level.unipotentMass_ne_zero_and_ne_top _root_.GRHPack.Level.upperMeasure _root_.GRHPack.Level.volume_floorValues_ne_zero_ne_top _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adeleNorm_adeleNorm _root_.GRHPack.adeleOfLocal_mem_integralOff _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.besselGraph_fst_mem_besselS _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.floorGroup_zero _root_.GRHPack.floorWeyl_mem_floorGroup _root_.GRHPack.frameMatrix_liftUnitri _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.heisenbergMeasure_eq_dirac_one _root_.GRHPack.intAdeleMap_iterate _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.levelGU_inf_one _root_.GRHPack.linkMatrix_mulVec _root_.GRHPack.mem_unitriGroup_of_mem_besselU _root_.GRHPack.mem_unitriGroup_of_mem_floorGroup _root_.GRHPack.ratCoordMatrix_flipSpace _root_.GRHPack.ratCoordMatrix_onHom _root_.GRHPack.relEval _root_.GRHPack.splitGram_col _root_.GRHPack.splitGram_eq_ite_oppositeIndex _root_.GRHPack.splitGram_mulVec_pair _root_.GRHPack.sqrt_eq_sqrt_cornerDefect _root_.GRHPack.star_evalPlaces _root_.GRHPack.toBesselH_mem _root_.GRHPack.translatePairing _root_.GRHPack.twoPowDiagConj _root_.GRHPack.unitriGroup_top_eq_besselU _root_.GRHPack.weylElem_star _root_.GRHPack.weylElem_update _root_.GRHPack.weylElem_zero
set_option maxSynthPendingDepth 3

open GRHPack

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: the primes of E dividing π; the levels on the spaces X_j; columns, that is, algebraic
forms on X_0 (not the columns of a Young diagram, nor `IsColumn`); branching and restriction from
X_m to Y_m. -/

noncomputable section

open _root_.GRHPack.Matrix _root_.Matrix _root_.GRHPack.Finset _root_.Finset _root_.GRHPack.Subgroup _root_.Subgroup _root_.GRHPack.Ideal _root_.Ideal _root_.Fintype

namespace Data

variable {P} (D : Data P P.c) (j) {w}
attribute [local grind] κ keptColumns lastEntry n reducedHalfGap

lemma principalLevel_le_columnLevel : principalLevel _ (D.piGBar * D.π) ≤ D.columnLevel j :=
  fun _ h ↦ ⟨D.principalLevel_le_chosenLevel (by simp) h,
  (principalLevel_le_of_dvd (dvd_mul_left ..) h).imp id (by simp)⟩

@[instance] theorem isLevel_columnLevel {j} : IsLevel (D.columnLevel j) := ⟨inf_le_of_left_le levelOf_le_Kf,
  isOpen_mono (principalLevel_le_columnLevel ..) (isOpen_principalLevel (by simp))⟩

/-- A chosen bijection between Y_m and the indices of X_m other than the last, which have the same
cardinality. -/
def lastIndexEquiv : D.Y D.m ≃ D.InitIndex D.m := equivOfCardEq (by simp; grind [ϱ])

/-- An integer matrix from weight κ on X_m to weight `Data.columnsY` on Y_m, chosen with the
branching properties (GL_{n+1} to GL_n) of `exists_branching_matrix`. -/
def branching := Classical.indefiniteDescription _ (exists_branching_matrix (fun _ ↦
  D.lastIndexEquiv.sumCongr (.refl _)) D.columnsY D.k (D.lastEntry D.m) (D.lastEntry D.m)
  (tsub_add_cancel_of_le (by grind [Pi.le_def] : (fun _ ↦ D.keptColumns) ≤ D.κ))
  (by bound) (by grind) (by simp (disch := grind [dvd_mul_left]) [ite_eq_right, card_congr
  D.lastIndexEquiv, keptColumns, reducedHalfGap, n, Nat.sub_right_comm _ 1, Nat.dvd_sub_iff_right]))

/-- The space of columns: algebraic forms on X_0 of weight (κ, 0) fixed by the level
`Data.columnLevel` of stage 0. -/
abbrev Column := levelSpace (algFormRep D.κ (D.lastEntry 0)) (D.columnLevel 0)

/-- The branching exponent n_τ: the sum over heights 1 ≤ h < 𝗇_m of κ_τ(h) − `Data.keptColumns` h,
plus the determinant exponent `Data.lastEntry` at stage m. -/
def branchExp τ :=
  diagramWeight (rankAt (D.X D.m)) (D.κ - fun _ ↦ D.keptColumns) (τ, 0) + D.lastEntry D.m τ

/-- The homomorphism g ↦ diag(g, 1) from the finite adelic unitary group of Y_m to that of X_m,
along the bijection `Data.lastIndexEquiv`. -/
def borderU := (U.block (R := 𝔸f D.E) (D.lastIndexEquiv.sumCongr (.refl Unit))).comp (.inl ..)

end Data
end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Exchange.CrudeModularData
attribute [-instance] _root_.GRHPack.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHPack.Filling.instFintypeClasses _root_.GRHPack.Filling.instFintypeGRes _root_.GRHPack.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHPack.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHPack.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHPack.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHPack.Grading.isFiniteMeasure_besselMeasure _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_torsionBy _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStablyUnramSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instTraceOne𝔸f _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p
attribute [-simp] _root_.GRHPack.CutsOutLocus.evalForms_map _root_.GRHPack.CutsOutLocus.evalForms_smul _root_.GRHPack.Filling.basisScale_ne_zero _root_.GRHPack.Filling.frameScaleSq_pos _root_.GRHPack.Filling.kappa_ne_zero _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.Filling.varpi_ne_zero _root_.GRHPack.Grading.J_inv_eq_gradedGram _root_.GRHPack.Grading.gradeOf_stringReversal _root_.GRHPack.IsPullbackVia _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.arrowProduct_vacElem _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.intAdeleMap_iterate _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.placeTorsionMap_comp _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.ratCoordMatrix_flipSpace _root_.GRHPack.ratCoordMatrix_onHom _root_.GRHPack.relEval _root_.GRHPack.relLength_bot _root_.GRHPack.star_evalPlaces _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Part of: Crude denominators and conjugate bounds for theta jets (see New.Rows.MemberKernels).

Part of: Scaled Hecke operators repair divisibility at inert primes pairing tops (see
New.Columns.LocalStatement).

This file: Kernels, data and the definite chain B of the proof, named. The level generator's ideal
is the product of the chosen primes. Marked primes above a served prime, integral forms, even
places, counts of low columns. Functions modulo a modulus give crude data, by finite Fourier
expansion. -/

noncomputable section

open _root_.GRHPack.Finset _root_.Finset _root_.Fintype _root_.Function _root_.GRHPack.Ideal _root_.Ideal

attribute [local grind] Data.card_X Data.n

variable {P} {D : Data P P.c} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}

/-- Tuples (x_j) of finite adelic matrices with rows X_{j+1} and columns X_j, the translations
that define the data of a chain. -/
abbrev Data.Translations := ∀ j, D.X (j + 1) × D.X j → 𝔸f D.E

/-- The j-th datum of the tuple x: the normalised vacuum `Parameters.intVacuum` of Hom(X_j, X_{j+1})
translated by the finite Heisenberg operator of x_j. -/
def Data.translateDatum (x : D.Translations) j :=
  (homX j).heisFinPart (x j) ⟨P.intVacuum _, SMulMemClass.smul_mem _ (by simp)⟩

/-- The linear map ∑_x Ψ(x)·C_x from smooth forms of stage 0 to stage j, where C_x is the chain
(`chain`) of j theta lifts with data Φ x. -/
abbrev Data.chainComb (Ψ : D.Translations →₀ ℂ) (Φ : _ → ∀ _, _) j := Ψ.sum fun x ↦
  (· • chain (liftKernel ϑ) (Φ x) j)

end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Forms.AuxiliaryPair
attribute [-instance] _root_.GRHPack.Data.instFintypeChosenPlace _root_.GRHPack.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHPack.Filling.instFintypeClasses _root_.GRHPack.Filling.instFintypeGRes _root_.GRHPack.Filling.instIsHermUnitMiddleIndexLatMiddle _root_.GRHPack.Filling.instIsHermUnitMiddleIndexRatMiddle _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHPack.Grading.instIsMulRightInvariantSubtypeGMemSubgroupBesselGroupHaar _root_.GRHPack.Grading.isFiniteMeasure_besselMeasure _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.UniversalFamily.instHasProjEmbeddingHomSchemeWModuliPointIndex _root_.GRHPack.addCommGroupH _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHPack.instCMOverSubtypeΩMemIntermediateFieldStepField _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinPlacePlacesDividing _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsOpenUnitsLocProd _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p
attribute [-simp] _root_.GRHPack.Filling.basisScale_ne_zero _root_.GRHPack.Filling.frameScaleSq_pos _root_.GRHPack.Filling.kappa_ne_zero _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.Filling.varpi_ne_zero _root_.GRHPack.Grading.J_inv_eq_gradedGram _root_.GRHPack.Grading.gradeOf_inl _root_.GRHPack.Grading.gradeOf_inr _root_.GRHPack.Grading.gradeOf_stringReversal _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.HeckeChar.norm_atUnif _root_.GRHPack.IsClassFunction _root_.GRHPack.IsSplitLevel.atPlaces_embedGL _root_.GRHPack.Parameters.norm_map_psi₀ _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.Parameters.star_ζ _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.Space.Splitting.comp_lCoord _root_.GRHPack.Space.Splitting.symm_adelic _root_.GRHPack.Space.constantCoeff_jetSeries _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.arrowProduct_vacElem _root_.GRHPack.besselGraph_fst_mem_besselS _root_.GRHPack.coe_conjForm _root_.GRHPack.coeff_one_subst _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.heisenbergMeasure_eq_dirac_one _root_.GRHPack.idemAdele_cj_mul_self _root_.GRHPack.intAdeleMap_iterate _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.mat_closurePart _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.normalisedTorus_zero _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_flipSpace _root_.GRHPack.ratCoordMatrix_onHom _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realVecAction_apply _root_.GRHPack.realVecAction_toRealVectors _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.residueOverN_apply _root_.GRHPack.scalarFin_atPlace _root_.GRHPack.star_evalPlaces _root_.GRHPack.star_idemAdele_cj _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toBesselH_mem _root_.GRHPack.toRealVectors_smul _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Set-up for this proof: general results applied to the objects of this proof.

Set-up for this proof: dictionaries between two encodings of the same objects.

This file: Finite test datum of the auxiliary pair: sum of translates and transformation law.
Auxiliary pair: class-sum lift as conjugate descent; its polynomial is a joint harmonic. -/

open _root_.GRHPack.Finset _root_.Finset _root_.GRHPack.Kf MatMul _root_.GRHPack.Matrix _root_.Matrix _root_.MulChar _root_.Fintype _root_.GRHPack.PolyRep

/-- The product of the groups GL_n(k_w) over the chosen places w in the family Q, k_w the
residue field at w. -/
abbrev LevelPlaces.TwistGL {E} [Field E] [CMType E] (S : LevelPlaces E) n [Fintype n] :=
  ∀ i, GL n (ResField (S.placeAt (.inr i)))

variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] [WeilData E] (O : AuxPair E n n')

/-- The indicator function of matrices y over O_E/MQ that reduce to the inclusion matrix of ι at
places of M and whose ι-rows reduce to the identity at places of Q. -/
noncomputable def AuxPair.levelIndicator
  y := let X i := map y (levelResidueAt (S := O.1) (c := 1) i)
  (ite ((∀ i, X (.inl i) = inclMatrix _ O.incl) ∧ ∀ i,
    (X (.inr i)).submatrix O.incl id = 1) 1 0 : ℂ)

attribute [-simp] Sum.elim_inl Sum.elim_inr

variable {E : _} {r} {n : _} [Field E] [CMType E] [Fintype r] [Fintype n] (O :
  AuxPair E r n)

attribute [local simp] negCount

/-- If the first weight is the number of negative signs of s, then (1, y), y in ∏_w U(n), acts
on the Fock vector of `fockLetters` of F for sign c by substituting yᵀ (c = 1) or y⁻¹ (c =
−1) in F. -/
lemma realPairWeil_fockLetters (s : r → _) ord γ' (y : GInf E 1) c F :
    realPairWeil (n' := n) (s := s) (fun _ ↦ negCount s) γ' (1, y) (fockLetters s ord c F) =
  fockLetters s ord c (rowSubst (fun τ ↦ ite (c = 1) (y τ).1.1ᵀ (y τ)⁻¹.1.1) F) := by
  simp [realPairWeil_polyVector, fockLetters, rowSubst, MvPolynomial.bind₁_bind₁, smul_sum]
  congr!; convert sum_comm; aesop

/-- In the real Weil representation of the auxiliary pair with weights r₋ and any γ', a real
point y of U(V) sends the Fock vector of the harmonic polynomial P at conj(ξ) to that of P
at conj(ρ(y)ξ), ρ = `conjWeylRep`. -/
lemma AuxPair.realPairWeil_harmonicPoly {γ'} y ξ : realPairWeil (s := O.signs) (s' := 1) (fun _ ↦
  negCount O.signs) γ' (1, y) (O.harmonicPoly (star ξ))
  = O.harmonicPoly (star (conjWeylRep _ O.detExp y ξ)) := by
  erw [star_mulVec, weylRep_map, ← mulVec_transpose]
  simp [harmonicPoly, conjTranspose_transpose, Function.comp_def,
    MixedCartanEmbedding.intertwines, -mulVec_mulVec]
  open Calc in rw [pi_eq_sum_univ' (_ *ᵥ _)]
  simp [by simpa [realPairWeil_polyVector, polyVector_injective.eq_iff] using
    realPairWeil_fockLetters O.signs O.ord γ' y, mulVec_sum, sum_prod_type, ← vec_single,
    realPairWeil_polyVector, single_eq_single_vecMulVec_single, letterPoly, -mulVec_single]

end GRHPack


