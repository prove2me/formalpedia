-- Prove2me | Definitions.hex_1e.hex_2c.Def_GRHPackT302
-- name    : GRHPackT302
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-11T06:51:51.426142+00:00
-- url     : https://prove2.me/theorems/1e2c1ee1-8757-5fdb-a779-8c82dd6b6cd3
-- title:
--   Definitions bundle GRHPackT302 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHPack.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHPack.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHPack). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 20 declarations of that development: 11 definitions, 5 inductive types or structures and 4 theorems. The definitions and types are `GRHPack.Filling.energy`, `GRHPack.IsAuxTwist`, `GRHPack.IsBalanced`, `GRHPack.IsFamily`, `GRHPack.IsLaw`, `GRHPack.IsNewPlaces`, `GRHPack.IsPencil`, `GRHPack.IsPrimeTriangle`, `GRHPack.IsSplitPlace`, `GRHPack.Lift.KummerChart.JumpLattice.fracSpan`, `GRHPack.evenClasses`, `GRHPack.pointChar`, `GRHPack.primeBelowPlus`, `GRHPack.reduceModPow`, `GRHPack.twistAtPoint`, `GRHPack.unionWithConj`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.PadicHodge.Crystalline.PairingDefs`, `Lib.PadicHodge.WachGamma.KisinModuleDefs`, `New.Filling.SchurTest`, `New.Seesaw.StandardLatticeLevel`, `New.Selmer.Corepresentable`, `New.Selmer.ReciprocityLaw`.
--
--   **Imports.** It imports the bundles `GRHPackT277`, `GRHPackT279`, `GRHPackT284`, `GRHPackT285`, `GRHPackT286` and `GRHPackT287` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHPackT318` and `GRHPackT319`; the statements `GRHPack.Filling.energy_fixingSet_le`, `GRHPack.Filling.energy_le_of_level_lt`, `GRHPack.Filling.energy_le_of_level_pairs`, `GRHPack.Filling.energy_le_of_linkEnergy_le`, `GRHPack.Filling.sum_le_of_positive_type`, `GRHPack.IsNewPlaces.mem_selmerModule_of_tame_eq_zero`, `GRHPack.IsPencil.pointChar_idOrConjInv`, `GRHPack.eq_zero_of_mem_evenClasses`, `GRHPack.exists_anticyclotomic_twist`, `GRHPack.exists_isLaw`, `GRHPack.exists_isPrimeTriangle`, `GRHPack.exists_sharp_fitting_poly` and `GRHPack.mem_selmerZ1_of_mem_selmerModule`; the proofs of `GRHPack.Filling.sum_le_of_positive_type`, `GRHPack.Filling.sum_norm_amplitudeSum_le`, `GRHPack.IsNewPlaces.mem_selmerModule_of_tame_eq_zero`, `GRHPack.IsPencil.pointChar_idOrConjInv`, `GRHPack.card_le_torsion_of_isotropic`, `GRHPack.dvd_one_add_mul_pow_sub_one`, `GRHPack.eq_zero_of_mem_evenClasses`, `GRHPack.exists_corepresenting_coords`, `GRHPack.exists_isLaw`, `GRHPack.exists_isPrimeTriangle`, `GRHPack.exists_sharp_fitting_poly`, `GRHPack.mem_selmerZ1_of_mem_selmerModule` and `GRHPack.tilting`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLeanT302 (4ccfcac4-f9ad-56fe-ade1-33fde01960aa).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Matrix
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
import Mathlib.Algebra.CharP.Subring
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
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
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
import Mathlib.Algebra.Order.Star.Basic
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
import Mathlib.Algebra.Ring.Semireal.Defs
import Mathlib.Algebra.Ring.Subring.IntPolynomial
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Calculus.VectorField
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
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.TemperateGrowth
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
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.RCLike.Inner
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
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
import Mathlib.Data.Fintype.Card
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Monad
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
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.CosetCover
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
import Mathlib.GroupTheory.MonoidLocalization.Finite
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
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
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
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
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Basic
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
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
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
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Nilpotent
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
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Perfection
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.IsIntegral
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
import Mathlib.RingTheory.WittVector.Frobenius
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
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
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
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.ProperConstSMul
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocalAtTarget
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
import Definitions.hex_b0.hex_78.Def_GRHPackT277
import Definitions.hex_00.hex_b7.Def_GRHPackT279
import Definitions.hex_d5.hex_53.Def_GRHPackT284
import Definitions.hex_6a.hex_4a.Def_GRHPackT285
import Definitions.hex_d8.hex_8a.Def_GRHPackT286
import Definitions.hex_1e.hex_8e.Def_GRHPackT287

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.PadicHodge.WachGamma.KisinModuleDefs
attribute [-instance] _root_.GRHPack.Data.instFactPrimeG _root_.GRHPack.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instCategory _root_.GRHPack.PadicTest.instIsAICR _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.PadicTest.isAdicComplete_prodRing _root_.GRHPack.PadicTest.isLocalization_generic _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.exists_padicTest_cover _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHPack.instAlgebraPadicComplex_solutions _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instAlgebraZModCFlat _root_.GRHPack.instAlgebraZModOFlat _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeSortCrysTestType _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatAmaxBcris _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instFullPadicTestCommAlgOFlatTilt _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsCellOC _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHPack.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHPack.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPerfectRingCarrierObjCommAlg _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p _root_.GRHPack.perfectRing_locConstAlg
set_option maxSynthPendingDepth 3

open GRHPack

/-! Known result: the Artin–Schreier–Witt resolution over the tilt. This file treats only the φ−1
step of Herr's complex, on Witt vectors of the tilt of C_p modulo p^m, and not the Γ-step. Source:
L. Herr, Sur la cohomologie galoisienne des corps p-adiques, Bull. SMF 126 (1998) 563–600.

Part of: Kisin modules: Galois action trivial modulo the variable, Hodge–Tate weights read off
(known result; see Lib.PadicHodge.WachGamma.Letters).

Part of: Kisin lattice (Breuil–Kisin module) of a crystalline lattice (known result; see
Lib.PadicHodge.WachKisin.PeriodMatrixFrame).

Artin–Schreier–Witt: φ-1 onto on W(C♭)⊗Z/p^m(1);
φd − d ∈ W(m♭) forces d ∈ Z/p^m(1) + W(m♭); continuity. Kisin module of a
lattice inside A_inf, invariant forms, decomposition by unramified embeddings. -/

noncomputable section

namespace Lift

open _root_.WittVector _root_.Submodule _root_.GRHPack.Set _root_.Set _root_.GRHPack.Lift.FrobGroup _root_.Module _root_.Fintype _root_.Algebra
variable {p} [ThePrime p] [Γ : GroupOverGp p] [k :
  KummerChart Γ] {R X} [CommRing R] [AddCommGroup X] [Module R X] {Q : Submodule R X}

namespace KummerChart

variable {k O} {L : JumpLattice O} (L' : JumpLattice O) (i : Letter) (l a : ℕ) (u : ℤ)

namespace JumpLattice

/-- The x in W(C^♭) ⊗ L that some non-zero element of A_inf multiplies into the A_inf-span of 1
⊗ L. -/
abbrev fracSpan := saturateBy (nonZeroDivisors _) L.ainfLattice

end JumpLattice
end KummerChart
end Lift
end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.PadicHodge.Crystalline.PairingDefs
attribute [-instance] _root_.GRHPack.Data.instFactPrimeG _root_.GRHPack.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHPack.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instCategory _root_.GRHPack.PadicTest.instIsAICR _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.PadicTest.isAdicComplete_prodRing _root_.GRHPack.PadicTest.isLocalization_generic _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.exists_padicTest_cover _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHPack.instAlgebraPadicComplex_solutions _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instAlgebraZModCFlat _root_.GRHPack.instAlgebraZModOFlat _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeSortCrysTestType _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHPack.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatAmaxBcris _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instFullPadicTestCommAlgOFlatTilt _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsCellOC _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHPack.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHPack.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPerfectRingCarrierObjCommAlg _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.not_isUnit_p _root_.GRHPack.perfectRing_locConstAlg
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.PadicTest.ker_theta _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.charTwist_comp_evalZero _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.cycChar_conjGal _root_.GRHPack.entryMask _root_.GRHPack.evalZero_comp _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Potentially crystalline representations, Hodge–Tate weights, Weil–Deligne Frobenius
(known result; see Lib.PadicHodge.Crystalline.RegularityFrobenius). -/

noncomputable section

namespace Lift

variable {p} [ThePrime p] (O Γ : Type) [CommRing O] [Algebra ℤ_[p] O] [Group Γ]
open _root_.Module _root_.Submodule _root_.GRHPack.Lift.GalLattice _root_.GRHPack.TensorProduct _root_.TensorProduct _root_.Polynomial _root_.AdjoinRoot _root_.GRHPack.IsWeilPair
variable {O Γ} [OverGp Γ p] (F) (K : Γ → _ → Prop) (U : _ → Finset ℤ) (Y L : GalLattice O Γ)
variable {Y L} (P : Pairing Y L)
attribute [-simp] nsmul_eq_mul
attribute [local simp] Pairing.CupBounds Units.smul_def
variable [Module.Finite ℤ_[p] O] {F K U K' U'} (h : InClass F K U Y) (h' :
  InClass F K' U' L)

lemma InClass.of_cyclotomic_pow c (h : ∀ g x, L.ρ g x = χ g ^ c • x := by simp) :
  InClass F ⊥ (fun _ ↦ {-c}) L := ⟨isAdmissible_of_cyclotomicGp_zpow c
  h, by simp [hasJumps_of_cyclotomicGp_zpow c h _, Multiset.mem_replicate]⟩

/-- Let j(Γ) be open and L potentially crystalline. At each embedding γ, the multiplicity of the
jump u of the twisted dual L^∨(1) equals that of the jump −u − 1 of L. -/
lemma jump_tateDual (h : IsPotCrys L.ρ) γ u : jump L.tateDual.ρ γ u = jump L.ρ γ (-u - 1) :=
  jump_eq_of_pairing h 1 1 (by simp)

variable [IsDomain O]

include h h'

omit h' [IsDomain O] in
lemma InClass.dual : InClass F (K ·⁻¹) (U · |>.image (-· - 1)) Y.tateDual :=
  (h.1.of_pairing (by simp) 1 1 (by simp)).imp_right (by grind [InClass, jump_tateDual, isPotCrys,
  inv, inv_inv])

end Lift
end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Filling.SchurTest
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Grading.instIsClosedGCoeSubgroupRg _root_.GRHPack.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHPack.Level.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHPack.Level.isMulRightInvariant_groupMeasure _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHPack.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHPack.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHPack.Modulus.instFintypeResRing _root_.GRHPack.Modulus.isSchwartzBruhat_liftFn _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.Space.instCoeFunFormForallGComplex _root_.GRHPack.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHPack.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHPack.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHPack.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHPack.Space.instInnerProductSpaceComplexForm _root_.GRHPack.Space.instInvertibleMatrixJ _root_.GRHPack.Space.instNormedAddCommGroupForm _root_.GRHPack.Space.isFiniteMeasure_quotMeasure _root_.GRHPack.Space.peterssonCore _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.WeilData.hasWeight_upsilonU1_pow _root_.GRHPack.WeilData.hasWeight_upsilonU1_zpow _root_.GRHPack.WeilData.upsilonU1_hasWeight _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeCosets _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulCommutativeGfUnit _root_.GRHPack.instIsMulRightInvariantGVolume _root_.GRHPack.instIsMulRightInvariantGfVolume _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHPack.instIsStdProdHomStdSpace _root_.GRHPack.instIsStdStdSpace _root_.GRHPack.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.isProper_pi _root_.GRHPack.isSchwartzBruhat_boxIndicator _root_.GRHPack.isVacuum_vacuumFn _root_.GRHPack.not_isUnit_p _root_.GRHPack.stdLattice.isVacuum_finVac _root_.GRHPack.wittAction
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Incoherent and degenerate pairs are negligible (see New.Filling.CrudeEnergy).

This file: Energy of terms of the second moment; splitting; passage to cut Bessel functions. Size
function of a class of terms; open-cell mass fits under it. -/

open _root_.GRHPack.Subgroup _root_.Subgroup _root_.ComplexOrder _root_.ENNReal _root_.GRHPack.Finset _root_.Finset _root_.GRHPack.MeasureTheory _root_.MeasureTheory _root_.Real

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {V : Type _} {S : Filling E 𝔰}
  [NormedAddCommGroup V] (A : S.Classes → S.GRes → S.Classes → V) (Ω : Set _) (T : Set ↥(S.G E))
  (Ω' : Set _)

/-- The energy over Ω of a family A of vectors in a normed group: ν⁻² (ν = `Filling.unipCovolume`)
times the sum of ‖A(c, s,
c')‖² over classes c, c' and s ∈ Ω. -/
noncomputable def energy := ∑ c, ∑ c', ∑ s with s ∈ Ω, ‖A c s c'‖ ^ 2 / S.unipCovolume ^ 2

end Filling

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Seesaw.StandardLatticeLevel
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Filling.instFintypeGRes _root_.GRHPack.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHPack.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHPack.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHPack.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Modulus.instFintypeResRing _root_.GRHPack.Modulus.isSchwartzBruhat_liftFn _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.Parameters.instCMTypeE _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instStablyUnramE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.Space.instCoeFunFormForallGComplex _root_.GRHPack.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHPack.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHPack.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHPack.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHPack.Space.instInnerProductSpaceComplexForm _root_.GRHPack.Space.instInvertibleMatrixJ _root_.GRHPack.Space.instNormedAddCommGroupForm _root_.GRHPack.Space.isFiniteMeasure_quotMeasure _root_.GRHPack.Space.peterssonCore _root_.GRHPack.ThetaObject.smoothOfRelativeDimension _root_.GRHPack.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupT _root_.GRHPack.WeilData.hasWeight_upsilonU1_pow _root_.GRHPack.WeilData.hasWeight_upsilonU1_zpow _root_.GRHPack.WeilData.upsilonU1_hasWeight _root_.GRHPack.adeleAlgebra _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousSMulGForall𝔸 _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFinite𝔸f _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instFree𝔸f _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instInvertibleMatrixComplexComplexLinearPart _root_.GRHPack.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureGVolume _root_.GRHPack.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulCommutativeGfUnit _root_.GRHPack.instIsMulRightInvariantGVolume _root_.GRHPack.instIsMulRightInvariantGfVolume _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHPack.instIsProbabilityMeasureSubtypeUnitsMatrixSumFinϱMiddleIndexComplexMemSubgroupGeneralLinearGroupBesselIndexGMiddleGramOfNatMapκUEmbedHVolume _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHPack.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHPack.instIsStdProdHomStdSpace _root_.GRHPack.instIsStdStdSpace _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instMeasurableInvG _root_.GRHPack.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHPack.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNonarchimedeanGroupUnits𝔸f _root_.GRHPack.instNonemptyWeylIndex _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instSFiniteGVolume _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instTraceOne𝔸f _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.isAdelic_Ô _root_.GRHPack.isDualFamily_ratAdeles _root_.GRHPack.isDualFamily_ratMatrices _root_.GRHPack.isProper_pi _root_.GRHPack.isSchwartzBruhat_boxIndicator _root_.GRHPack.isVacuum_vacuumFn _root_.GRHPack.not_isUnit_p _root_.GRHPack.stdLattice.isVacuum_finVac _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.AutChar.apply_det_ratEmbed _root_.GRHPack.Filling.finAdeleMat_smul _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.G.coe_det _root_.GRHPack.G.det_snd _root_.GRHPack.G.mat_ofMat _root_.GRHPack.G.mat_onHom _root_.GRHPack.IsClassFunction _root_.GRHPack.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHPack.IsScalarFrame _root_.GRHPack.Modulus.factor_reduction _root_.GRHPack.Modulus.primAddChar_reduction _root_.GRHPack.Modulus.reduction_algebraMap _root_.GRHPack.Parameters.phi_algebraMap _root_.GRHPack.Parameters.star_ζ _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.Space.Splitting.ActsOnFrame _root_.GRHPack.Space.Splitting.chiAdelic_unitary _root_.GRHPack.Space.Splitting.coord_mul_frame _root_.GRHPack.Space.Splitting.coord_mul_frame_mul _root_.GRHPack.Space.Splitting.isMixedLaw_mixedTerm _root_.GRHPack.Space.boxProd_vacElem _root_.GRHPack.Space.conj_petersson _root_.GRHPack.Space.constantCoeff_jetSeries _root_.GRHPack.Space.finHeisOp_vacElem _root_.GRHPack.Space.formRep_apply _root_.GRHPack.Space.height_pos _root_.GRHPack.Space.heisRep_left_rho _root_.GRHPack.Space.idem_univ _root_.GRHPack.Space.integrated_integrated _root_.GRHPack.Space.jet_jetSeries_eq_theta _root_.GRHPack.Space.omega_finHeisOp _root_.GRHPack.Space.projOn_integrated _root_.GRHPack.Space.projOn_vacElem _root_.GRHPack.Space.projOn_ϱ _root_.GRHPack.Space.projReal_of_mem_finitePart _root_.GRHPack.Space.projReal_vacElem _root_.GRHPack.Space.ratMap_mul_toAdele _root_.GRHPack.Space.semichar_ne_zero _root_.GRHPack.Space.vacElem_mem_finitePart _root_.GRHPack.Std.map_vacElem _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.U.principalMinor_sign_ne_zero _root_.GRHPack.WeilData.baseChange_upsilonU1 _root_.GRHPack.abelianLift_artinMap_adeleNorm _root_.GRHPack.adeleExtension_algebraMap _root_.GRHPack.adeleMap_adeleMap _root_.GRHPack.adeleMap_id _root_.GRHPack.adeleMap_mem_Ohat _root_.GRHPack.adeleNorm_adeleNorm _root_.GRHPack.adeleNorm_algebraMap _root_.GRHPack.adeleNorm_star _root_.GRHPack.adeleOfLocal_mem_integralOff _root_.GRHPack.adelicSum_real_eq_realVec _root_.GRHPack.adelicTent _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.artinMap_locIdele _root_.GRHPack.blockEmb_mem_Gamma_iff _root_.GRHPack.boxIndicator_apply _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.dataInner_pairWeil _root_.GRHPack.detFin _root_.GRHPack.detOn_apply _root_.GRHPack.det_atPlace _root_.GRHPack.det_fst _root_.GRHPack.dsCoeff_neg _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.evalPlaces_adeleOfLocal _root_.GRHPack.finVec_zero _root_.GRHPack.fockMatrixCoeff _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.genIndex_algebraMap _root_.GRHPack.holMinorsPi_one _root_.GRHPack.ideleModule_pos _root_.GRHPack.ideleModule_principal_eq_one _root_.GRHPack.intAdeleMap_iterate _root_.GRHPack.intDiagonal _root_.GRHPack.isAccretive_blockDiagPart_inv_mul _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.latticeMeasure_stdLattice _root_.GRHPack.levelGU_inf_one _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_unitary_fst _root_.GRHPack.pairChar_apply _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.polarisationForm_toRealVectors _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.realVecAction_apply _root_.GRHPack.realVecAction_toRealVectors _root_.GRHPack.realWeil_vacVector_zero _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_eq_mat_mulVec _root_.GRHPack.smul_natCast' _root_.GRHPack.star_evalPlaces _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.star_mem_placesDividing _root_.GRHPack.stdForm_homSigns _root_.GRHPack.stdForm_mul_stdForm_mul _root_.GRHPack.stdLattice.norm_psi₀ _root_.GRHPack.stdLattice.star_mulVec_dot_mulVec _root_.GRHPack.stdLattice.traceOneAdele_add_star _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toRealVectors_smul _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj _root_.GRHPack.unitary_smul_eq_mulVec _root_.GRHPack.volume_codifferent
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Seesaw identity for a chain of theta lifts (see New.Seesaw.SeesawTheorem).

This file: Under `Grading.SpansLattice`, the inclusion U(X) → U(V) maps a congruence
subgroup mod π into `Kf`; base case of the support bound. -/

open _root_.GRHPack.Filling _root_.GRHPack.Matrix _root_.Matrix _root_.GRHPack.Space
variable {E X ι} [Field E] [CMType E] [Fintype ι] [Fintype X] {ε s N} {V : Space E ι ε}
  (Y : Grading V N (X ⊕ _) s) {a π}
attribute [local simp] mul_assoc flagOrder BlockTriangular gradedLatticeBasis diagonal coe_divStar
  division_def

lemma Grading.hasNearLines_zero {x Q K n} (hL : Y.SpansLattice a π (divStar a ^ n)) (l : K ≤ Kf ..)
    (H : ∃ r ∈ Y.besselFin, r * x ∈ K) : Y.HasNearLines a Q n 0 x := by
  obtain ⟨⟨k, h, e⟩, r, hr, hk⟩ := hL, inv_surjective.exists.1 H
  refine ⟨_ * r * _ * (V.xFin * k⁻¹), _, ⟨.mul (M := V.ratCoordMatrixFin r) ?t ?g, by
    simpa using mul_mem h (l hk), (mul_apply_string_of_blockTriangular ?t ?g · |>.trans ?_)⟩,
    fun _ _ ↦ by rw [sub_self]; simp⟩ <;> simp [besselFin,
    mem_besselGroup_iff, ratCoordMatrix_inr, apply_ite, ↓reindex_equiv
    Y.indexEquiv] at hr <;> simp [reindex_equiv Y.indexEquiv, apply_ite Units.val, *] <;> grind

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Selmer.Corepresentable
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHPack.Data.instFactPrimeG _root_.GRHPack.Filling.instFintypeGRes _root_.GRHPack.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHPack.FrobGal.galAct _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.HCParam.HasLargeGap.instInnerProductSpaceComplexSubmoduleElemForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHPack.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instNeZeroNatE _root_.GRHPack.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHPack.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHPack.Lift.DiagTensor.instModule _root_.GRHPack.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHPack.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHPack.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHPack.Lift.KummerChart.instFintypeLetter _root_.GRHPack.Lift.KummerChart.instOverGpSubtypeGMemSubgroupΓ' _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instAlgebraWittFqWittCFlat _root_.GRHPack.Lift.instCoeSortGalLatticeType _root_.GRHPack.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Lift.instFinitePadicIntCarrier _root_.GRHPack.Lift.instFinitePadicIntWittFq _root_.GRHPack.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHPack.Lift.instLinearOrderIdealOb _root_.GRHPack.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHPack.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHPack.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.Modulus.instFintypeResRing _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instCategory _root_.GRHPack.PadicTest.instIsAICR _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.PadicTest.isAdicComplete_prodRing _root_.GRHPack.PadicTest.isLocalization_generic _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.WeilData.hasWeight_upsilonU1_pow _root_.GRHPack.WeilData.hasWeight_upsilonU1_zpow _root_.GRHPack.WeilData.upsilonU1_hasWeight _root_.GRHPack.actAmax _root_.GRHPack.actBPlus _root_.GRHPack.actBcris _root_.GRHPack.actBdR _root_.GRHPack.actBdRPlus _root_.GRHPack.actOFlat _root_.GRHPack.addCommGroupH _root_.GRHPack.exists_padicTest_cover _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.finite_torsionBy _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.flat_padicInt_of_algebra_padic _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraAinfWittCFlat _root_.GRHPack.instAlgebraBcrisBdR _root_.GRHPack.instAlgebraBcrisOfBPlus _root_.GRHPack.instAlgebraBdROfBdRPlus _root_.GRHPack.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHPack.instAlgebraPadicAlgClBdRPlus _root_.GRHPack.instAlgebraPadicBPlus _root_.GRHPack.instAlgebraPadicComplex_solutions _root_.GRHPack.instAlgebraPadicIntWittVector_solutions _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instAlgebraWittVector_solutions _root_.GRHPack.instAlgebraZModCFlat _root_.GRHPack.instAlgebraZModOFlat _root_.GRHPack.instAwayBPlusCastAinfMuBcris _root_.GRHPack.instCharPResidueFieldOFlat _root_.GRHPack.instCharZeroAmax _root_.GRHPack.instCharZeroBdR _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeSortCrysTestType _root_.GRHPack.instCoeSortGroupOverGpType _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHPack.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHPack.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHPack.instFaithfulSMulAinfBPlus _root_.GRHPack.instFaithfulSMulAinfWittCFlat _root_.GRHPack.instFaithfulSMulBcrisBdR _root_.GRHPack.instFaithfulSMulBdRPlusOfBPlus _root_.GRHPack.instFaithfulSMulPadicIntWittVector_solutions _root_.GRHPack.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFintypeSubmoduleResFieldForall _root_.GRHPack.instFlatAmaxBcris _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instFullPadicTestCommAlgOFlatTilt _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAdicCompleteAinfSpanInsertSetSingletonXi _root_.GRHPack.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHPack.instIsAlgClosedCFlat _root_.GRHPack.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHPack.instIsCellOC _root_.GRHPack.instIsDiscreteValuationRingBdRPlus _root_.GRHPack.instIsDomainAmax _root_.GRHPack.instIsDomainBPlus _root_.GRHPack.instIsDomainBcris _root_.GRHPack.instIsDomainBdRPlus _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLevelLevelOf _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsOpenUnitsLocProd _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsScalarTowerBcrisBdR _root_.GRHPack.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHPack.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHPack.instIsScalarTowerPadicIntPadicBPlus _root_.GRHPack.instIsScalarTowerPadicIntWittVector_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHPack.instIsTorsionFreeBcrisTensorProductPadicInt _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHPack.instMulSemiringActionCFlat _root_.GRHPack.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPerfectRingCarrierObjCommAlg _root_.GRHPack.instPerfectRingMultiplicativeOfModuleNNRat_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulCommClassFrobGalPadicBcris _root_.GRHPack.instSMulCommClassPadicIntOfIsScalarTowerOfSMulDistribClassAinf _root_.GRHPack.instSMulCommClassPadicIntWittVector_solutions _root_.GRHPack.instSMulDistribClassAinfWittCFlat _root_.GRHPack.instSMulDistribClassFrobGalAinfAmax _root_.GRHPack.instSMulDistribClassFrobGalAinfBPlus _root_.GRHPack.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHPack.instSMulDistribClassFrobGalBcrisOfBPlus _root_.GRHPack.instSMulDistribClassGpBcrisBdR _root_.GRHPack.instSMulDistribClassGpBdR _root_.GRHPack.instSMulDistribClassGpBdRPlus _root_.GRHPack.instSMulDistribClassGpOfFrobGal _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isLocalizationAway_p_bPlus _root_.GRHPack.isProper_pi _root_.GRHPack.isSchwartzBruhat_boxIndicator _root_.GRHPack.not_isUnit_p _root_.GRHPack.perfectRing_locConstAlg
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.rescale_smul _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Set-up for this proof: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols,
Herbrand quotient. Source: J.-P. Serre, Galois Cohomology (1997); Neukirch–Schmidt–Wingberg,
Cohomology of Number Fields (2nd ed. 2008), Ch. I, VI; Atiyah–Wall, Cohomology of groups, in
Cassels–Fröhlich (1967), IV §8. Form here: Explicit continuous cocycles only; Shapiro's lemma only
as injectivity; corestriction is summation on functions on a coset space; Tate's lemma on the
Herbrand quotient is an index formula for a group of prime order.

Set-up for this proof: Ribet's method with congruent blocks and tied auxiliary primes. Ribet's
method in any rank, with congruent blocks and tied primes, gives a Hecke element, polynomial in the
tie parameters, that kills a determinant vanishing on lifts modulo the ties. On lifts it has no term
below the product of all parameters, whose coefficient has valuation bounded without the even
classes. Literature: Fitting-ideal forms of Ribet's method are known for distinct blocks in any rank
and congruent characters in rank 2. Related work: Dasgupta–Kakde–Silliman–Wang, The residually
indistinguishable case of Ribet's method for GL2, 2023; Bellaïche–Chenevier, Families of Galois
representations and Selmer groups, 2009; Urban, Selmer groups and the Eisenstein–Klingen ideal,
2001.

Part of: One anticyclotomic twist makes all Selmer groups short (see New.Selmer.TwistForRows).

Part of: Tied conditions at new primes shrink Selmer groups (see New.Selmer.TwistTheorem).

This file: New primes with anticyclotomic characters, auxiliary sets, families of interpolated
L-values. Anticyclotomic character of order ℓ^N ramified at one new prime with prescribed Frobenius.
Even classes, new places with tame generators, triangular system of primes. Balanced
representations, pencils of tied primes, ties, twists at a point. Selmer groups are finitely
presented: cocycles unramified off S read at finitely many points. -/

open _root_.Fintype _root_.IsDiscreteValuationRing _root_.Module _root_.Multiplicative _root_.NonarchimedeanGroup _root_.GRHPack.QZ _root_.QuotientGroup _root_.GRHPack.Set _root_.Set
  _root_.GRHPack.Subgroup _root_.Subgroup _root_.Submodule _root_.Matrix.Module

variable (E) [Field E] [UnramCMField E] {E'} [Field E'] [UnramCMField E'] (S I' :
  Finset (FinPlace E')) {q ℓ : ℕ}

variable {E : Type} [Field E] [UnramCMField E]

/-- A family: continuous characters ν_i and values val(I, χ), a fixed integral combination of
values of χ for auxiliary I, with val(∅, 1) ≠ 0; for χ anticyclotomic of modulus I, adding P
raises the valuation by ≤ 8c if all v(1 − ν_iχ^{±1}(Frob_P)) ≤ c. -/
structure IsFamily (S : Finset (FinPlace E)) {ℓ : ℕ} {T} [ThePrime ℓ] (ν :
  T → Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ) (val : _ → (Gal(Ω/E) →* PadicAlgCl ℓ) → _) where
  continuous_unitary i : Continuous (ν i)
  exists_interp I : IsAuxiliary S I → ∃ (α : Type) (_ : Fintype α) (g c : α → _),
    (∀ a, ‖c a‖ ≤ 1) ∧ ∀ χ, val I χ = ∑ a, c a * χ (g a)
  val_insert_le I : ∀ P ∉ I, IsAuxiliary S (insert P I) → ∀ χ, IsFromU1 (placesDividing E ℓ) I χ →
    ∀ (A : ClosurePlace) φ, IsPlaceOver A P → IsFrob A P.q φ → ∀ c : NNReal, (∀ i (t : ℤˣ),
    ellVal (1 - (ν i φ).1 * χ φ ^ t.1) ≤ c) → ellVal (val (insert P I) χ) ≤ ellVal (val I χ) + 8 * c
  val_empty_ne_zero : val ∅ 1 ≠ 0

variable {E₁ : Type} [Field E₁] [UnramCMField E₁] {ℓ' : ℕ} [ThePrime ℓ] {E Λ J : Type} [Field E]
  [UnramCMField E] [CommRing Λ] {e'} (ν) (w' : J → FinPlace E) (τ φ :
  J → Gal(Ω/E)) (a' : Gal(Ω/E)) (S Q : Finset (FinPlace E))

/-- The even classes: locally constant cocycles c in (O/ℓ^ν)(−e), unramified off ℓ, S and S̄,
with c(g^c) = c(g), vanishing on the elements of decomposition groups above ℓ in ker cyc. -/
def evenClasses (O : CoeffRing ℓ) S ν e := {c ∈ selmerModule (tateTwist ℓ E O e)
  (placesDividing E ℓ ∪ .conjClosure S) ∅ (QuotSpan (ℓ ^ ν : ↑O)) |
  (∀ g, c (conjGal g) = c g) ∧ ∀ g ∈ shaLocalSet ℓ E 1, c g = 0}

/-- Each w_j is a place not above ℓ, φ_j fixes the ℓ^ν-th roots of unity, and τ_j is the chosen
tame generator at some place over w_j. -/
def IsNewPlaces (w : J → FinPlace E) (τ φ : J → Gal(Ω/E)) := ∀ j, w j ∉ placesDividing E ℓ ∧
  cycCharMod Ω (ℓ ^ ν) (φ j) = 1 ∧ ∃ A, ∃ h : IsPlaceOver A (w j), h.tameGenerator = τ j

/-- Ordered places w_j, serving twists 0 < ty_j < t, cut down the even classes modulo ℓ^ν one
after another up to ℓ^h; a separates the characters cyc^{−e} up to ℓ^h; c bounds the total
cost. -/
structure IsPrimeTriangle (w : J → FinPlace E) (τ φ : J → Gal(Ω/E)) (a : Gal(Ω/E)) [LinearOrder J]
  [Fintype J] (t) (ty : J →o {e : Fin t // 0 < e.1}) (h c) where
  isNewPlaces : IsNewPlaces ν w τ φ
  detect : ∃ s : Finset _, (card J + s.card) * h ≤ c ∧ ∀ (O : CoeffRing ℓ) e, ∀ z ∈ selmerModule
    (tateTwist ℓ E O e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ ν : ↑O)), (∀ g ∈ s, z g = 0) → z = 0
  prod_dvd (e : Fin t) : ∏ k ∈ {e}ᶜ, ((cycChar Ω ℓ a⁻¹ ^ e.1).1 - (cycChar Ω ℓ a⁻¹ ^ k.1).1) ∣ ℓ ^ h
  step O j : ∀ z ∈ evenClasses O (.range w) ν (ty j).1, (∀ i < j,
    z (τ i) = 0 ∧ ((ty i).1 = (ty j).1 → z (φ i) = 0)) → ℓ ^ h • z (τ j) = 0
  coboundary (O : CoeffRing ℓ) e : let d g := cycInv ℓ E O g ^ e.1.1 - 1
    2 ^ 2 * d a ^ 2 ∣ (ℓ ^ h : ↑O) ∧ ∀ z ∈ evenClasses O ∅ ν e.1, (∀ j, ty j = e → z (φ j) = 0) →
               ∀ g, d a • (z + z) g = d g • (z + z) a

/-- Q is auxiliary for S and prime to ℓ, ψ is anticyclotomic of modulus Q, and ∑_{P∈Q} v(ψ(σ_P)
− 1) ≤ c, σ_P the tame generator at some place over P. -/
def IsAuxTwist (ψ : Gal(Ω/E) →* PadicAlgCl ℓ) c := IsAuxiliary S Q ∧ IsFromU1 (placesDividing E ℓ) Q
  ψ ∧ ∃ σ, IsNewPlaces 0 ((↑) : Q → _) σ 1 ∧ ∑ k, ellVal (ψ (σ k) - 1) ≤ c

variable {e} {ν : ℕ} {w₁ : J → FinPlace E} {τ φ : J → Gal(Ω/E)} (hw :
  IsNewPlaces ν w₁ τ φ) {n : Type} [Fintype n]

variable (ℓ : ℕ) [ThePrime ℓ] {E ι G O O' n σ : Type} [Field E] [UnramCMField E] [CommRing O]
  [CommRing O'] [Fintype n] [Fintype σ] [Monoid G] {q : ℕ} [NeZero q] (h : σ → G →* Multiplicative
  (ZMod q)) (y : σ → O) (hy : ∀ j, y j ^ q = 1) (S S₀ J : Finset (FinPlace E)) (l M : ℕ)

/-- For finite sets S, J of places of E, the union of S, J and the complex conjugate of J. -/
@[grind] noncomputable def unionWithConj := S ∪ (J ∪ J.image star)

/-- The character g ↦ ∏_j y_j^{h_j(g)} of G with values in O, for homomorphisms h_j to ℤ/q and
q-th roots of unity y_j. -/
@[simps] def pointChar : G →* O := ⟨⟨fun g ↦ ∏ j, y j ^ (h j g).toAdd.val, by simp⟩, by
  simp [ZMod.val_add, ← pow_eq_pow_mod, *, pow_add]⟩

/-- For e: O' → O, ρ over O' and y in O^σ, the matrix function g ↦ ∏_j y_j^{h_j(g)}·e(ρ(g)) over
O, exponents taken in [0, q). -/
def twistAtPoint (e : O' →+* O) (ρ : G → Matrix n n _) g :=
  (∏ j, y j ^ (h j g).toAdd.val) • (ρ g).map e

/-- The reduction modulo l^M of a matrix representation ρ over O. -/
noncomputable def reduceModPow (ρ : G →* Matrix n n O) :=
  (algebraMap O (QuotSpan (l ^ M : O))).mapMatrix.1.comp ρ

/-- ρ is balanced up to β: continuous modulo ℓ^M, unramified off S, spanning all matrices, more
than 4n + 2 residues, coboundaries obeying L; γ, inertial at S off ℓ, and γ^{−c} act by one
scalar s with s ± 1 units; some g, g^{−c} act by scalars α, α', and for a ∣ ℓ^M, Σ_{v∈S}
(least length of `localCocycles`) + n·v(α − cyc(g^c)α') ≤ (|S| + f)·length (O/a)^n + β,
f the number of infinite places of E. -/
structure IsBalanced [PadicIntegerRing O ℓ] (ρ : Gal(Ω/E) →* Matrix n n O) (L γ β M) where
  isLocallyConstant : IsLocallyConstant (reduceModPow ℓ M ρ)
  unramified : ∀ g ∈ inertiaAbove Sᶜ, ρ g = 1
  span_eq_top : span O (.range ρ) = ⊤
  scalar_inertia : γ ∈ inertiaAbove (S \ placesDividing E ℓ) ∧
    ∃ s : O, (ρ (conjGal γ)⁻¹ = s • 1 ∧ ρ γ = s • 1) ∧ IsUnit (s + 1) ∧ IsUnit (s - 1)
  lt_card_residue : 4 * card n + 2 < .card (IsLocalRing.ResidueField O)
  coboundary_mem (a : O) (b : n → QuotSpan a) : (ρ · • b - b) ∈ obeying (O := O) L _
  local_length_le : ∃ g α α', (ρ g = α • 1 ∧ ρ (conjGal g)⁻¹ = α' • 1) ∧ ∀ a : O, a ∣ ℓ ^ M →
    ∑ v ∈ S, (⨅ A : {A // IsPlaceOver A v},
    length O (localCocycles ρ L A.1 (QuotSpan a))) + card n * addVal O (α - cycCharIn O Ω
    ℓ (conjGal g) * α') ≤ (S.card + numInfPlaces E) • length O (n → QuotSpan a) + β

/-- An auxiliary set J with anticyclotomic characters h_w modulo ℓ^N, Frobenii φ_v and slopes,
and P₀ ∈ J with φ_{P₀} ∈ W; for v ≠ P₀, h_w(φ_v) is 1 if w = P₀, else 0; U_i holds at φ_v,
φ_v^{−c} where slope i is nonzero. -/
structure IsPencil (U : ι → _ → Prop) (W : Set _) (N P₀ J) (x : _ →
  AuxPrimeData E (ℓ ^ N) × (ι → O)) where
  auxiliary : IsAuxiliary S₀ J
  helper_mem : P₀ ∈ J
  anticyclotomic : ∀ v ∈ J, IsAnticyclotomicAt (placesDividing E ℓ) v (x v).1
  char_frob : ∀ v ∈ J, v ≠ P₀ → ∀ w ∈ J, (x w).1.h (x v).1.φ = ite (w = P₀) (.ofAdd 1) 1
  helper_near : (x P₀).1.φ ∈ W
  frob_trivial : ∀ v ∈ J, ∀ i, (x v).2 i ≠ 0 → ∀ b, U i (idOrConjInv b (x v).1.φ)

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Selmer.ReciprocityLaw
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Data.instFactPrimeG _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHPack.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHPack.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHPack.Lift.DiagTensor.instModule _root_.GRHPack.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHPack.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHPack.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHPack.Lift.KummerChart.instFintypeLetter _root_.GRHPack.Lift.instCoeSortGalLatticeType _root_.GRHPack.Lift.instFinitePadicIntCarrier _root_.GRHPack.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHPack.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instCategory _root_.GRHPack.PadicTest.instIsAICR _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.PadicTest.isAdicComplete_prodRing _root_.GRHPack.PadicTest.isLocalization_generic _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.WeilData.hasWeight_upsilonU1_pow _root_.GRHPack.WeilData.hasWeight_upsilonU1_zpow _root_.GRHPack.WeilData.upsilonU1_hasWeight _root_.GRHPack.addCommGroupH _root_.GRHPack.exists_padicTest_cover _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHPack.instAlgebraPadicComplex_solutions _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instAlgebraZModCFlat _root_.GRHPack.instAlgebraZModOFlat _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeSortCrysTestType _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHPack.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatAmaxBcris _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instFullPadicTestCommAlgOFlatTilt _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsCellOC _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsOpenUnitsLocProd _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHPack.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPerfectRingCarrierObjCommAlg _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.isSchwartzBruhat_boxIndicator _root_.GRHPack.not_isUnit_p _root_.GRHPack.perfectRing_locConstAlg
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Triangular Taylor–Wiles primes controlling the even classes (see
New.Selmer.TrianglePrimes).

This file: A value of an even class vanishes if all its cyclic images vanish. Odd Kummer-type maps
with reciprocity law against even classes, primitive, with prescribed zeros. -/

open _root_.Classical _root_.GRHPack.Finset _root_.Finset _root_.Function _root_.NumberField _root_.GRHPack.selmerZ1 _root_.GRHPack.Subgroup _root_.Subgroup _root_.NumberField.IsCMField
variable {ℓ} [ThePrime ℓ] {E : Type} [Field E] [UnramCMField E] (r : ℕ) (w : FinPlace E)

/-- A triple (w, A, σ): w a place of prime norm not above ℓ, A a place of Ω over w, σ a
geometric Frobenius at A fixing μ_{ℓ^r}. -/
def IsSplitPlace (x : FrobeniusDatum E) := ↑ℓ ∉ x.w.1 ∧ cycCharMod Ω (ℓ ^ r) x.frob = 1

/-- The prime of the maximal real subfield E⁺ below w. -/
noncomputable abbrev primeBelowPlus := w.below (maximalRealSubfield E)

/-- A locally constant z with values in ℤ/ℓ^r, on the kernel of cyc mod ℓ^r an odd homomorphism
of twist e + 1, with a reciprocity law off the finite set T bounding the ramification of
even cocycles of twist −e that vanish on Φ. -/
structure IsLaw e (Φ : Set _) (T : Finset _) (z : Gal(Ω/E) → ZMod (ℓ ^ r)) where
  isLocallyConstant : IsLocallyConstant z
  map_conj_mul g a b : cycCharMod Ω (ℓ ^ r) a = 1 → cycCharMod Ω (ℓ ^ r) b = 1 →
    z (g * a * g⁻¹ * b) = cycCharMod Ω (ℓ ^ r) g ^ (e + 1) * z a + z b
  odd b : cycCharMod Ω (ℓ ^ r) b = 1 → z (conjGal b) = -z b
  reciprocity {J : Type} [Fintype J] (x : J → _) : Injective (primeBelowPlus <| x · |>.w) → (∀ j,
    IsSplitPlace r (x j) ∧ primeBelowPlus (x j).w ∉ T) → ∀ j, (∀ i ≠ j, z (x i).frob = 0) → ∀ O,
    ∀ c ∈ evenClasses O (.range (x · |>.w)) r e,
    (∀ g ∈ Φ, c g = 0) → ∀ n : ℕ, 2 * z (x j).frob ∣ n → n • c (x j).isPlaceOver.tameGenerator = 0

end GRHPack


