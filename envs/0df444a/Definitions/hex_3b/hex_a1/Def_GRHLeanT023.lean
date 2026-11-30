-- Prove2me | Definitions.hex_3b.hex_a1.Def_GRHLeanT023
-- name    : GRHLeanT023
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T18:05:53.50448+00:00
-- url     : https://prove2.me/theorems/3ba1b8d2-ec69-5ca0-a866-9bb3fc345e32
-- title:
--   Definitions bundle GRHLeanT023 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 97 declarations of that development: 24 definitions, 2 inductive types or structures, 7 instances and 64 theorems. The definitions and types are `GRHLean.Comparison.id`, `GRHLean.DiscreteUnits.ofBase`, `GRHLean.HasFundDomain`, `GRHLean.HasPrimeDensity`, `GRHLean.IsClassOfInv`, `GRHLean.IsCovolOneLattice`, `GRHLean.IsLocalArtin`, `GRHLean.IsLocalGalois`, `GRHLean.IsPlaceOver`, `GRHLean.IsTotallyPositive`, `GRHLean.IsUniformiser`, `GRHLean.QZ.expUnit`, `GRHLean.QZ.ofZMod`, `GRHLean.QZChar`, `GRHLean.QZChar.abelianLift`, `GRHLean.QZChar.ker`, `GRHLean.QZChar.toHom`, `GRHLean.centrePrime`, `GRHLean.classOfInv`, `GRHLean.cyclicClass`, `GRHLean.heckeCoeff`, `GRHLean.inertiaGroup`, `GRHLean.localArtin`, `GRHLean.ordRat`, `GRHLean.placeOver`, `GRHLean.residueCard`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.AdditiveCharDefs`, `Lib.Adelic.Adeles.AdeleIdempotent`, `Lib.Adelic.Adeles.RationalPoints`, `Lib.ClassField.GaloisCohomology.CyclicClass`, `Lib.ClassField.HeckeL.EulerProduct`, `Lib.ClassField.Places.CyclotomicCharacter`, `Lib.ClassField.Places.GaloisDefs`, `Lib.ClassField.Places.LocalDefs`, `Lib.ClassField.Places.Places`, `Lib.ClassField.Places.ProfiniteGalois`, `Lib.Cohomology.Etale.Defs`, `Lib.General.Analysis.FundamentalDomain`, `Lib.General.Analysis.HolomorphicIntegral`, `Lib.General.Groups.RatModInt`, `Lib.General.Measure.HaarModulus`.
--
--   **Imports.** It imports the bundles `GRHLeanT011`, `GRHLeanT013` and `GRHLeanT014` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT035`, `GRHLeanT036`, `GRHLeanT037`, `GRHLeanT039`, `GRHLeanT042`, `GRHLeanT043` and `GRHLeanT044`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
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
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.RootSystem.Defs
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
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_88.hex_c0.Def_GRHLeanT011
import Definitions.hex_8d.hex_19.Def_GRHLeanT013
import Definitions.hex_0c.hex_20.Def_GRHLeanT014

section
-- module Solutions.GRHLean.Lib.Adelic.Adeles.AdditiveCharDefs
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGfForall𝔸f _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarStable𝔸fÔ _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceGeneralLinearGroup𝔸f _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingSubtype𝔸fMemSubringÔ _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.G.mat_fst _root_.GRHLean.G.mat_mul _root_.GRHLean.G.mat_ofMat _root_.GRHLean.G.mat_one _root_.GRHLean.G.mat_snd _root_.GRHLean.Gf.codRestrict_apply _root_.GRHLean.Gf.coe_inv _root_.GRHLean.Gf.coe_mul _root_.GRHLean.Gf.coe_mul' _root_.GRHLean.Gf.coe_one _root_.GRHLean.Gf.subtype_apply _root_.GRHLean.IsClassFunction _root_.GRHLean.Kf.map_apply _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleMap_adeleMap _root_.GRHLean.adeleMap_id _root_.GRHLean.adelicTent _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coe_star_Ô _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjTranspose_map_toAdele _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.det_star _root_.GRHLean.entryMask _root_.GRHLean.evalAt_locGL _root_.GRHLean.evalAt_locGL_of_ne _root_.GRHLean.finAdele_add_apply _root_.GRHLean.finAdele_natCast_apply _root_.GRHLean.finAdele_neg_apply _root_.GRHLean.finAdele_one_apply _root_.GRHLean.finAdele_pow_apply _root_.GRHLean.finAdele_sub_apply _root_.GRHLean.finAdele_zero_apply _root_.GRHLean.ideleAbs_nonneg_and_ne_zero _root_.GRHLean.ideleAbs_pos _root_.GRHLean.ideleAbs_star _root_.GRHLean.ideleAt_locIdele _root_.GRHLean.ideleAt_locIdele_of_ne _root_.GRHLean.idem_mem_Ô _root_.GRHLean.idem_of_mem _root_.GRHLean.idem_of_notMem _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_stdForm _root_.GRHLean.isUnit_Ô _root_.GRHLean.locIdele_of_ne _root_.GRHLean.locIdele_same _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mem_idelesUnitOff _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.reduceAt_algebraMap _root_.GRHLean.reduceAt_eq_zero _root_.GRHLean.reduceAt_idem _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.stdForm_conjTranspose _root_.GRHLean.stdForm_mul_self _root_.GRHLean.stdForm_one _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toAdele_half_add_half _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj _root_.GRHLean.v_star_apply
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Self-duality of a number field in its adeles; strong approximation; Poisson inequality
(known result; see Lib.Adelic.Adeles.OneSidedPoisson).

This file: Standard additive character of the adeles; normalised Haar measures; topological
instances. -/

noncomputable section

open _root_.NumberField _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.FourierTransform _root_.Algebra _root_.AddChar _root_.QuotientAddGroup


variable (E) [Field E] [NumberField E]

variable {E n} (w : FinPlace E) [Fintype n] (J : Matrix n n ℂ)

instance instIsAddHaarMeasure𝔸fVolume : IsAddHaarMeasure (@volume (𝔸f E) _) := .nnreal_smul _ (by simp)

instance instSigmaFinite𝔸fVolume : SigmaFinite (@volume (𝔸f E) _) := inferInstance

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Adelic.Adeles.AdeleIdempotent
attribute [-instance] _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instBorelSpace𝔸 _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGfForall𝔸f _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasure𝔸fVolume _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarStable𝔸fÔ _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instMeasureSpace𝔸f _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceGeneralLinearGroup𝔸f _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSecondCountableTopology𝔸f _root_.GRHLean.instSigmaFinite𝔸fVolume _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Idempotents of sets of places, reduction maps, conjugation on integral finite adeles. -/

open _root_.NumberField _root_.RestrictedProduct _root_.Valued _root_.StarSubsemiring _root_.Ideal _root_.NumberField.Ideal


variable {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) (x y : 𝔸f E) (w : FinPlace E)

lemma exists_idele_eq_uniformizer_zpow (d : _ → ℤ) (hd : d.HasFiniteSupport) : ∃ x : (𝔸f E)ˣ, ∀ w,
  x.1 w = ↑((uniformizer w)⁻¹ ^ d w) := ⟨mkUnit _ (hd.subset (by aesop_cat)), fun _ ↦ rfl⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Analysis.FundamentalDomain
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceLocField _root_.GRHLean.instBorelSpace𝔸f _root_.GRHLean.instCharZeroLocField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceLocField _root_.GRHLean.instMeasurableSpace𝔸f _root_.GRHLean.instMeasureSpaceLocField _root_.GRHLean.instMeasureSpace𝔸f _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of real and complex analysis (textbook or folklore).

This file: Fourier inversion and uniqueness on a compact abelian quotient, via Stone-Weierstrass.
Mean over compact quotient equals fundamental-domain average; unfolding of sums over a lattice.
Bounded fundamental domain for a number field in adeles, with its volume. -/

open _root_.ContinuousMap _root_.Set _root_.Complex _root_.GRHLean.IsDualFamily _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.NumberField _root_.QuotientAddGroup _root_.Submodule
  _root_.ZSpan _root_.nonZeroDivisors _root_.MeasureTheory.ContinuousMap _root_.MeasureTheory.Measure _root_.NumberField.mixedEmbedding

variable {B} {I : outParam (Type*)} [AddCommGroup B] [TopologicalSpace B]
  [AddCommGroup I] {B₀ : AddSubgroup B} {F : B → ℂ}
  {χ : outParam (I → B → ℂ)}

variable [IsTopologicalAddGroup B]
  [CompactSpace (B ⧸ B₀)]

variable (B₀) [MeasurableSpace B] [BorelSpace B] [PolishSpace B] [LocallyCompactSpace B]
  (μ : Measure B) [DiscreteTopology B₀] [μ.IsAddHaarMeasure] [IsFiniteMeasure (B₀.qms μ)]

/-- Let j = (j₁, j₂): I → V×W be additive on the number field I, j₁ the Minkowski embedding up
to a measure-preserving isomorphism, j₂⁻¹(O) = J, W = j₂(I) + O. Then F×O is a strict
fundamental domain for some bounded measurable F of volume N(J)2^(−r₂)√|disc I|. -/
lemma exists_fundDomain_prod {I V W} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasureSpace V]
    [BorelSpace V] [AddCommGroup W] [Field I] [NumberField I] (j : I →+ V × W) (O : AddSubgroup W)
    (J : (FractionalIdeal (𝓞 I)⁰ I)ˣ) (hO : ∀ a, (j a).2 ∈ O ↔ a ∈ J.1) (hs : ∀ w, ∃ a, w - (j a).2
    ∈ O) : (∃ e : _ ≃ₗ[ℝ] V, MeasurePreserving e ∧ ∀ a, e (mixedEmbedding I a) = (j a).1) → ∃ F,
    MeasurableSet F ∧ Bornology.IsBounded F ∧ volume F = .ofReal J.1.absNorm *
    (2⁻¹ ^ InfinitePlace.nrComplexPlaces I * ‖discr I‖₊.sqrt) ∧ ∀ x, ∃! a, j a + x ∈ F ×ˢ O
  | ⟨e, he, hT⟩ => let b := (fractionalIdealLatticeBasis I J).map e
  ⟨_, by measurability, fundamentalDomain_isBounded b, by
    erw [← he.measure_preimage (by measurability), ← map_fundamentalDomain, e.preimage_image,
      volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_latticeBasis],
    fun x ↦ (hs x.2).rec fun a ha ↦ (Equiv.subRight a).existsUnique_congr_right.1 (by
    simpa [ExistsUnique, add_comm_sub, add_mem_cancel_right ha, b, ← ZSpan.map, hO, ← hT, and_assoc,
      @imp.swap (∀ _, _), mem_span_fractionalIdealLatticeBasis, (mixedEmbedding_injective I).eq_iff,
      vadd_def] using exist_unique_vadd_mem_fundamentalDomain b (x - j a).1)⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Adelic.Adeles.RationalPoints
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarStable𝔸fÔ _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingSubtype𝔸fMemSubringÔ _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.G.mat_ofMat _root_.GRHLean.IsClassFunction _root_.GRHLean.Kf.map_apply _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleMap_adeleMap _root_.GRHLean.adeleMap_id _root_.GRHLean.adelicTent _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coe_star_Ô _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjTranspose_map_toAdele _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.det_star _root_.GRHLean.entryMask _root_.GRHLean.finAdele_add_apply _root_.GRHLean.finAdele_natCast_apply _root_.GRHLean.finAdele_neg_apply _root_.GRHLean.finAdele_one_apply _root_.GRHLean.finAdele_pow_apply _root_.GRHLean.finAdele_sub_apply _root_.GRHLean.finAdele_zero_apply _root_.GRHLean.ideleAbs_nonneg_and_ne_zero _root_.GRHLean.ideleAbs_pos _root_.GRHLean.ideleAbs_star _root_.GRHLean.ideleAt_locIdele _root_.GRHLean.ideleAt_locIdele_of_ne _root_.GRHLean.idem_mem_Ô _root_.GRHLean.idem_of_mem _root_.GRHLean.idem_of_notMem _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_stdForm _root_.GRHLean.isUnit_Ô _root_.GRHLean.locIdele_of_ne _root_.GRHLean.locIdele_same _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mem_idelesUnitOff _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.reduceAt_algebraMap _root_.GRHLean.reduceAt_eq_zero _root_.GRHLean.reduceAt_idem _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.stdForm_conjTranspose _root_.GRHLean.stdForm_mul_self _root_.GRHLean.stdForm_one _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj _root_.GRHLean.v_star_apply
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Number field is a discrete cocompact lattice of covolume one in its adeles. Relative
different and discriminant of CM fields with 5040th roots; trace, norm, real embedding. Rational
points embed injectively and discretely in the adelic unitary group. -/

open _root_.NumberField _root_.NumberField.InfinitePlace _root_.Algebra _root_.Classical _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.Metric _root_.NumberField.IsCMField
  _root_.NumberField.IsTotallyComplex _root_.NumberField.IsTotallyReal

variable {E : Type*} [Field E] [PlaceEmbedding E]

variable (E) [NumberField E] (m n : Type*) {B I} [AddCommGroup B] [AddCommGroup I]
  [TopologicalSpace B] (f : I →+ B) (C : Set B) [MeasureSpace B]

/-- C is compact and contains a measurable set D of volume one such that every x in B has
exactly one a in I with f(a) + x in D. -/
def HasFundDomain := IsCompact C ∧ ∃ D ⊆ C, MeasurableSet D ∧ volume D = 1 ∧ ∀ x, ∃! a, f a + x ∈ D

/-- A lattice of covolume one: a discrete subgroup Λ of B whose translates of one compact set
cover B, with B/Λ compact and of quotient measure one. -/
class IsCovolOneLattice (Λ : AddSubgroup B) extends DiscreteTopology Λ, CompactSpace (B ⧸ Λ),
    IsProbabilityMeasure Λ.qms where exists_compact_cover (Λ) : Λ.Cocpt

variable {E n}

variable {f C} [Fintype n] [IsTopologicalAddGroup B] [SecondCountableTopology B]
  [T2Space B] [LocallyCompactSpace B] [(@volume B _).IsAddHaarMeasure] [IsTotallyComplex E]

/-- Let f: I → B be additive, B a second countable locally compact abelian group with Haar
measure. If a compact set contains a measurable D of volume one whose translates by the
f(a), a in I, partition B, then f(I) is a lattice of covolume one. -/
lemma HasFundDomain.isCovolOneLattice [BorelSpace B] :
    HasFundDomain f C → IsCovolOneLattice f.range :=
  fun ⟨c, D, s, m, v, h⟩ ↦
  have := discreteTopology_of_isOpen_singleton_zero ((⊥ : AddSubgroup f.range).isOpen_of_mem_nhds
    ((nhds_induced _ 0).le ⟨_, volume.sub_mem_nhds_zero_of_addHaar_pos D m (by aesop),
    fun ⟨_, a, rfl⟩ ⟨x, _, y, _⟩ ↦ by simp_all [sub_eq_iff_eq_add, (h y).unique (y₂ := 0)]⟩))
  @.mk _ _ _ _ _ _
    ⟨(top_unique (h ·.out |>.rec (by aesop))).subst (c.image_auto QuotientAddGroup.mk)⟩
  ⟨lintegral_one ▸ (lintegral_congr (h · |>.rec fun a _ ↦ by
    simp; rw [tsum_eq_single ⟨_, a, rfl⟩] <;> simp_all [f.range.vadd_def]; grind)).trans
  ((lintegral_addOrbitMeasure_lintegral
  (measurable_one.indicator m)).trans (by aesop))⟩ ⟨C, c, (h · |>.rec (by tauto))⟩

/-- Let K be a number field, e a volume-preserving linear isomorphism from its Minkowski space
to V, j the diagonal map K → V × 𝔸_f. For some R > 0, the closed R-ball times Ô is compact
and contains a fundamental domain of volume one for j (`HasFundDomain`). -/
lemma exists_hasFundDomain {K V} [NormedRing V] [NormedSpace ℝ V] [ProperSpace V] [MeasureSpace V]
    [BorelSpace V] [Field K] [NumberField K] (φ : K →+* V)
    (h : ∃ e : _ ≃ₗ[ℝ] V, MeasurePreserving e ∧ ∀ a, e (mixedEmbedding K a) = φ a) :
    ∃ R > 0, HasFundDomain (φ.prod (algebraMap K _)).toAddMonoidHom (closedBall 0 R ×ˢ Ô K) :=
    (exists_fundDomain_prod _ (Ô K).toAddSubgroup 1 (by simp [@IsIntegralClosure.isIntegral_iff
  (𝓞 K)]) exists_sub_mem_Ô h).elim fun _ ⟨m, b, v, u⟩ ↦ (b.subset_closedBall_lt 0 0).imp fun _ r ↦
  ⟨r.1, (isCompact_closedBall ..).prod isCompact_Ô, _, by grind, m.prod isOpen_Ô.measurableSet, by
    simp [← ENNReal.toReal_eq_one_iff, Measure.volume_eq_prod, volÔ, field, discr_ne_zero, v], u⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.Places.GaloisDefs
attribute [-instance] _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.finiteDimensional_fixedFieldOf _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsGaloisGroupRingOfIntegers_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProGaloisAlgEquivOfIsGalois _root_.GRHLean.instIsProGaloisSubtypeMemSubgroupIntermediateFieldFixedFieldOf _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isGalois_fixedFieldOf _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Profinite Galois groups, local fields, places, decomposition, inertia, Frobenius,
cyclotomic character. -/

noncomputable section

open _root_.NumberField _root_.Pointwise _root_.MulAction _root_.Units _root_.NumberField.Units _root_.MulSemiringAction _root_.ValuationSubring _root_.SetLike


variable (O Γ : Type*) (K Ω : outParam Type*) [Group Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] (l : ℕ) [Fact l.Prime] [CommRing O] [Algebra ℤ_[l] O]

variable {Ω} (A : ValuationSubring Ω)

/-- Γ = Gal(Ω/K) with Ω algebraically closed of characteristic 0 stabilises A, and A ∩ K is a
discrete valuation ring with finite residue field: K is a henselian local field. -/
class IsLocalGalois (A : outParam (ValuationSubring Ω)) [TopologicalSpace Γ] extends IsProGalois Γ K
  Ω, IsAlgClosed Ω, CharZero Ω where
  mem_decompGroup g : g ∈ decompGroup Γ A
  dvr : IsDiscreteValuationRing (valRingBelow K A)
  finite_residue : Finite (IsLocalRing.ResidueField (valRingBelow K A))

variable {Γ K} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

/-- The valuation subring A of Ω lies over the prime v of K: an integer of K is in the maximal
ideal of A exactly when it lies in v. -/
def IsPlaceOver := ∀ x : 𝓞 K, A.valuation (algebraMap K Ω x) < 1 ↔ x ∈ v.asIdeal

variable {A q} {σ τ g : Γ} {Γ' Ω'} [Group Γ'] [Field Ω'] [MulSemiringAction Γ' Ω'] {φ : Γ' → Γ}
  {j : Ω →+* Ω'} (e : ∀ g x, j (φ g • x) = g • j x) {A' s q'} (h : IsFrob A q σ)

lemma smul_eq_comap : g • A = A.comap (toRingHom _ _ g⁻¹) := ext' (Set.preimage_smul_inv ..).symm

attribute [local simp↓] IsFrob mem_decompGroup_iff mul_smul smul_sub val_comap_lt_one

lemma val_smul_lt_one (g : Γ) {x} : (g • A) (g • x) < 1 ↔ A x < 1 := by rw [smul_eq_comap]; simp

include e

lemma decompGroup.map : s ∈ decompGroup _ A' → φ s ∈ decompGroup Γ (A'.comap j) := by aesop

lemma IsFrob.map : IsFrob A' q s → IsFrob (A'.comap j) q (φ s) := by simp_all

omit e
include h

/-- If σ is a Frobenius at A for the exponent q, then στ is a Frobenius for qq' exactly when τ
is a Frobenius for q'. -/
lemma IsFrob.mul_iff : IsFrob A (q * q') (σ * τ) ↔ IsFrob A q' τ := (mul_mem_cancel_left h.1).and
  (forall₂_congr fun x _ ↦ .trans (by simp [pow_mul']; rfl) ((add_mem_cancel_right
  (H := A.nonunits) (h.2 (x ^ q') (by grind [pow_le_one']))).trans (h.1 ▸ val_smul_lt_one σ)))

lemma IsFrob.pow n : IsFrob A (q ^ n) (σ ^ n) := n.rec (by simp) (by grind [mul_iff, pow_succ])

variable (Γ A) in
/-- The inertia group of A: the σ in Γ stabilising the valuation subring A with σx − x in the
maximal ideal for every x in A. -/
def inertiaGroup : Subgroup Γ :=
  ⟨⟨⟨{σ | IsFrob A 1 σ}, (·.mul_iff.2)⟩, by simp⟩, (·.mul_iff.1 (by simp))⟩

lemma IsFrob.inv_mul : IsFrob A q τ → σ⁻¹ * τ ∈ inertiaGroup Γ A := h.mul_iff.1 ∘ by simp

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.GaloisCohomology.CyclicClass
attribute [-instance] _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand
quotient (known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

This file: Discrete Q/Z, continuous characters and the cyclic symbol δχ ∪ w. -/

noncomputable section

instance instTopologicalSpaceQZ : TopologicalSpace QZ := ⊥

instance instDiscreteTopologyQZ : DiscreteTopology QZ := ⟨rfl⟩

variable (a : QZ) {R} (G) {M} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M]
  [Module R M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation R G M)

/-- Continuous characters `G → ℚ/ℤ`. -/ abbrev QZChar := Z1 (.trivial ℤ G QZ)

variable {G}

/-- The class δχ ∪ w in H²(G,M) of the cocycle (g,h) ↦ carry(χ(g), χ(h))·w, biadditive in the
character χ: G → ℚ/ℤ and the invariant w. -/
def cyclicClass : QZChar G →+ ρ.invariants →+ H2 ρ := by refine (.mk' (fun χ ↦ .mk' (fun w ↦
  ⟦⟨fun p ↦ (χ.1 p.1).carry (χ.1 p.2) • w, χ.2.imp (by fun_prop) ?_⟩⟧) ?_) fun ⟨χ, _, _⟩ ⟨ψ, _, _⟩ ↦
  AddMonoidHom.ext fun w ↦ QuotientAddGroup.eq_iff_sub_mem.2 ⟨fun g ↦
  (χ g).carry (ψ g) • -w, by fun_prop, ?_⟩) <;> intros <;>
  simp_all [(ρ.mem_invariants _).1 (Subtype.prop _)] <;>
  first | rfl | (match_scalars; qify; grind)
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.HeckeL.EulerProduct
attribute [-instance] _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instBorelSpace𝔸 _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGfForall𝔸f _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeSubmoduleResFieldForall _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAddHaarMeasure𝔸fVolume _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStarStable𝔸fÔ _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceLocField _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instMeasureSpace𝔸f _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceGeneralLinearGroup𝔸f _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSecondCountableTopology𝔸f _root_.GRHLean.instSigmaFinite𝔸fVolume _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.FinPlace.mem_comap _root_.GRHLean.G.mat_fst _root_.GRHLean.G.mat_mul _root_.GRHLean.G.mat_ofMat _root_.GRHLean.G.mat_one _root_.GRHLean.G.mat_snd _root_.GRHLean.Gf.codRestrict_apply _root_.GRHLean.Gf.coe_inv _root_.GRHLean.Gf.coe_mul _root_.GRHLean.Gf.coe_mul' _root_.GRHLean.Gf.coe_one _root_.GRHLean.Gf.mem_supportedOn _root_.GRHLean.Gf.mem_trivialOn _root_.GRHLean.Gf.subtype_apply _root_.GRHLean.IsClassFunction _root_.GRHLean.Kf.map_apply _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleMap_adeleMap _root_.GRHLean.adeleMap_id _root_.GRHLean.adelicTent _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.atPlace_atSplit _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjTranspose_map_toAdele _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.det_star _root_.GRHLean.entryMask _root_.GRHLean.evalAt_locGL _root_.GRHLean.evalAt_locGL_of_ne _root_.GRHLean.ideleAbs_nonneg_and_ne_zero _root_.GRHLean.ideleAbs_pos _root_.GRHLean.ideleAbs_star _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.isUnit_stdForm _root_.GRHLean.iwahoriDegree _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.stdForm_conjTranspose _root_.GRHLean.stdForm_mul_self _root_.GRHLean.stdForm_one _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toAdele_half_add_half _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj _root_.GRHLean.volume_LocInt _root_.GRHLean.volume_Ô
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hecke L-functions: Euler product, continuation to s = 1, non-vanishing, prime densities
(known result; see Lib.ClassField.HeckeL.HeckeContinuation).

Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes (known
result; see Lib.ClassField.Places.LocalFrobenius).

This file: Finite ideles: principal, local, S-ideles, openness, compactness, almost-everywhere
unramified characters. Euler products over primes of a number field, Dirichlet density, Dirichlet
series identity. -/

noncomputable section

open _root_.IsDedekindDomain _root_.Set _root_.Units _root_.IsDedekindDomain.FiniteAdeleRing
variable {K} [Field K] [NumberField K]

variable (S : Set (FinPlace K)) (a : (𝔸f K)ˣ) (v : FinPlace K)

variable {S a v w}

lemma idelesUnitOff_mono {T} : S ⊆ T → idelesUnitOff S ≤ idelesUnitOff T := biInf_mono ∘ by tauto

lemma isCompact_idelesUnitOff_empty : IsCompact (SetLike.coe (@idelesUnitOff K _ _ ∅)) :=
  coe_idelesUnitOff_empty.substr ((Ô K).units_isCompact isCompact_Ô)

lemma exists_finset_cover_mulSupport_ideleAt {U} (h : IsOpen U) (e : 1 ∈ U) : ∃ T :
  Finset (FinPlace K), (idelesUnitOff ∅).carrier \ U ⊆ ⋃ v ∈ T, (ideleAt v).ker.carrierᶜ :=
  (isCompact_idelesUnitOff_empty.diff h).elim_finite_subcover _
  (continuous_ideleAt · |>.isOpen_mulSupport) fun a b ↦ by
  simpa [ideleAt, ← val_inj, DFunLike.ext_iff] using (by grind : a ≠ 1)

/-- A closed subgroup H of the finite ideles contains a as soon as it contains, for every place
v, the idele with component a_v at v and 1 elsewhere. -/
lemma mem_of_locIdele_mem {H : Subgroup _} (h : IsClosed H.carrier) (ha : ∀ v,
  locIdele v (ideleAt v a) ∈ H) : a ∈ H := by_contra fun _ ↦
  (exists_finset_cover_mulSupport_ideleAt (isOpenMap_mul_left a⁻¹ _ h.1) (by simpa)).rec fun T ↦
  not_subset.2 ⟨a⁻¹ * ∏ v ∈ T ∪ (finite_idele_val_ne_one a).toFinset, locIdele v (ideleAt v a), by
  aesop (add simp [idelesUnitOff, prod_mem,
    (Finset.prod_eq_ite _ fun _ _ ↦ (ideleAt_locIdele_of_ne ·.symm _))])⟩

lemma locIdele_mem_idelesUnitOff {x} (h : Valued.v x.1 = 1) {S} :
  locIdele v x ∈ idelesUnitOff S := by simp_all [← and_forall_ne v]

/-- Property of an element x of a field K: φ(x) > 0 for every ring homomorphism φ: K → ℝ. -/
def IsTotallyPositive x := ∀ φ : K →+* ℝ, 0 < φ x

/-- A homomorphism ψ with open kernel from the finite ideles of K to a commutative group is
trivial on the local units at all but finitely many finite places. -/
lemma eventually_unramified {C} [CommGroup C] (ψ : (𝔸f K)ˣ →* C) (h : ψ.ker.IsOpen) :
    ∀ᶠ v in .cofinite, ∀ x, Valued.v x.1 = 1 → ψ (locIdele v x) = 1 :=
  (exists_finset_cover_mulSupport_ideleAt h ψ.map_one).rec (·.finite_toSet.subset ∘ by
  simp [subset_def, -mem_idelesUnitOff]; grind [locIdele_mem_idelesUnitOff, ideleAt_locIdele_of_ne])

open _root_.NumberField _root_.IsDedekindDomain.HeightOneSpectrum _root_.Filter _root_.Topology _root_.Complex _root_.GRHLean.Finset _root_.Finset _root_.Set.Finset _root_.Ideal _root_.NumberField.Ideal _root_.Module
  _root_.ContinuousAt
variable {K : _} [Field K] [NumberField K] (ψ : (𝔸f K)ˣ →* ℂˣ) (n : _ → ℤ) (a b :
  FinPlace K → ℂ) {s : ℝ}

/-- The function on finite places sending v outside S to the value of ψ at the local idele of
the chosen uniformiser at v, and v in S to 0. -/
def heckeCoeff S := indicator Sᶜ fun v ↦ (ψ (locIdele v (uniformizer v))).1

/-- The family a has density l over primes of degree one: ∑ a_v q_v^{−s}, over v of prime norm,
converges and equals −l log(s − 1) + O(1) as s ↓ 1. -/
def HasPrimeDensity l := ∃ x, x =O[𝓝[>] 1] (1 : ℝ → ℝ) ∧ ∀ᶠ s : ℝ in 𝓝[>] 1,
  HasSum (fun v ↦ ite v.q.Prime (a v) 0 * v.q ^ (-s : ℂ)) (x s - l * (s - 1).log)

attribute [local simp] Nat.minFac_pos slitPlane_ne_zero dedekindZeta_residue_ne_zero
  LSeries.term_of_ne_zero' ne_zero_of_one_lt_re Real.rpow_neg cpow_neg

/-- For any finite set u of primes of K, the sum over v ∈ u of p_v⁻², with p_v the least prime
factor of q_v, is at most [K : ℚ]. -/
lemma sum_inv_minFac_sq_le_finrank (u : Finset (FinPlace K)) : ∑ v ∈ u, (v.q.minFac ^ 2 : ℝ)⁻¹ ≤
  finrank ℚ K := by
  have c {p : Ideal ℤ} [p.IsMaximal] (h : p ≠ ⊥) :
      #(IsDedekindDomain.primesOverFinset p (𝓞 K)) ≤ finrank ℚ K := by
    rw [← RingOfIntegers.rank, ← sum_ramification_inertia_eq_finrank p, ← Set.ncard_coe_finset,
      IsDedekindDomain.coe_primesOverFinset h, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_eq_sum_ones]
    exact sum_le_sum fun q _ ↦ mul_pos (ramificationIdx_pos ..) (inertiaDeg_pos ..)
  grw [sum_comp fun n ↦ (_ ^ 2)⁻¹, sum_le_sum fun n h ↦ nsmul_le_nsmul_left _ ((mem_image.1 h).rec
    fun v e ↦ by grw [card_le_card_of_injOn _ (fun w _ ↦ (IsDedekindDomain.coe_primesOverFinset
    (v.under ℤ).3 _).ge ⟨w.2, ⟨Ideal.ext (by
    simp_all [Int.cast_mem_ideal_iff, ← fun v : FinPlace K ↦ (v.1.under
    ℤ).absNorm_pow_inertiaDeg v.1, (Nat.absNorm_under_prime _).pow_minFac (inertiaDeg_pos ..).ne'])
    ⟩⟩) asIdeal_injective.injOn, c (ne_bot _)]), ← smul_sum,
    image_subset_iff.2 fun v h ↦ mem_Ioo.2 ⟨(Nat.minFac_prime v.one_lt_q.ne').one_lt,
    le_sup (f := (·.q.minFac + 1)) h⟩, sum_Ioo_inv_sq_le] <;> bound

variable {a b} (ha : ∀ v, ‖a v‖ ≤ 1) {l l'}

include ha

attribute [local simp] _root_.GRHLean.eulerProd_eq_exp
/-- If |a_v| ≤ 1 for all primes v of K and s > 1 is real, the Euler product ∏_v (1 − a_v
q_v^{−s})^{−1} converges unconditionally to the value of `eulerProd` for a at s. -/
lemma hasProd_eulerProd (hs : 1 < s) : HasProd (fun v ↦ (1 - a v * v.q ^ (-s : ℂ))⁻¹)
  (eulerProd a s) := by simpa [exp_neg, *] using! (hasProd_of_hasSum_log
  (by simp [log_euler_factor_bounds ha hs.le, -cpow_neg]) (eulerProd_eq_exp ha hs).2.1.hasSum).inv₀

/-- For |a_v| ≤ 1, Q finite and P(s) = ∏_{w∈Q}(1 − a_w q_w^{−s}): P is analytic at the real
point 1, P(1) ≠ 0, and for real s > 1 putting the coefficients at Q to zero multiplies the
Euler product by P(s). -/
lemma eulerProd_erase Q : let P s := ∏ w ∈ Q, (1 - a w * w.q ^ (-s))
  AnalyticAt ℝ (P ∘ ofReal) 1 ∧ P 1 ≠ 0 ∧ ∀ s > 1, eulerProd (indicator Qᶜ a) s = eulerProd a s * P
    s := ⟨.comp (.restrictScalars (𝕜' := ℂ) (by fun_prop (disch := simp))) (ofRealCLM.analyticAt 1),
  prod_ne_zero_iff.2 fun w _ ↦ slitPlane_ne_zero (log_euler_factor_bounds ha le_rfl le_rfl w).2.1,
  fun s hs ↦ ((hasProd_eulerProd (by simp [indicator]; bound) hs).unique
  ((hasProd_eulerProd ha hs).congr_cofinite₀ (s := Q) (by simp [sub_eq_add_neg,
  log_euler_factor_bounds ha hs.le, -cpow_neg]) (by aesop))).trans (by aesop)⟩

/-- If |a_v| ≤ 1 and (s − 1)^l times the Euler product of a tends to some c ≠ 0 as real s ↓ 1, then
a has density l over the primes of degree one. -/
lemma hasPrimeDensity_of_tendsto {c} (hc : c ≠ 0) (h : Tendsto (fun s ↦ (s - 1) ^ l * eulerProd a s)
  (𝓝[>] 1) (𝓝 c)) : HasPrimeDensity a l := let Q s := (s - 1).log * l + -∑' v, _
  have h := (tendsto_nhdsWithin_congr (g := exp ∘ Q) (by simp_all
    [Q, exp_add, cpow_def, ne_of_gt, ofReal_log, le_of_lt]) h).div_const c
  have ⟨b, r, H⟩ := ((nhdsGT_basis_Ioc 1).1 _).1 (h (isOpen_slitPlane.mem_nhds (by aesop)))
  have C : ContinuousOn Q (.Ioc 1 b) := .add (by fun_prop (disch := grind)) fun _ h ↦
    tendsto_inf_left (eulerProd_eq_exp ha h.1).2.2
  have S := (summable_of_sum_le (by aesop_cat) sum_inv_minFac_sq_le_finrank).mul_left _
  ⟨_, (IsBoundedUnder.isBigO_one ℝ ⟨_, eventually_nhdsWithin_of_forall fun s h ↦
  tsum_of_norm_bounded S.hasSum (log_euler_factor_bounds ha le_rfl h.le · |>.1)⟩).add (((h.clog
    (by aesop)).const_add (Q b - ((Q b).exp / c).log)).isBigO_one ℝ), .mono (Ioc_mem_nhdsGT r) fun s
    h ↦ by grind [(S.of_norm_bounded (log_euler_factor_bounds ha le_rfl h.1.le · |>.1)).hasSum.sub
    (eulerProd_eq_exp ha _).2.1.hasSum, isCoveringMap_exp.constOn_of_comp isPreconnected_Ioc
    (C.fun_sub (.clog (by fun_prop) H)) (by simp [*, exp_sub, exp_log])]⟩

open _root_.Real

omit ha

/-- Euler product: for χ multiplicative on the ideals of 𝓞_K with |χ| ≤ 1 and real s > 1, the
series ∑ χ(I) N(I)^{−s} converges to the Euler product with coefficients χ(v). -/
lemma hasSum_eulerProd (χ : Ideal (𝓞 K) →* ℂ) (hχ : ∀ I, ‖χ I‖ ≤ 1) (hs : 1 < s) :
    HasSum (fun I ↦ χ I * I.absNorm ^ (-s : ℂ)) (eulerProd (χ ·.1) s) := by
  use (Summable.hasSum_iff ?S).2 (eq_of_mul_inv_eq_one ((tendsto_nhds_unique (((hasProd_eulerProd
    (hχ ·.1) hs).inv₀ (by simp [*])).const_mul _) (.congr (HasSum.tsum_eq <| ·.cons_induction
    (by simpa using (?S).hasSum) fun v T n H ↦ ?_) (tendsto_tsum_of_dominated_convergence (f := fun
    T I ↦ ite (∀ v ∈ T, ¬v.1 ∣ I) (χ I * I.absNorm ^ (-s : ℂ)) 0) (?S).norm (fun I ↦ ?_) (.of_forall
    (by grind [norm_zero]))))).trans (tsum_ite_eq ⊤ 1)))
  exact (summable_absNorm_rpow hs).of_norm_bounded (by grw [norm_mul_le, hχ]; simp)
  rw [prod_cons, inv_inv, mul_left_comm, one_sub_mul]
  use (H.sub (((mul_right_injective₀ v.3).hasSum_iff (by grind [dvd_def])).1 ((H.mul_left
    _).congr_fun (by simp [Prime.dvd_mul, prime, natCast_mul_natCast_cpow,
    prime_dvd_prime_iff_eq]; grind [asIdeal_inj])))).congr_fun fun _ ↦ (sub_sub_self ..).symm
  split; simp_all [← one_eq_top, (prime _).not_dvd_one]
  cases (ideal_ne_top_iff_exists (RingOfIntegers.not_isField K) I).1 ‹_›
  use tendsto_atTop_of_eventually_const (i₀ := {‹_›}) (by grind [dvd_iff_le])

lemma HasPrimeDensity.sum {ι} [Fintype ι] {a : ι → FinPlace K → ℂ} (w : ι → ℂ) {l : ι → ℂ} (h : ∀ i,
  HasPrimeDensity (a i) (l i)) : HasPrimeDensity (∑ i, w i * a i ·) (∑ i, w i * l i) := ⟨_,
  .sum fun i _ ↦ (h i).choose_spec.1.const_mul_left _, .mono (.all (h · |>.choose_spec.2)) fun _ h ↦
  by simpa [sum_mul, mul_sub, mul_assoc] using hasSum_sum fun _ _ ↦ (h _).mul_left _⟩

lemma HasPrimeDensity.re_le_re : HasPrimeDensity a l → HasPrimeDensity b l' → (∀ᶠ v in cofinite,
  v.q.Prime → (a v).re ≤ (b v).re) → l.re ≤ l'.re | ⟨_, X, h⟩, ⟨_, Y, k⟩, e => not_lt.1 (fun H ↦
  not_isBoundedUnder_of_tendsto_atTop (.add_atTop (continuousWithinAt (by fun_prop (disch := simp)))
  ((tendsto_log_nhdsGT_zero.comp (sub_self (1 : ℝ) ▸ map_subRight_nhdsGT.le)).const_mul_atBot_of_neg
  (sub_neg.2 H))) ((Y.sub X).isBoundedUnder_le.mono_le (h.mp (k.mono fun _ k h ↦ (add_left_mono
  (sum_le_hasSum e.toFinset (by simp [cpow_ofReal, e.mem_toFinset, -ite_mul]; bound)
  (hasSum_re (k.sub h)))).trans (.trans (by simp; bound) (re_le_norm _))))))

lemma hasPrimeDensity_const c : HasPrimeDensity (fun _ : FinPlace K ↦ c) c := by simpa using
  (HasPrimeDensity.sum ![c] fun _ ↦
  hasPrimeDensity_of_tendsto (by simp) (by simp) (tendsto_sub_one_mul_dedekindZeta_nhdsGT K |>
  tendsto_nhdsWithin_congr fun s h ↦ congrArg₂ _ (cpow_one _).symm (((hasSum_eulerProd 1 (by simp)
  h).tsum_fiberwise absNorm).congr_fun fun _ ↦ by rw [tsum_congr (by rw [·.2])]; aesop).tsum_eq))

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.Places.LocalDefs
attribute [-instance] _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.finiteDimensional_fixedFieldOf _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgClosureΩOfCharZero _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsCyclotomicExtensionSingletonNatSetRatSubtypeΩMemIntermediateFieldCycloField _root_.GRHLean.instIsGaloisGroupRingOfIntegers_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProGaloisAlgEquivOfIsGalois _root_.GRHLean.instIsProGaloisSubtypeMemSubgroupIntermediateFieldFixedFieldOf _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isGalois_fixedFieldOf _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

Part of: Local class field theory: invariant of the Brauer group, Artin map, norms, tame symbol
(known result; see Lib.ClassField.Local.ArtinMapAtPlace).

Part of: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols, Herbrand quotient
(known result; see Lib.ClassField.GaloisCohomology.CyclicNorm).

This file: Definitions: uniformiser, order, cyclotomic character, local invariant, local Artin map,
chosen place. -/

noncomputable section

open _root_.NumberField _root_.Units _root_.NumberField.Units _root_.Classical


variable {Γ K Ω} [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] (A :
  ValuationSubring Ω) [TopologicalSpace Γ]

/-- The element π of K is a uniformiser for A: an x in K has A-valuation below 1 exactly when
its valuation is at most that of π. -/
def IsUniformiser π := ∀ x, valuationVia K A x < 1 ↔ valuationVia K A x ≤ valuationVia K A π

section

variable (Ω) [IsTopologicalGroup Γ] (χ : QZChar Γ)

/-- A continuous character χ : Γ → ℚ/ℤ as a group homomorphism to ℚ/ℤ written multiplicatively. -/
def QZChar.toHom := MonoidHom.mk' (Multiplicative.ofAdd <| χ.1 ·) χ.2.2

/-- The kernel of a continuous character χ : Γ → ℚ/ℤ, as a subgroup of Γ. -/
abbrev QZChar.ker := (toHom χ).ker

/-- The homomorphism induced by the continuous character χ on the topological abelianisation of
Γ, with values in ℚ/ℤ written multiplicatively. -/
def QZChar.abelianLift : TopologicalAbelianization Γ →* Multiplicative QZ := QuotientGroup.lift _
  (toHom χ) (closure_minimal (Abelianization.commutator_subset_ker _) ⟨χ.2.1.1 {0}ᶜ ⟨⟩⟩)

variable (Γ)

/-- The homomorphism from K^× to the Γ-invariants of Ω^× (both written additively) induced by
the map K → Ω. -/
def DiscreteUnits.ofBase [SMulCommClass Γ K Ω] : Additive Kˣ →+ (@unitsRep Γ Ω _ _ _).invariants :=
  .codRestrict (map (algebraMap K Ω)).toAdditive _ fun _ _ ↦ ext (smul_algebraMap ..)

variable (K) {Ω}

/-- The number of elements of the residue field of the valuation ring of K induced by A (zero if
infinite). -/
abbrev residueCard := Nat.card (IsLocalRing.ResidueField (valRingBelow K A))

/-- The order normalised on K: a chosen additive f : Ω^× → ℚ with n f(x) = a exactly when x^n
and π^a have equal valuation, for uniformisers π of K. -/
def ordRat := epsilon fun f : DiscreteUnits Ω →+ ℚ ↦ ∀ π : Kˣ, IsUniformiser A π.1 →
  ∀ x (n : ℕ) (a : ℤ), A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * f x = a

/-- Property of an additive b: ℚ/ℤ → H²(Γ, Ω^×): it is injective, and (χ, w) = n·b(χ(φ)) for
unramified χ, Frobenius φ and invariant w of integer order n. -/
def IsClassOfInv (b : QZ →+ H2 (@unitsRep Γ Ω _ _ _)) := (⇑b).Injective ∧ ∀ χ,
  (∀ g ∈ inertiaGroup Γ A, χ.1 g = 0) → ∀ φ, IsFrob A (residueCard K A) φ → ∀ w (n : ℤ),
  ordRat K A w.1 = n → cyclicClass _ χ w = n • b (χ.1 φ)

/-- A chosen additive map ℚ/ℤ → H²(Γ, Ω^×) with the property `IsClassOfInv`; for a local field it
sends r to the class of invariant r. -/
def classOfInv := epsilon (IsClassOfInv Γ K A)

/-- The homomorphism f : L^× → Γ^ab satisfies χ(f x) = −inv(δχ ∪ x) for all characters χ and all
x, inv the local invariant; for L = K, the local Artin map. -/
def IsLocalArtin {L} [Field L] [Algebra L Ω] [SMulCommClass Γ L Ω] (f :
  Lˣ →* TopologicalAbelianization Γ) := ∀ χ x, classOfInv Γ K A
  (QZChar.abelianLift χ (f x)).toAdd = -cyclicClass _ χ (DiscreteUnits.ofBase _ Ω (.ofMul x))

end

variable (Γ) [IsProGalois Γ K Ω] [NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

/-- The local Artin map at v: a chosen homomorphism from K_v^× to the abelianised decomposition
group of A with χ(Art x) = −inv(χ, x) for all χ and x ∈ K^×. -/
def localArtin := epsilon fun f : (v.adicCompletion K)ˣ →* _ ↦ IsLocalArtin (decompGroup Γ A)
  (fixedFieldOf (decompGroup Γ A)) A (f.comp (map (algebraMap K _).1))

/-- For a finite prime v of the number field K, a chosen valuation subring of Ω lying over v. -/
def placeOver [Algebra K _root_.GRHLean.Ω] : ClosurePlace := epsilon (IsPlaceOver · v)
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.Places.ProfiniteGalois
attribute [-instance] _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsGaloisGroupRingOfIntegers_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isGalois_fixedFieldOf _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Infinite Galois theory for an abstract profinite group: fixed fields, restriction,
continuity. -/

open _root_.Function _root_.MulSemiringAction _root_.InfiniteGalois _root_.GRHLean.Subgroup _root_.Subgroup _root_.Units _root_.IntermediateField _root_.IsScalarTower _root_.Module
  _root_.Fact _root_.Subtype _root_.DFunLike _root_.MulAction _root_.Topology _root_.algebraMap


variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]

variable [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω] (H U : Subgroup Γ) [h : @IsClosed Γ _ H]
  [Fact (@IsOpen Γ _ U)]

include G

/-- For x in Ω and any property P, the set of g in Γ such that gx has P is closed. -/
lemma isClosed_setOf_smul x (P : Ω → _) : IsClosed {g : Γ | P (g • x)} :=
  ⟨isLocallyConstant_smul x Pᶜ⟩

variable {Γ' L Ω'} [Group Γ'] [TopologicalSpace Γ'] [Field L] [Field Ω'] [Algebra L Ω']
  [MulSemiringAction Γ' Ω'] (j : Ω →+* Ω')

variable (Γ Γ')

lemma DiscreteUnits.ofBase_bijective : Bijective (ofBase Γ Ω (K := K)) :=
  ⟨coind_injective _ (map_injective (by aesop_cat)), fun x ↦ (G.1.3.1 _ (congr($(x.2 ·).1))).rec
  (⟨mk0 · (by grind [ne_zero]), val_injective <| ext ·⟩)⟩

/-- Let Γ = Gal(Ω/K), Γ' = Gal(Ω'/L), and j : Ω → Ω' a ring homomorphism such that Γ' fixes j(K)
pointwise. Then there is a continuous homomorphism φ : Γ' → Γ with j(φ(g)x) = g·j(x) for all g,
x. -/
lemma exists_galois_restrict [IsProGalois Γ' L Ω'] (h : ∀ (g : Γ') (x : K), g • j x =
  j x := by aesop) : ∃ φ : Γ' →ₜ* Γ, ∀ g x, j (φ g • x) = g • j x := by
  choose f h using fun g ↦ exists_smul_emb_eq Γ j (.comp (toRingHom ..) j) (RingHom.ext (h g)).symm
  use ⟨.mk' f fun _ _ ↦ G.faithful.1 (by simp [← j.injective.eq_iff, h, mul_smul]),
    continuous_of_equivariant_emb j h⟩, h

variable {Γ Γ'} [Algebra K L] [Algebra L Ω] [MulSemiringAction Γ' Ω] [IsScalarTower K L Ω]
  [J : IsProGalois Γ' L Ω] (φ : Γ' →* Γ)

/-- For K ⊂ L ⊂ Ω with L/K finite and Galois groups Γ and Γ', a homomorphism Γ' → Γ compatible
with the actions on Ω is an open embedding. -/
lemma isOpenEmbedding_galois_restrict (e : ∀ g (x : Ω), φ g • x = g • x) [Module.Finite K L] :
    IsOpenEmbedding φ := (isClosedEmbedding_galois_restrict φ e).rec fun ⟨a, b⟩ c ↦
  ⟨a, @isOpen_of_isClosed_of_finiteIndex _ _ _ _ _ ⟨c.2 ▸ finrank_pos.ne'⟩ b⟩

/-- Galois correspondence: a closed subgroup H of the Galois group Γ of Ω/K is the subgroup
fixing the fixed field of H. -/
lemma fixingSubgroup_fixedFieldOf : fixingSubgroup Γ (SetLike.coe (fixedFieldOf H)) = H :=
  (fixedFieldOf H).fieldRange_val ▸ eq_fixingSubgroup_of_isProGalois.1.symm

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.Places.CyclotomicCharacter
attribute [-instance] _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.compactSpace_LocInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHLean.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsGaloisGroupRingOfIntegers_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isGalois_fixedFieldOf _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.mulActionSubgroupSelf _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj _root_.GRHLean.unitary_smul_eq_mulVec
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Basic properties of decomposition groups, inertia groups and Frobenius elements.
Cyclotomic characters: values on Frobenius and inertia; continuity, surjectivity. -/

open _root_.Function _root_.HasEnoughRootsOfUnity _root_.IntermediateField _root_.IsCyclotomicExtension _root_.MonoidHom _root_.NeZero
  _root_.PadicInt _root_.GRHLean.Subgroup _root_.Subgroup _root_.Units _root_.ZMod _root_.rootsOfUnity

attribute [local simp↓] mul_smul mem_decompGroup_iff

variable {Γ Ω} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} {σ : Γ} {K}
  [Field K] [Algebra K Ω] [TopologicalSpace Γ] [IsProGalois Γ K Ω] (x : Ω) {N : ℕ} {x y : Ω}

instance isClosed_decompGroup : IsClosed (decompGroup Γ A : Set Γ) := Eq.subst (by aesop)
    (isClosed_iInter (isClosed_setOf_smul · (· ∈ A ↔ _)))

include K in
/-- For Γ the Galois group of Ω/K, an element σ of the decomposition group of A preserves the
valuation of A: σx and x have the same valuation for every x in Ω. -/
lemma decompGroup.val_smul (h : σ ∈ decompGroup Γ A) x : A (σ • x) = A x :=
  have (s : decompGroup Γ A) x := (Set.exists_min_image _ A (isLocallyConstant_smul x).range_finite
    ⟨_, s, rfl⟩).elim fun _ ⟨⟨t, e⟩, H⟩ ↦ ((A.valuation.comap (MulSemiringAction.toRingHom
    ..)).isEquiv_of_val_le_one (by simpa using t.2) ..).1 (e ▸ H _ ⟨t * s, mul_smul ..⟩)
  ((this ⟨_, inv_mem h⟩ _).trans (by simp)).antisymm (this ⟨_, h⟩ x)

instance isClosed_inertiaGroup : IsClosed (inertiaGroup Γ A : Set Γ) := isClosed_decompGroup.and
    (Set.ofPred_forall _ ▸ isClosed_iInter (isClosed_setOf_smul · (_ → · - _ ∈ A.nonunits)))

/-- Let A be a valuation subring of a field Ω and x, y in Ω with x^N = y^N = 1. If the
multiplicative A-valuation of x − y is strictly smaller than that of N, then x = y. -/
lemma eq_of_pow_eq_one_of_val_sub_lt (hx : x ^ N = 1) (hy : y ^ N = 1) (h :
  A.valuation (x - y) < A.valuation N) : x = y := by
  lift y to A using by simpa [pow_le_one_iff (by aesop : N ≠ 0)] using congr(A $hy).le
  cases h.le; cases sq_dvd_add_pow_sub_sub (‹A› * N) y N.succ; contrapose! h
  use -‹A›; simp_all [Subtype.ext_iff, A.smul_def]; grind

lemma eq_of_val_sub_lt_one (hN : A N = 1) (hx : x ^ N = 1) (hy : y ^ N = 1) :
    A (x - y) < 1 → x = y := hN ▸ eq_of_pow_eq_one_of_val_sub_lt hx hy

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω] {N q : ℕ} {σ g : Γ}
  {A : ValuationSubring Ω} (h : IsFrob A q σ) (hN : A N = 1) {ζ : Ω} [IsAlgClosed Ω] [CharZero Ω]
  [NeZero N] {a M : ℕ} [NeZero M] {l : ℕ} [Fact (Nat.Prime l)] {Γ' Ω'} [Group Γ'] [Field Ω']
  [MulSemiringAction Γ' Ω'] [IsAlgClosed Ω'] [CharZero Ω'] {j : Ω →+* Ω'} {g' : Γ'} {K : Type*}
  [Field K]

lemma cycCharMod_eq_iff_unitsRep : (cycCharMod Ω N g).1 = a ↔ ∀ ⦃u : DiscreteUnits Ω⦄, N • u = 0 →
  unitsRep g u = a • u :=
  cycCharMod_eq_iff.trans ⟨(Units.ext ∘ · ·.1 ∘ val_inj.2), (val_inj.2 <| · <| mkOfPowEq · · |>.2)⟩

lemma cycCharMod_eq_one_iff : cycCharMod Ω N g = 1 ↔ ∀ y : DiscreteUnits Ω, N • y = 0 →
  unitsRep g y = y := by simpa using cycCharMod_eq_iff_unitsRep (a := 1)

include h hN in
lemma IsFrob.cycCharMod_eq :
  (_root_.GRHLean.cycCharMod Ω N σ).1 = q := cycCharMod_eq_iff.2 fun _ _ ↦ by apply eq_of_val_sub_lt_one hN
  <;> simp_all [h.2, ← smul_pow', pow_right_comm, ← map_pow, ← pow_le_one_iff (ne N)]

include h hN in
/-- Let Ω be algebraically closed of characteristic 0, N ≥ 1 a unit of A, and σ stabilise A with
σx ≡ x^q on A. Then σ fixes the N-th roots of unity if and only if q ≡ 1 mod N. -/
lemma IsFrob.mem_ker_cycCharMod_iff : σ ∈ (_root_.GRHLean.cycCharMod Ω N).ker ↔ q ≡ 1 [MOD N] := by
    simp_all [← h.cycCharMod_eq, ← natCast_eq_natCast_iff]

lemma cycCharMod_of_mem_inertiaGroup : σ ∈ inertiaGroup Γ A → A N = 1 → cycCharMod Ω N σ = 1 :=
  (·.mem_ker_cycCharMod_iff · |>.2 rfl)

lemma zmod_eq_natCast_val {g : ZMod N} : g = g.val := by simp

lemma map_cycCharMod_mul (μ : _ →+ DiscreteUnits Ω) (g : Γ) a :
    μ ((cycCharMod Ω N g).1 * a) = unitsRep g
  (μ a) := by simp [cycCharMod_eq_iff_unitsRep.1 (@zmod_eq_natCast_val N ..), ← map_nsmul]

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.ClassField.Places.Places
attribute [-instance] _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.compactSpace_LocInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraRingOfIntegersSubtype𝔸fMemSubringÔ _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCharZeroLocField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableFinPlace _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResField _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeSubmoduleResFieldForall _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceLocField _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceLocField _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instProperSpaceLocField _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isGalois_fixedFieldOf _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.FinPlace.mem_comap _root_.GRHLean.Gf.mem_supportedOn _root_.GRHLean.Gf.mem_trivialOn _root_.GRHLean.IsClassFunction _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_ResField_eq_zero _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.atPlace_atSplit _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.evalAt_locGL _root_.GRHLean.evalAt_locGL_of_ne _root_.GRHLean.finAdele_add_apply _root_.GRHLean.finAdele_natCast_apply _root_.GRHLean.finAdele_neg_apply _root_.GRHLean.finAdele_one_apply _root_.GRHLean.finAdele_pow_apply _root_.GRHLean.finAdele_star_apply _root_.GRHLean.finAdele_sub_apply _root_.GRHLean.finAdele_zero_apply _root_.GRHLean.ideleAt_locIdele _root_.GRHLean.ideleAt_locIdele_of_ne _root_.GRHLean.idem_mem_Ô _root_.GRHLean.idem_of_mem _root_.GRHLean.idem_of_notMem _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.iwahoriDegree _root_.GRHLean.locIdele_of_ne _root_.GRHLean.locIdele_same _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mem_idelesUnitOff _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.q_star _root_.GRHLean.reduceAt_algebraMap _root_.GRHLean.reduceAt_eq_zero _root_.GRHLean.reduceAt_idem _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj _root_.GRHLean.v_star_apply _root_.GRHLean.volume_LocInt
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Places as valuation rings over primes: existence, conjugacy, finitely many ramified. -/

open _root_.NumberField _root_.IsDedekindDomain.HeightOneSpectrum _root_.Pointwise _root_.Ideal _root_.NumberField.Ideal _root_.GRHLean.WithZero _root_.WithZero _root_.Valuation _root_.GRHLean.Nat _root_.Nat
  _root_.IsScalarTower _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.IsLocalRing _root_.Classical _root_.Algebra _root_.Ideal.Algebra _root_.IsScalarTower.Algebra _root_.IsGaloisGroup
variable {K Ω Γ} [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [MulSemiringAction Γ Ω]
  {A A' : ValuationSubring Ω} {w : Valuation K ℤᵐ⁰}


variable (A) in
lemma algebraMap_ringOfIntegers_mem (x : 𝓞 K) : algebraMap K Ω x ∈ A :=
  Subring.isIntegrallyClosedIn_iff.1 inferInstance x.2.algebraMap.tower_top

/-- The centre of the valuation subring A on K: the ideal of the elements of 𝓞_K whose image in
Ω lies in the maximal ideal of A. -/
def centrePrime K [Field K] [Algebra K Ω] A := (maximalIdeal _).comap
  (((algebraMap K Ω).comp _).codRestrict A (algebraMap_ringOfIntegers_mem A))

lemma mem_centrePrime {x} : x ∈ centrePrime K A ↔ valuationVia K A x < 1 := A.valuation_lt_one_iff _

lemma isUniformiser_iff_of_isEquiv (h : (A.valuation.comap (algebraMap K Ω)).IsEquiv w) (hp : ∃ p,
  w p =
  exp (-1)) {π} : IsUniformiser A π ↔ w π = exp (-1) := (forall_congr' ((h.lt_one_iff_lt_one.trans
  (lt_mul_exp_iff_le (@exp_ne_zero _ (-1)))).iff <| h · π)).trans (by grind)


instance instIsPrimeRingOfIntegersCentrePrime : (centrePrime K A).IsPrime := .comap _

variable [NumberField K] {v v' : FinPlace K} (h : IsPlaceOver A v) {L} [Field L]
  [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]

namespace IsPlaceOver

lemma of_le_centrePrime (h : v.1 ≤ centrePrime K A) : IsPlaceOver A v :=
  fun _ ↦ v.isMaximal.eq_of_le IsPrime.ne_top' h ▸ mem_centrePrime.symm

include h

omit [NumberField K] in
lemma centrePrime_liesOver : (centrePrime Ω A).LiesOver v.1 :=
  ⟨(ext (mem_centrePrime.trans <| h ·)).symm⟩

/-- If the valuation subring A of Ω lies over the prime v of the number field K, then the
valuation of A restricted to K is equivalent to the v-adic valuation. -/
lemma isEquiv : (A.valuation.comap (algebraMap K Ω)).IsEquiv (v.valuation K) := by
  rw [isEquiv_iff_valuationSubring, ← valuationSubringAtPrime_eq_valuationSubring,
    (v.valuationSubringAtPrime K).eq_of_le_of_ne_top (fun _ ⟨_, _⟩ ↦ _) (v.3 ∘ _)] <;>
  simp_all [mul_mem, algebraMap_ringOfIntegers_mem, SetLike.ext_iff, ← map_inv₀,
    (h _).symm.trans A.mem_nonunits_iff_or]

lemma valuationVia_eq_one_iff {x} : valuationVia K A x = 1 ↔ v.valuation K x = 1 :=
  h.isEquiv.eq_one_iff_eq_one

section

omit [NumberField K]

lemma unique : IsPlaceOver A v' → v = v' :=
  (v.ext <| ·.centrePrime_liesOver.1 ▸ h.centrePrime_liesOver.1)

lemma valuation_natCast_lt_one_iff {n : ℕ} : A n < 1 ↔ ↑n ∈ v.1 := mod_cast h n

end

lemma valuation_q_lt_one : A v.q < 1 := h.valuation_natCast_lt_one_iff.2 (absNorm_mem _)

lemma isUniformiser_iff {π} : IsUniformiser A π ↔ v.valuation K π = exp (-1) :=
  isUniformiser_iff_of_isEquiv h.isEquiv (valuation_exists_uniformizer ..)

end IsPlaceOver

lemma FinPlace.isPlaceOver_placeOver [Algebra K _root_.GRHLean.Ω] (v : FinPlace K) :
  IsPlaceOver (placeOver v) v := @epsilon_spec _
  (IsPlaceOver · _) ((exists_factor_valuationRing (algebraMap (v.valuationSubringAtPrime K) _)).imp
  fun _ ⟨_, ⟨h⟩⟩ ↦ .of_le_centrePrime fun _ ↦ (((maximalIdeal _).over_def _).le · <| h _ ·))

/-- For a prime p there is a place v of ℚ of norm p, with p a uniformiser at v and a unit
elsewhere, such that every valuation subring of Ω in whose maximal ideal p lies is over v. -/
lemma exists_rat_place_of_prime {p} (hp : Prime p) : ∃ v : FinPlace ℚ,
  (v.q = p ∧ ∀ w ≠ v, w.valuation ℚ p =
  1) ∧ v.valuation ℚ p = exp (-1) ∧ ∀ A : ClosurePlace, A.valuation p < 1 → IsPlaceOver A v :=
  have e : absNorm (span {(p : 𝓞 ℚ)}) = p := by simp [↓absNorm_span_natCast, rank]
  let v := ofPrime (irreducible_of_irreducible_absNorm (e ▸ hp :)).prime
  ⟨v, ⟨e, fun w n ↦ w.valuation_eq_one_iff_notMem.2 (w.prime.irreducible.1 ∘ (w.isCoprime_of_ne _
    n).isUnit_of_dvd ∘ dvd_span_singleton.2)⟩, (valuation_of_algebraMap ..).trans
    (v.intValuation_singleton (by aesop) rfl), fun _ ↦
    .of_le_centrePrime ∘ by simp [v, mem_centrePrime, valuationVia]⟩

variable [NumberField L] (K) [TopologicalSpace Γ] [G : IsProGalois Γ K Ω] [Algebra.IsAlgebraic K Ω]

lemma exists_isPlaceOver_of_val_ne_one {x} (a : x ≠ 0) (h : A x ≠ 1) : ∃ v : FinPlace K,
  IsPlaceOver A v := ⟨⟨centrePrime ..,
  .comap _, fun e ↦ transcendental_of_ne_one _ (hv := ⟨fun _ n ↦ (A.valuation_eq_one_iff _).1
  (by_contra (n <| e.le ·))⟩) x a h (IsAlgebraic.isAlgebraic x)⟩, .of_le_centrePrime le_rfl⟩

variable {K}

/-- For an open subgroup U of the Galois group Γ of Ω/K, only finitely many primes v of K have a
place above them whose inertia group is not contained in U. -/
lemma finite_ramified {U} (h : U.IsOpen) : ∀ᶠ v in .cofinite, ∀ A, @IsPlaceOver K Ω _ _ _ A v →
  inertiaGroup Γ A ≤ U := le_nhds_of_unique_clusterPt (l := .bind (.bind .cofinite (.principal ∘ _))
  (.principal ∘ _)) (fun g ↦ ((faithful (𝓞 K)).1 fun x : 𝓞 Ω ↦ by_contra fun n ↦ ·.frequently
  ((isLocallyConstant_smul ↑x).eventually_eq g) ((finite_factors ((span {g • x - x}).under_ne_bot _
  (by aesop))).eventually_cofinite_notMem.mono fun v k A a _ I e ↦ k (dvd_iff_le.2
  ((IsPlaceOver.centrePrime_liesOver a).1 ▸ comap_mono
  (by simpa [e, mem_centrePrime] using! I.2 x (by
                  simpa using algebraMap_ringOfIntegers_mem A x))))))) (h.mem_nhds U.one_mem)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Cohomology.Etale.Defs
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Descent of torsion étale cohomology along v-covers; excision, transfer, limits (known
result; see Lib.Cohomology.Etale.ContinuityAtlas).

This file: Cohomology as Ext of presheaves: equivalences, dense subfunctors, comparisons, fibre
powers, additivity. -/

noncomputable section

open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHLean.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.AddCommGrpCat _root_.AddMonoidHom _root_.Function _root_.CategoryTheory.Abelian _root_.CategoryTheory.Abelian.Ext _root_.FreeAbelianGroup



variable (C) {C'} [Category.{0,1} C] [Category.{0,1} C'] {D T : Type*} [Category* D] [Category* T]

variable {C} {Y E : D ⥤ Type 1} (p : E ⟶ Y) {J : Type 1} (X : J → C ⥤ Type 1)

variable {Y E W : C ⥤ Type 1} (ι : C ⥤ CommRingCat.{0}) (R) [Ring R] (N F G : AbFunctor C) (n : ℕ)
  (U : Subfunctor Y) (φ : C' ⥤ C) (u : W ⟶ Y) (p : E ⟶ Y)

/-- The comparison from F to itself given by the identity functor of C and the identity of F. -/
abbrev Comparison.id := of (𝟭 C) (𝟙 F)

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Analysis.HolomorphicIntegral
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceLocField _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instBorelSpace𝔸f _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceLocField _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasurableSpace𝔸f _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of real and complex analysis (textbook or folklore).

This file: Holomorphic implies analytic in several variables; analyticity of parameter integrals.
Cauchy estimate, holomorphy of parametric integrals, Mellin integrals on a strip. -/

open _root_.MeasureTheory _root_.Metric _root_.ContinuousMap _root_.MeasureTheory.ContinuousMap _root_.Module _root_.Real _root_.GRHLean.Finset _root_.Finset _root_.AbstractMeasure _root_.Complex _root_.Set
variable {E F K} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {p : E}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K] {f : E → K → ℂ}
  {_ : MeasurableSpace K} [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]

variable [R1Space K]

variable {E F : _} {X} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace
  ℂ F] [MeasurableSpace X] {μ : Measure X}

/-- Let N > 0 be measurable, T·N^t integrable and the integral of |T|·N^s finite. Then ∫ T·N^z dμ
converges absolutely and is continuous for real z in [s, t], and is real-analytic on (s, t). -/
lemma mellin_analytic_on_strip {T : X → ℂ} {N} {s t : ℝ} (p : ∀ a, 0 < N a) (n : Measurable N) :
    let F z a := T a * (N a ^ z : ℝ); HasFiniteIntegral (F s) μ → Integrable (F t) μ →
    (∀ z ∈ Set.Icc s t, Integrable (F z) μ) ∧ ContinuousOn (∫ a, F · a ∂μ) (Set.Icc s t) ∧
    AnalyticOnNhd ℝ (∫ a, F · a ∂μ) (Set.Ioo s t) := by
  push_cast [Real.rpow_def_of_pos, p]; intro h k
  have m := by simpa [← Complex.exp_add, mul_assoc, mul_sub] using fun z ↦
    k.1.fun_mul (n.log.complex_ofReal.mul_const (z - t)).cexp.aestronglyMeasurable
  have I := (k.prodMk ⟨m s, h⟩).norm
  exact (fun b ↦ have J z h := .of_forall (b z h · |>.2)
    ⟨(I.mono' (m _) <| J · ·), continuousOn_of_dominated (by tauto) J I (.of_forall (by fun_prop)),
    fun z h ↦ (analyticAt_of_eventually_differentiable (eventually_differentiableAt_integral I m
      (.mono (continuous_re.tendsto _ (by simpa)) b))).restrictScalars.comp (ofRealCLM.analyticAt
      z)⟩) fun _ _ a ↦ ⟨by fun_prop, by simp_all [← Real.rpow_def_of_pos]; bound [le_total 1 (N a)]⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Groups.RatModInt
attribute [-instance] _root_.GRHLean.Parameters.instCommGroupΦ _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCharZeroLocField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of group theory (textbook or folklore).

This file: Basic facts on Q/Z; character group of a finite abelian group. -/

open _root_.Nat _root_.AddCircle _root_.AddMonoidHom _root_.Function _root_.NeZero _root_.QuotientAddGroup _root_.ZMod

variable {n : ℕ} {G H A B W} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Monoid H]
  [TopologicalSpace H] [ContinuousMul H] [AddCommGroup A] [AddCommGroup B] [AddCommGroup W]

open _root_.Continuous in
lemma Continuous.of_isOpen_ker (f : G →* H) (h : f.ker.IsOpen) : Continuous f :=
    continuous_of_tendsto_nhds_one f (tendsto_nhds_of_eventually_eq (h.mem_nhds f.map_one))

lemma QZ.isAddTorsion : IsAddTorsion QZ :=
  Quot.ind (isOfFinAddOrder_iff_exists_rat_eq_div.2 ⟨·, by simp⟩)

/-- The group homomorphism from Q/Z, written multiplicatively, to C^× sending the class of x to
e^{2πix}. -/
noncomputable def QZ.expUnit : Multiplicative QZ →* ℂˣ := Circle.toUnits.comp
  (toCircle_addChar.compAddMonoidHom (map _ (.zmultiples 1) (Rat.castHom ℝ) (by simp))).toMonoidHom

lemma QZ.expUnit_eq_one_iff {a} : expUnit a = 1 ↔ a = 1 := a.ind' fun _ ↦ by
  erw [Units.ext_iff, Complex.exp_eq_one_iff, coe_eq_zero_iff]; simp [field, @eq_comm ℂ]; norm_cast

variable [DivisibleBy W ℤ] {a : A} [NeZero n]

lemma QZ.exists_extend f (u : A →+ W) (h : ker f ≤ u.ker) : ∃ v :
    B →+ W, ∀ a, v (f a) = u a := ((Module.Baer.of_divisible W).extension_property_addMonoidHom _
    (kerLift_injective f) (QuotientAddGroup.lift _ u h)).imp fun _ e _ ↦ DFunLike.congr_fun e ⟦_⟧

lemma QZ.eq_zero_of_forall_hom_eq_zero : (∀ u : A →+ QZ, u a = 0) → a = 0 :=
  CharacterModule.eq_zero_of_character_apply

/-- For n nonzero, the additive homomorphism Z/n → Q/Z sending the class of k to the class of
k/n. -/
noncomputable def QZ.ofZMod (n : ℕ) [NeZero n] := ZMod.lift n
    ⟨zmultiplesHom _ (mk _), CharacterModule.int.divByNat_self n⟩

lemma QZ.ofZMod_apply b : ofZMod n b = mk (b.val / n) := congr(mk $(by aesop))

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Measure.HaarModulus
attribute [-instance] _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.genIndex_star _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of measure and integration (textbook or folklore).

General lemmas of commutative and general algebra (textbook or folklore).

This file: Haar measure push-forwards, modulus versus index, modulus of GL_n equals modulus of
determinant. -/

open _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Set _root_.Pointwise _root_.ENNReal _root_.Function _root_.AddSubgroup _root_.MeasureTheory.AddSubgroup


variable {n R A B Z G} [Fintype n] [Group Z] [MeasurableSpace Z] [MeasurableMul Z] [Group G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
  [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [DistribMulAction G A]
  [ContinuousConstSMul G A] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [PolishSpace A]

variable [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [μ.IsAddHaarMeasure] [MeasurableSpace A]
  [BorelSpace A] {ν : Measure A} [ν.IsAddHaarMeasure] {O : Subring R}

lemma map_smul_eq_inv_distribHaarChar_smul (a : G) : ν.map (a • ·) =
  ENNReal.ofReal (distribHaarChar A a)⁻¹ • ν := ext (by
  simp_all [coe_nnreal_eq, measurable_const_smul, preimage_smul, ← distribHaarChar_mul])

variable [PolishSpace R] (ho : @IsOpen R _ O) (hc : @IsCompact R _ O)
include ho hc

/-- Let O be a compact open subring of R and let a in O be a unit of R. Then `genIndex` of a, the
inverse module of a, equals the number of elements of the quotient ring O/aO. -/
lemma genIndex_eq_card {a} ha (u : IsUnit a) : genIndex a =
  Nat.card (O ⧸ Ideal.span {(⟨a, ha⟩ : O)}) := by
  erw [← genIndex_eq_inv_distribHaarChar u.unit,
    inv_distribHaarChar_eq_relIndex_div O.toAddSubgroup ho hc, O.relIndex_eq_one.2]
  simpa using! (congrArg index (by aesop (add simp [Ideal.mem_span_singleton', mul_comm]))).symm
  rintro _ ⟨⟩; aesop

end GRHLean
end


