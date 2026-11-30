-- Prove2me | Definitions.hex_25.hex_7a.Def_GRHLeanT012
-- name    : GRHLeanT012
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T18:05:44.245912+00:00
-- url     : https://prove2.me/theorems/257ae6aa-bbe8-44ab-acf4-3bbba25be99c
-- title:
--   Definitions bundle GRHLeanT012 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 68 declarations of that development: 19 definitions, 1 inductive type or structure, 1 instance and 47 theorems. The definitions and types are `GRHLean.IsCutDegree`, `GRHLean.IsProfiniteRing`, `GRHLean.IsTameAtLevel`, `GRHLean.LandsIn`, `GRHLean.LineBundle`, `GRHLean.LineBundle.H0`, `GRHLean.LineBundle.IsFrame`, `GRHLean.LineBundle.IsIsomorphic`, `GRHLean.LineBundle.IsSection`, `GRHLean.LineBundle.inv`, `GRHLean.LineBundle.mul`, `GRHLean.LineBundle.one`, `GRHLean.LineBundle.pull`, `GRHLean.PointFn`, `GRHLean.PointFn.IsRegularOn`, `GRHLean.PointFn.evalSection`, `GRHLean.PointFn.ofSection`, `GRHLean.PointFn.pull`, `GRHLean.RealVectors`, `GRHLean.Shape.n`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.DiscreteSeries.CuspKernel.CircleMean`, `Lib.GaloisRep.Hilbert90.TameDescent`, `Lib.General.Analysis.OstrowskiTaussky`, `Lib.General.Geometry.PointFunctions`, `Lib.General.Geometry.ProjectiveSpace`, `Lib.General.Geometry.ReducedClosure`, `Lib.General.Groups.ValuationPair`, `Lib.General.LinearAlgebra.ExtendColumns`, `Lib.Shimura.ThetaModuli.CutOutIdeals`, `Lib.Shimura.Uniformisation.ModuliPoint`.
--
--   **Imports.** It imports the bundle `GRHLeanT008` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT020`, `GRHLeanT021`, `GRHLeanT022`, `GRHLeanT024`, `GRHLeanT025`, `GRHLeanT027`, `GRHLeanT028`, `GRHLeanT029`, `GRHLeanT030` and `GRHLeanT031`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Group.Ideal
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.FinEnum
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.HasLaw
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_8c.hex_4a.Def_GRHLeanT008

section
-- module Solutions.GRHLean.Lib.DiscreteSeries.CuspKernel.CircleMean
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean
namespace MeasureTheory end MeasureTheory

/-! Known result: Schur orthogonality, and coefficients of integrable discrete series are cusp
forms. Orthogonality is proved for the module generated by one explicit coefficient of U(p,q).
Vanishing of constant terms is proved for any continuous integrable minimal idempotent kernel e
(with e(g⁻¹) = conj e(g) and e(1) ≠ 0) having one moment, tested on bounded
continuous functions invariant under the radical. Source: R. Godement, C. R. Acad. Sci. Paris 225
(1947) 521-523, 657-659; N. Wallach, Real Reductive Groups I (1988), ch. 7; nearest to this proof
are B. Barnes, Proc. Edinburgh Math. Soc. 23 (1980), and A. Valette, Math. Ann. 294 (1992) 277-287.

This file: Cauchy-Schwarz, Fubini along measure-preserving maps, convolution; integrable minimal
idempotent definition. Integrable idempotent kernel kills bounded continuous functions invariant
under the unipotent radical. -/

open _root_.BoundedContinuousFunction _root_.Complex _root_.ComplexConjugate _root_.ENNReal _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.ProbabilityTheory

variable {Z W X} [MeasurableSpace Z] [MeasurableSpace W] {μ : Measure Z} {ν : Measure W}
  [NormedAddCommGroup X] {F : Z → X}

lemma IsBoundedMeasurable.comp (h : IsBoundedMeasurable F) (j : W → Z) (m :
  Measurable j := by fun_prop) : IsBoundedMeasurable (F <| j ·) := ⟨by fun_prop, h.2.imp (by tauto)⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Analysis.OstrowskiTaussky
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of real and complex analysis (textbook or folklore).

This file: Elementary lower bound n ≤ φ(n)(2 log n + 1) for Euler's totient. Schur polynomials in
polynomial coefficients; bialternant formula with the Vandermonde determinant. Tube lemma for a
jointly continuous map over a compact set. Strong integral of a family of bounded operators; small
calculus helpers. Ostrowski-Taussky determinant inequality; operator norm versus matrix entries. -/

open _root_.GRHLean.Finset _root_.Finset _root_.Real _root_.Nat _root_.Finset.Nat _root_.Prime _root_.Nat.Prime _root_.GRHLean.Matrix _root_.Matrix _root_.Polynomial _root_.Real.Polynomial _root_.Fin _root_.Matrix.Fin _root_.Lagrange _root_.MeasureTheory _root_.Function

variable {a} (l : Fin a → ℕ) {R S : Type} [CommRing R] [CommRing S] (r : Fin a → R)
  (s : Multiset R)

open _root_.Ideal in
lemma Ideal.mk_span_eq_iff_dvd_sub {R} [CommRing R] {a x y : R} :
    Ideal.Quotient.mk (span {a}) x = Ideal.Quotient.mk _ y ↔ a ∣ x - y := Ideal.Quotient.eq.trans mem_span_singleton

open _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.Fintype

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Groups.ValuationPair
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInvolutiveStarFinPlace _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.G.mat_snd _root_.GRHLean.Gf.codRestrict_apply _root_.GRHLean.Gf.coe_inv _root_.GRHLean.Gf.coe_mul _root_.GRHLean.Gf.coe_mul' _root_.GRHLean.Gf.coe_one _root_.GRHLean.Gf.subtype_apply _root_.GRHLean.IsClassFunction _root_.GRHLean.Kf.map_apply _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of group theory (textbook or folklore).

This file: Unitary group of a form over a star ring; integral, congruence subgroups; topology
instances. Abstract Heisenberg bicharacter, representation, vacuum function and group action with
cocycle. Twisted norm and its basic laws, tame cyclic actions, profinite rings. Ring pairs behaving
as valuation rings after patching along idempotents. -/

noncomputable section

attribute [-simp] Unitary.mul_star_self_of_mem

attribute [fun_prop] Continuous.mul_const

open _root_.Function _root_.GRHLean.Matrix _root_.Matrix _root_.MeasureTheory _root_.MulOpposite _root_.Set _root_.Set.Notation _root_.Topology _root_.Units

attribute [simp] Matrix.one_apply conjTranspose_fromCols_eq_fromRows_conjTranspose
  conjTranspose_fromRows_eq_fromCols_conjTranspose fromCols_mul_fromRows fromCols_mul_fromBlocks
  fromBlocks_mul_fromRows fromCols_map fromRows_map fromBlocks_multiply fromBlocks_conjTranspose
  fromBlocks_map

/-- Change of index along a bijection e: α → β. A universal or existential statement over β, and
a finite sum or product over β, may be rewritten over α by substituting e(x). -/
lemma reindex_equiv {F α β} [EquivLike F α β] (e : F) : (∀ {p : β → _}, (∀ y, p y) ↔ ∀ x, p (e x)) ∧
    (∀ {p : β → _}, (∃ y, p y) ↔ ∃ x, p (e x)) ∧ ∀ [Fintype α] [Fintype β] {M : Type} (f : β → M),
    (∀ [AddCommMonoid M], ∑ i, f i = ∑ i, f (e i)) ∧ ∀ [CommMonoid M], ∏ i, f i = ∏ i, f (e i) :=
  have b := EquivLike.bijective e
  ⟨b.2.forall, b.2.exists, fun _ ↦ by simp [b.sum_comp, b.prod_comp]⟩

variable {X Y} [TopologicalSpace X] [TopologicalSpace Y] {s K : Set X} {f : Y → X}

variable {E} [NormedAddCommGroup E] [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X}
  [IsFiniteMeasureOnCompacts ν] {f : X → E}

variable {m n R S : Type*}

variable [Fintype n] [CommRing R] [CommRing S] {O : Subring R} (ε : n → ℤˣ)

variable {f : O →+* S} {k : intGL n O}

variable [StarRing R] [StarRing S] (J : Matrix n n R) (f : R →+* S)

variable {J} (g : U J) (hf : ∀ x, f (star x) = star (f x) := by simp)

namespace U

variable {f}

lemma continuous_map [TopologicalSpace R] [TopologicalSpace S] (hf : Continuous f := by fun_prop)
    {h J' h'} : Continuous (map f h h' : U J → U J') := .subtype_mk (by simp; fun_prop) _

end U

variable [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R] (J : Matrix n n R)

variable {J} [T2Space R]

/-- For invertible J over a Hausdorff topological commutative ring with continuous involution,
the map sending an element of U(J) to its matrix is a closed embedding. -/
lemma U.isClosedEmbedding_mat (hJ : IsUnit J) : IsClosedEmbedding (·.1.1 : U J → _) :=
  .of_comp (isEmbedding_graph (f := (op <| J⁻¹ * ·ᴴ * J)) (by fun_prop)) (by
    simpa [← isUnit_iff_isUnit_det, *, ↓comp_def, ← form_mul_inv_eq, mul_assoc] using
      isClosedEmbedding_embedProduct.comp (isClosed_U _).isClosedEmbedding_subtypeVal)

variable {A} [Fintype m] [AddGroup A] [TopologicalSpace A] [MeasureSpace A]
  [(@volume A _).IsAddHaarMeasure] [SigmaFinite (@volume A _)] [MeasurableAdd A]

open _root_.ComplexConjugate
variable (W) [AddCommGroup W] [TopologicalSpace W]

variable {M} [Monoid M] {R n : _} [CommRing R] [Fintype n] [StarRing R] {G} [Group G] {K : Subgroup
  G}

/-- σ^p = 1, p > 0, σ(m) = m, some e has ∑_{i<p} σ^i(e) ≡ 1 mod m, and for 0 < i < p every prime
ideal modulo which σ^i is the identity contains m. -/
def IsTameAtLevel (σ : R →+* R) p m := σ m = m ∧ (∃ e, m ∣ ∑ i ∈ .range p, (σ ^ i) e - 1)
    ∧ σ ^ p = 1 ∧ 0 < p ∧ ∀ i ∈ Set.Ioo 0 p, ∀ P [Ideal.IsPrime P], (∀ x, (σ ^ i) x - x ∈ P) → m ∈ P

/-- Every sequence in R has a unique limit along the hyperfilter on ℕ, for the topology given by
the ideals MR, M a nonzero natural number. -/
def IsProfiniteRing R [CommRing R] := ∀ x : ℕ → R, ∃! L, ∀ M ≠ 0, ∀ᶠ N in .hyperfilter ℕ,
  M.cast ∣ x N - L

attribute [local simp] add_mul mul_add smul_smul mul_sub sub_mul

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.GaloisRep.Hilbert90.TameDescent
attribute [-instance] _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Hilbert 90 for GL_n and norm surjectivity on units, for a cyclic action at
congruence level. The results are stated over Artinian, finite or profinite rings, and also for
finite ideles. The action need only be free away from an invariant element m and have an element of
trace one modulo m, and the cocycles, coboundaries and units are congruent to 1 modulo m. Source: A.
Speiser 1919; J.-P. Serre, Corps locaux, 1962, Ch. X §1 Prop. 3 and Ch. V §2; S. Chase, D. Harrison,
A. Rosenberg, Galois theory and Galois cohomology of commutative rings, Mem. AMS 52, 1965; for the
norm on O[γ], P. Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013,
Lemma 2.2. -/

open _root_.Algebra _root_.Nat _root_.Quotient _root_.Filter _root_.GRHLean.Finset _root_.Finset _root_.Function _root_.GRHLean.Ideal _root_.Ideal _root_.GRHLean.Matrix _root_.Matrix _root_.MulEquiv _root_.GRHLean.Subgroup _root_.Subgroup _root_.Ideal.Quotient

attribute [local simp] map_smul' RingHom.ext_iff add_assoc mul_assoc

variable {R n B V} [CommRing R] [CommRing B] [Fintype n] {σ : R →+* R} {p : ℕ} {m x : R} (o :
  IsProfiniteRing R) {θ : B →+* B} (t : IsTameAtLevel σ p m) (h : IsArtinianRing R ∨
  IsProfiniteRing R) [AddCommGroup V] [Module R V] (τ : V →ₛₗ[σ] V)

/-- If a ring endomorphism σ of a commutative ring R has σ² = 1, some x − σ(x) is a unit, and
σ(m) = m, then σ acts tamely at level m with p = 2 (`IsTameAtLevel`). -/
lemma IsTameAtLevel.of_skew (h : σ ^ 2 = 1) (u : IsUnit (x - σ x)) : σ m = m → IsTameAtLevel σ 2
  m := (⟨·, u.exists_right_inv.imp' (x * ·) fun z e ↦ ⟨0, by simp_all [range]; grind [map_one σ]⟩,
  h, by simp, fun 1 _ _ _ H ↦ mem_of_dvd _ (neg_sub x _ ▸ u.neg.dvd) (H x)⟩)

lemma isFixedPt_norm (e : σ ^ p = 1) : IsFixedPt σ (∏ i ∈ range p, (σ ^ i) x) :=
  isFixedPt_prod_range _ _ congr($e x)

namespace IsTameAtLevel

include t

lemma of_map (f : R →+* B) (hf : Semiconj f σ θ) : θ ^ p = 1 → IsTameAtLevel θ p (f m) :=
    (⟨by rw [← hf, t.1], t.2.1.imp' f fun _ ↦ (by simpa [hf.iterate_right ..] using map_dvd f ·), ·,
    t.2.2.2.imp_right (fun P _ _ ↦ · · · (P.comap f) (by simp_all [hf.iterate_right ..]))⟩)

/-- For R profinite (`IsProfiniteRing`) and σ tame at level m, each R/N! is finite and the
endomorphism induced by σ is tame there; some R-algebra map ∏_N R/N! → R intertwines the induced
endomorphisms with σ. -/
lemma exists_algHom_of_finite_quotients (o : IsProfiniteRing R) : let I N := span {↑N}
  let q N := quotientMap (I N) σ (by aesop)
  ∃ Λ : _ →ₐ[R] R, Semiconj Λ (Pi.map (q · !)) σ ∧ ∀ N, Finite (R ⧸ I N !) ∧
    IsTameAtLevel (q N !) p m := by
   intro I q; simp [IsProfiniteRing, ← eq_zero_iff_dvd] at o
   choose Λ a u using fun x : ∀ N, R ⧸ I N ! ↦ o (out ∘' x)
   have H {F} (G : ∀ M, _) (e : ∀ {M}, Semiconj₂ (mk _) F (G M))
     x y : Λ (fun N ↦ G _ (x N) (y N)) = F (Λ x) (Λ y) := .symm (u _ _ fun M h ↦ by
     filter_upwards [a x M h, a y M h, hyperfilter_le_atTop (mem_atTop M)] with N d d' l
     grw [e.eq, ← d, ← d', ← e.eq, mk_span_eq_iff_dvd_sub, dvd_factorial (by lia)
       l]; simp [e.eq, I, ← eq_zero_iff_dvd])
   have c a := H (fun _ _ _ ↦ mk _ a) (by tauto) 0 0
   use ⟨.mk' ⟨⟨Λ, c 1⟩, H _ (map_mul _)⟩ (H _ (map_add _)), c⟩, (H (const _ <| q ·) (by tauto) 0 :),
     fun N ↦ ⟨.of_not_infinite fun i ↦ ((Set.toFinite {_}).preimage_embedding _).notMem_hyperfilter
     (by simpa using! (o (out ∘ i.natEmbedding _)).choose_spec.1 N ! (by simp)), t.of_map _
     (by tauto) (by ext x; apply IsPeriodicPt.map congr($(t.2.2.1) x); tauto)⟩

/-- Galois descent at a prime: if σ is tame at level m and τ is σ-semilinear on V with τ^p = 1,
then for each prime P not containing m some r ∉ P multiplies V into the span of the τ-fixed
vectors. -/
lemma exists_smul_mem_span_fixedPoints (hτ : ∀ v, τ^[p] v = v) P [i : IsPrime P] (hm : m ∉ P) :
    ∃ r ∉ P, ∀ v, r • v ∈ Submodule.span R (fixedPoints τ) := by
  choose! u w using (not_forall.1 <| hm ∘ t.2.2.2.2 · · P)
  refine ⟨_, ?_, fun v ↦ ((∑ z ∈ range p, (LinearMap.proj z).smulRight (τ^[z] v)).map_span_le ..).2
    ?_ ⟨_, (adjoin_eq_span ..).le (prod_mem (by aesop) : ∏ x ∈ Ioo 0 p, ((σ ^ x) (u x) • 1 - (σ ^ ·
    <| u x)) ∈ adjoin R (RingHom.pi (σ ^ ·)).range), (LinearMap.sum_apply ..).trans (sum_eq_single 0
    (by simp_all [prod_eq_zero (i := ·), zero_lt_iff]) ?_)⟩⟩ <;> simp_all [IsTameAtLevel,
    i.prod_mem_iff]
  exact fun _ ↦ Submodule.subset_span (fixed_sum (τ : V →+ V) _ (by aesop))

end IsTameAtLevel

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Geometry.ReducedClosure
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic geometry (textbook or folklore).

This file: Line bundles as cocycles of functions on ring-valued points; sections, frames. Dense
complex points, reduced closure, lifting maps into closed subschemes. -/

open _root_.AlgebraicGeometry _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.IsLocalRing _root_.RingHom _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y Z : Scheme.{0}} {ι κ : Type} {t : Y ⟶ X} {U' : X.Opens} (ξ : κ → (Spec ⟨ℂ⟩ ⟶ X))

/-- The morphism t: Y → X lands in the open U, that is, t⁻¹U is all of Y. -/
def LandsIn (t : Y ⟶ X) (U : X.Opens) := ⊤ ≤ t ⁻¹ᵁ U

/-- Functions on ring-valued points of X: rules attaching an element of A to every point Spec A
→ X, for every ring A, with no compatibility required. -/
abbrev PointFn X := ∀ A, (Spec.{0} A ⟶ X) → A

@[simp] lemma landsIn_inf {V} : LandsIn t (U' ⊓ V) ↔ LandsIn t U' ∧ LandsIn t V := forall₂_and

@[simp] lemma landsIn_top : LandsIn t ⊤ := le_rfl

@[simp] lemma landsIn_preimage {s} : @LandsIn _ Z s (t ⁻¹ᵁ U') ↔ LandsIn (s ≫ t) U' := .rfl

lemma LandsIn.comp {U : X.Opens} : LandsIn t U → ∀ a, @LandsIn _ Z (a ≫ t) U := by tauto

/-- The function f is regular on U: for points t: Spec A → X landing in U, its value commutes
with all ring maps φ: A → B. -/
def PointFn.IsRegularOn (f : PointFn X) U := ∀ ⦃A B⦄ φ t, LandsIn t U → f B (Spec.map φ ≫ t) =
  φ (f A t)

/-- For a point t: Spec A → X landing in U, the ring map Γ(X, U) → A evaluating sections at t. -/
noncomputable def PointFn.evalSection {A} t (h : LandsIn t U') :=
  t.appLE U' ⊤ h ≫ (Scheme.ΓSpecIso A).1

/-- The function on points given by a section s over U: its value at t is t*s if t lands in U,
and 0 otherwise. -/
noncomputable def PointFn.ofSection {U : X.Opens} :
    Γ(X, U) →ₙ+* PointFn X := by use! fun s _ t ↦ if h : _ then evalSection t h s else 0 <;> aesop

/-- A line bundle on X as an open cover U_i with transition functions g_ij regular on U_i ∩ U_j,
satisfying g_ii = 1 and g_ij g_jk = g_ik. -/
@[ext] structure LineBundle (X : Scheme.{0}) (ι : Type) where
  opens : ι → X.Opens
  transition : ι → ι → PointFn X
  cover : ⨆ i, opens i = ⊤ := by simp [← iSup_inf_iSup, ← iInf_iSup_eq_of_finite, LineBundle.cover]
  regular i j : (transition i j).IsRegularOn (opens i ⊓ opens
    j) := by simp_all [PointFn.IsRegularOn, LineBundle.regular _ _ _ _]
  transition_self i A t : LandsIn t (opens i) →
    transition i i A t = 1 := by simp +contextual [LineBundle.transition_self]
  transition_trans i j k A t : LandsIn t (opens i) → LandsIn t (opens j) → LandsIn t (opens k) →
    transition i j A t * transition j k A t = transition i k A t :=
    by (try simp +contextual [LineBundle.transition_trans,
    ← Finset.prod_mul_distrib]) <;> grind [LineBundle.transition_trans]

variable (L : LineBundle X ι) (M : LineBundle X κ) (R) [CommRing R] [X.Over (Spec ⟨R⟩)] (p :
  Y ⟶ X) (s : ι → PointFn X)

/-- For p: Y → X and a function f on ring-valued points of X, the function t ↦ f(p∘t) on
ring-valued points of Y. -/
@[simp] noncomputable def PointFn.pull (f : PointFn X) : PointFn Y := (f · <| · ≫ p)

noncomputable instance instAlgebraPointFn :
    Algebra R (PointFn X) := toAlgebra (.pi fun _ ↦ .pi (· ≫ X ↘ Spec ⟨R⟩ |> preimage |>.hom))

/-- The pull-back of the line bundle (U_i, g_ij) along p: Y → X, with cover p⁻¹U_i and
transition functions p*g_ij. -/
@[simps] noncomputable def LineBundle.pull :=
  mk _ (L.transition · · |>.pull p) (p.iSup_preimage_eq_top L.3)

/-- The trivial line bundle on X: the single open set X and the transition function 1. -/
@[simps] def LineBundle.one : LineBundle X Unit where opens _ := ⊤; transition _ _ := 1

/-- The dual line bundle: the same cover, with (i, j) transition function g_ji. -/
@[simps] def LineBundle.inv := mk L.opens fun i ↦ (L.transition · i)

/-- The tensor product L ⊗ M: the cover by the intersections U_i ∩ V_a, with products of
transition functions; for linear systems, the Segre product. -/
@[simps] def LineBundle.mul := mk (fun i : ι × κ ↦ L.opens i.1 ⊓ M.opens i.2) fun i j ↦
  L.transition i.1 j.1 * M.transition i.2 j.2

/-- The family (s_i) is a global section of L: each s_i is regular on U_i, and s_i = g_ij s_j at
points landing in U_i and U_j. -/
def LineBundle.IsSection := (∀ i, (s i).IsRegularOn (L.opens i)) ∧ ∀ i j A t,
  LandsIn t (L.opens i) → LandsIn t (L.opens j) → s i A t = L.transition i j A t * s j A t

/-- The family s is a nowhere vanishing global section of L: a section with s_i a unit at every
point landing in U_i. -/
def LineBundle.IsFrame := L.IsSection s ∧ ∀ i A t, LandsIn t (L.opens i) → IsUnit (s i A t)

/-- The line bundles L and M are isomorphic: L ⊗ M⁻¹ has a nowhere vanishing global section. -/
def LineBundle.IsIsomorphic := ∃ u, (L.mul M.inv).IsFrame u

/-- The R-module of global sections of L, for a scheme X over R. -/
def LineBundle.H0 : Submodule R (ι →
  PointFn X) := by use! {s | L.IsSection s ∧ ∀ i A t, ¬LandsIn t (L.opens i) → s i A t =
  0} <;> simp [IsSection, PointFn.IsRegularOn, HSMul.hSMul, SMul.smul] <;> grind

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Geometry.PointFunctions
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic geometry (textbook or folklore).

This file: Regular functions via functor of points: evaluation, gluing, fpqc descent of
functions. -/


open _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.TopologicalSpace.Opens _root_.AlgebraicGeometry.Scheme _root_.TopCat.Presheaf _root_.CategoryTheory.Hom _root_.AlgebraicGeometry.Scheme.Hom _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec
  _root_.CategoryTheory.Limits.pullback _root_.CategoryTheory.EffectiveEpi _root_.CategoryTheory.Category _root_.IsLocalRing _root_.AlgebraicGeometry.IsOpenImmersion
variable {X Y κ U A B x} {f g : PointFn X} {t : Spec A ⟶ X} {V : κ → X.Opens} (hU :
  IsAffineOpen U) (p : Y ⟶ X) (s : Γ(X, U)) (hf : f.IsRegularOn U) (hg : g.IsRegularOn U) (M :
  LineBundle Y κ) {z : Spec B ⟶ X} [IsLocalRing B]

lemma LandsIn.mono {t V} : @LandsIn X Y t U → U ≤ V → LandsIn t V := by tauto

lemma landsIn_iff_mem : LandsIn z U ↔ z (closedPoint B) ∈ U :=
  top_le_iff.trans closed_point_mem_iff.symm

lemma LineBundle.exists_landsIn t : ∃ i,
  @LandsIn Y (Spec B) t (M.opens i) := by simp [landsIn_iff_mem, ← mem_iSup, M.3]

lemma landsIn_opensRange {R c} [@IsOpenImmersion (Spec R) X c] : LandsIn t c.opensRange ↔ ∃ φ,
  map φ ≫ c = t := ⟨fun h ↦ ⟨preimage (lift c t (by aesop)), by simp⟩, by aesop_cat⟩

lemma landsIn_comp_incl {t} : @LandsIn X Y (t ≫ U.ι) U := by aesop_cat

lemma landsIn_iInf [Finite κ] : LandsIn p (iInf V) ↔ ∀ a,
  LandsIn p (V a) := by simp [LandsIn, ← coe_inj, coe_iInf]

lemma hom_ext_of_cover {f g : Y ⟶ X} (h : ∀ i A t, @LandsIn Y (Spec A) t (M.opens i) → t ≫ f =
  t ≫ g) : f = g := (Y.openCoverOfIsOpenCover _ M.3).affineRefinement.openCover.hom_ext _ _ fun _ ↦
  h _ _ _ landsIn_comp_incl

/-- Gluing: let U_i be the cover of a line bundle M on Y, and F_i(t): Spec A → X be given for
each t: Spec A → Y landing in U_i, compatibly with ring maps and change of i. Then some f: Y
→ X has f∘t = F_i(t) always. -/
lemma exists_hom_of_cover (F : ∀ i _ t, LandsIn t (M.opens i) → (_ ⟶ X)) (h : ∀ i j A B φ t hi hj,
  F j B (@map A B φ ≫ t) hj = map φ ≫ F i A t hi) : ∃ f, ∀ i A t hi, t ≫ f = F i A t hi :=
  have K {i j A B t s} hi hj : fst t s ≫ F i A t hi = snd .. ≫ F j B s hj := hom_ext_of_cover
    .one (by simp_all [homEquiv.surjective.forall]; grind [LandsIn.comp, condition, =_ h _ j])
  ⟨_, fun _ _ t _ ↦ Cover.hom_ext (.pullback₁ t _) _ _ fun _ ↦ by
    erw [condition_assoc, (Y.openCoverOfIsOpenCover _
      M.3).affineRefinement.openCover.ι_glueMorphisms _ fun _ _ ↦ K landsIn_comp_incl _, K]; rfl⟩

lemma le_of_cover {U W} (h : ∀ i A t, @LandsIn Y (Spec A) t (M.opens i) → LandsIn t U →
  LandsIn t W) : U ≤ W := fun
  x ↦ (M.exists_landsIn (fromSpecStalk ..)).rec (by simpa [landsIn_iff_mem] using h · _ _ ·)

namespace PointFn

lemma ofSection_eq h s : @ofSection X U s A t = evalSection t h s := dite_eq_left h

lemma ofSection_appLE {W} e s (h : LandsIn x W) : ofSection (p.appLE U W e s) A x = ofSection s A (x
  ≫ p) := by rw [ofSection_eq, ofSection_eq, evalSection, evalSection, ← appLE_comp_appLE] <;> tauto

lemma isRegularOn_ofSection : (ofSection s).IsRegularOn U := by (repeat intro); erw
  [← ofSection_appLE, ofSection_eq, evalSection, ΓSpecIso_naturality, ofSection_eq] <;> tauto

lemma ofSection_map {V} i : LandsIn t V → @ofSection X V (X.presheaf.map i s) A t =
  ofSection s A t := ofSection_appLE (𝟙 X) _ s

lemma landsIn_fromSpecStalk : x ∈ U → LandsIn (X.fromSpecStalk x) U := by simp [landsIn_iff_mem]

lemma map_evalSection_fromSpec h : map (evalSection t h) ≫ hU.fromSpec = t := by
  simp [evalSection, hU.SpecMap_appLE_fromSpec t (isAffineOpen_top _) h, IsAffineOpen.fromSpec_top]

@[simp] lemma ofSection_map_fromSpec φ : ofSection s A (map φ ≫ hU.fromSpec) = φ s := by
  rw [ofSection_eq, map_injective ((cancel_mono _).1 (map_evalSection_fromSpec ..))]; aesop_cat

lemma ofSection_fromSpecStalk hx s : ofSection s _ (X.fromSpecStalk x) =
  X.presheaf.germ U x hx s := by erw [ofSection_eq (landsIn_fromSpecStalk hx), evalSection, appLE,
  fromSpecStalk_app, (ΓSpecIso _).inv_hom_id_apply] <;> tauto

lemma landsIn_basicOpen (h : LandsIn t U) s : LandsIn t (X.basicOpen s) ↔
  IsUnit (@ofSection X U s A t) := by
  rw [LandsIn, ← inf_eq_left, ← basicOpen_appLE, ofSection_eq h]
  simpa using! PrimeSpectrum.iSup_basicOpen_eq_top_iff (f := ![_])

lemma ofSection_appTop c A t : ofSection (p.appTop c) A t = ofSection c A (t ≫ p) := rfl

/-- Descent of functions: for p: Y → X flat, surjective, quasi-compact and V_a the cover of M on
Y, regular f_a on p⁻¹U ∩ V_a agreeing at points with the same image in X are pull-backs of
one section over U. -/
lemma exists_ofSection_glue [Flat p] [Surjective p] [QuasiCompact p] (f : _ → _) (hf : ∀ a,
  IsRegularOn (f a) (p ⁻¹ᵁ U ⊓ M.opens a)) (h : ∀ a b A t s, t ≫ p = s ≫ p → LandsIn (t ≫ p) U →
  LandsIn t (M.opens a) → LandsIn s (M.opens b) → f a A t = f b A s) : ∃ s, ∀ a A t, LandsIn (t ≫ p)
  U → LandsIn t (M.opens a) → @ofSection X U s A (t ≫ p) = f a A t := (exists_hom_of_cover
  (M.pull (fst ..)) (fun a A t _ ↦ specMap (FreeCommRing.lift ![f a A (t ≫ fst ..)]))
  (by simp_rw [← map_comp]; congr!; ext; simp; rw [← hf, h] <;> simp_all [LandsIn.comp, condition,
  landsIn_comp_incl])).elim fun q e ↦ ⟨inv (appLE ..) (appTop (desc (snd p U.ι) q fun a b E ↦
  hom_ext_of_cover ((M.pull (a ≫ fst ..)).mul (M.pull (b ≫ fst ..))) (by simp_all [← assoc]; grind
  [condition, landsIn_comp_incl])) ((ΓSpecIso _).2 (.of 0))), fun a A t _ _ ↦ by erw [← lift_fac U.ι
  (t ≫ p) (by aesop), ← ofSection_appLE, IsIso.inv_hom_id_apply, ofSection_appTop, ← lift_snd_assoc
  (f := p) t, fac, e a, ofSection_eq, evalSection, ΓSpecIso_naturality] <;> simp [lift_fst, *]⟩

include hf

namespace IsRegularOn

lemma exists_ofSection : ∃ s, ∀ A t, LandsIn t U → @ofSection X U s A t = f A t := by
  simpa using exists_ofSection_glue (𝟙 X) .one (fun _ ↦ f) (by simpa [IsRegularOn])

lemma mono {V} : V ≤ U → f.IsRegularOn V := by aesop_cat

lemma mul {V} : g.IsRegularOn V → (f * g).IsRegularOn (U ⊓ V) := by simp_all [IsRegularOn]

include hg

/-- Let p: Y → X be quasi-compact and scheme-theoretically dominant, V_a the cover of M on Y.
Functions f, g regular on U agree on U if their pull-backs agree on each p⁻¹U ∩ V_a. -/
lemma ext_of_dominant [IsSchemeTheoreticallyDominant p] [QuasiCompact p] (h : ∀ a A t, LandsIn (t ≫
  p) U → LandsIn t (M.opens a) → f A (t ≫ p) = g A (t ≫ p)) A t : LandsIn t U → f A t = g A t := by
  grind [(p.app_injective _ (section_ext Y.sheaf _ _ _ fun x k ↦ have := landsIn_fromSpecStalk k
    by repeat erw [← ofSection_fromSpecStalk]; simp_all [app_eq_appLE, ofSection_appLE]
       grind [M.exists_landsIn (Y.fromSpecStalk x)]) : hf.exists_ofSection.choose =
    hg.exists_ofSection.choose)]
end IsRegularOn
end PointFn

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Geometry.ProjectiveSpace
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic geometry (textbook or folklore).

This file: Picard group of a scheme, pull-back, fpqc descent of sections and frames. Projective
space over Z, O(1), linear systems, maps to projective space, projective embeddings. -/

open _root_.Int _root_.Localization _root_.Quotient _root_.AlgebraicGeometry _root_.GRHLean.CategoryTheory _root_.CategoryTheory _root_.CommRingCat _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.PointFn
  _root_.HomogeneousLocalization _root_.GRHLean.LandsIn _root_.IsLocalization _root_.GRHLean.LineBundle _root_.MvPolynomial _root_.Ring _root_.AlgebraicGeometry.Proj
  _root_.CategoryTheory.Limits _root_.CategoryTheory.MorphismProperty _root_.CategoryTheory.Limits.prod

section

attribute [local grind! .] isRegularOn_ofSection regular LineBundle.transition_trans landsIn_inf

attribute [local simp] IsRegularOn IsFrame IsSection

variable {X Y Z ι κ A} {L : LineBundle X ι} {M : LineBundle X κ} {u s} (hu : L.IsFrame u) (hs :
  L.IsSection s)
  (K : LineBundle X ι) (p π : Y ⟶ X) (q : Z ⟶ Y) [Flat π] [Surjective π] [QuasiCompact π] {i j : ι}

lemma LineBundle.isUnit_transition {t} : LandsIn t (K.opens i) → LandsIn t (K.opens j) →
  IsUnit (K.transition i j A t) := by grind [K.5, → K.6]

@[simp] lemma LineBundle.pull_comp : K.pull (q ≫ p) = (K.pull p).pull q := rfl

@[simp] lemma LineBundle.pull_id : K.pull (𝟙 X) = K := rfl

/-- For π: Y → X flat, surjective, quasi-compact, sections s of L and u of π*(M ⊗ L⁻¹), u
constant on fibres of π, some section r of M, r_i zero off U_i, has r_i(πt) =
u_(i,a)(t)·s_a(πt) whenever πt lands in U_i and V_a. -/
lemma LineBundle.exists_section_mul {u} (hu : ((M.mul L.inv).pull π).IsSection u) (hs :
  L.IsSection s) (H : ∀ i B t s, t ≫ π = s ≫ π → LandsIn (t ≫ π) ((M.mul L.inv).opens i) → u i B t =
  u i B s := by simp) : ∃ r, (M.IsSection r ∧ ∀ i A t, ¬LandsIn t (M.opens i) → r i A t = 0) ∧
  (∀ i a A t, LandsIn (t ≫ π) (M.opens i) → LandsIn (t ≫ π) (L.opens a) → r i A (t ≫ π) =
  u (i, a) A t * s a A (t ≫ π)) ∧ (((M.mul L.inv).pull π).IsFrame u → L.IsFrame s → M.IsFrame r) :=
  (Classical.skolem.1 fun i ↦ exists_ofSection_glue π (L.pull π) (u.curry i * PointFn.pull π
  ∘ s) (by simp_all) (by simp_all; grind)).imp' (ofSection <| · ·) fun r K ↦
  (fun e ↦ ⟨⟨e, fun _ _ _ ↦ (dite_eq_right ·)⟩, K,
    fun _ _ ↦ ⟨e, fun i _ _ h ↦ (landsIn_basicOpen h _).1
  (h.mono (π.surjective.forall.2 (le_of_cover (L.pull π) (by simp_all [↓landsIn_preimage]; grind
  [landsIn_basicOpen]) : π ⁻¹ᵁ _ ≤ π ⁻¹ᵁ X.basicOpen _)))⟩⟩) ⟨by grind, by
  intros; apply (((isRegularOn_ofSection _).mono _).ext_of_dominant π ((regular ..).mul
    (isRegularOn_ofSection _)) (L.pull π)) <;> simp_all [inf_assoc]; grind⟩

lemma LineBundle.IsIsomorphic.refl : K.IsIsomorphic K :=
  ⟨K.transition.uncurry, by simp; grind [isUnit_transition, IsRegularOn]⟩

lemma LineBundle.IsIsomorphic.exists_isFrame : L.IsIsomorphic M → Exists M.IsFrame →
  Exists L.IsFrame | ⟨_, h⟩, ⟨_, k⟩ => (exists_section_mul (𝟙 _) h.1 k.1).imp (by tauto)

lemma LineBundle.IsIsomorphic.mul {μ ν N P} : L.IsIsomorphic M → @IsIsomorphic X μ ν N P →
  (L.mul N).IsIsomorphic (M.mul P)
  | ⟨u, _⟩, ⟨v, _⟩ => ⟨fun ((a, b), c, d) ↦ u (a, c) * v (b, d), by simp_all; grind⟩

namespace LineBundle.IsFrame

include hu

lemma pull : (L.pull p).IsFrame (u · |>.pull p) := by aesop

lemma inv : L.inv.IsFrame (inverse <| u · · ·) := by simp_all; grind

end LineBundle.IsFrame

end

attribute [local instance] gradedAlgebra

attribute [local simp, local grind] IsRegularOn LandsIn.comp IsSection

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.LinearAlgebra.ExtendColumns
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Poincaré series along a Bessel subgroup, unfolding; unipotent strong approximation (known
result; see Lib.Adelic.Poincare.BesselSubgroup).

This file: Kronecker products, parabolic, unitriangular, Levi, parahoric subgroups; Bessel subgroups
and frame of the space. Independent columns extend to an invertible matrix; standard inclusion is
injective. -/

noncomputable section

open _root_.Fin _root_.GRHLean.Finset _root_.Finset _root_.LinearEquiv _root_.GRHLean.Matrix _root_.Matrix

variable {R : Type*} [CommRing R] (𝔰 : Shape) {S} [Fintype S] {a b c : S → Type}
  (A : ∀ s, Matrix (a s) (b s) R) {R'} [CommRing R'] (φ : R →+* R') {μ}

/-- The number n = ϱ + 1 of vectors in the frame (e_1, …, e_ϱ, z). -/
abbrev Shape.n := 𝔰.ϱ + 1

attribute [simp] Subgroup.copy

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.ThetaModuli.CutOutIdeals
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Moduli of abelian varieties by theta values (theta-null embedding, universal family)
(known result; see Lib.Shimura.ThetaModuli.UniversalFamily).

This file: Flatness over a local ring from constant Hilbert ranks, by standard monomials and
determinants. -/

noncomputable section


open _root_.AddSemigroupIdeal _root_.Finsupp _root_.Set
variable {ι κ J A k K : Type} [CommRing A] [Field k] (φ : A →+* k) {d : ℕ}
  (T : Ideal (MvPolynomial J A)) [Finite J] [IsLocalHom φ]

/-- Every monomial ideal in variables J that omits at most σ i monomials of degree r^i for all i
≤ d does so for all i. -/
def IsCutDegree (J : Type) d r (σ : ℕ → ℕ) := ∀ M : AddSemigroupIdeal (J →₀ ℕ),
  (∀ i ≤ d, (degree ⁻¹' {r ^ i} \ M.1).ncard ≤ σ i) → ∀ i, (degree ⁻¹' {r ^ i} \ M.1).ncard ≤ σ i

open _root_.MvPolynomial _root_.Module _root_.Submodule _root_.Ideal.Quotient _root_.Classical _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.LinearMap _root_.LinearMap _root_.Finite _root_.Set.Finite _root_.Module.Finite

attribute [local simp] map_eval coeff_map eq_zero_iff_mem coeff_sum Matrix.map RingHom.map_det
  Finset.prod_eq_zero_iff

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Shimura.Uniformisation.ModuliPoint
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

Set-up used by: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class
number.

This file: Finite adelic vectors modulo integral ones give the torsion module (E/O)^n. Complex
points of the unitary Shimura datum, lattices, periods, polarised tori, isomorphisms. -/

open _root_.GRHLean.Matrix _root_.Matrix _root_.NumberField _root_.QuotientAddGroup

section

variable {E n : Type} [Field E] [NumberField E] {x y : n → 𝔸f E} [Fintype n] (g : GL n (𝔸f E))

/-- The space (E ⊗ ℝ)ⁿ, written as n-tuples of elements of the product of copies of ℂ over the
infinite places of E. -/
abbrev RealVectors E (n : Type) [Field.{0} E] := n → InfinitePlace E → ℂ

end

end GRHLean
end


