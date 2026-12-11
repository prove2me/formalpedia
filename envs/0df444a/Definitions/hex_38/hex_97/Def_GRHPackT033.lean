-- Prove2me | Definitions.hex_38.hex_97.Def_GRHPackT033
-- name    : GRHPackT033
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-10T20:07:54.991912+00:00
-- url     : https://prove2.me/theorems/38976577-f6aa-5ed6-8cde-ba6dc5869de8
-- title:
--   Definitions bundle GRHPackT033 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHPack.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHPack.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHPack). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 20 declarations of that development: 1 definition, 1 inductive type or structure, 4 instances and 14 theorems. The definitions and types are `GRHPack.IsIsogeny`, `GRHPack.PeriodPair.hermitianForm`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.IdeleHilbert90`, `Lib.CM.Sigma.SigmaFunction`, `Lib.General.Analysis.FundamentalDomain`, `Lib.Shimura.AbelianScheme.KernelRing`, `Lib.Shimura.ComplexTheta.ThetaDimension`.
--
--   **Imports.** It imports the bundles `GRHPackT020`, `GRHPackT021` and `GRHPackT022` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHPackT045`, `GRHPackT046`, `GRHPackT048`, `GRHPackT049`, `GRHPackT050` and `GRHPackT055`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLeanT033 (bf044d1f-2191-4110-90ec-1271e6207088).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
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
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Iso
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
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Control.Traversable.Equiv
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.QuadraticForm.Basic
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
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.Discriminant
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
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.PiTensorProduct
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_f7.hex_4c.Def_GRHPackT020
import Definitions.hex_86.hex_25.Def_GRHPackT021
import Definitions.hex_ba.hex_1a.Def_GRHPackT022

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.Adelic.Adeles.IdeleHilbert90
attribute [-instance] _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instBorelSpace𝔸 _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGfForall𝔸f _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsStarStable𝔸fÔ _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasureSpace𝔸f _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNontrivial𝔸f _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceGeneralLinearGroup𝔸f _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSecondCountableTopology𝔸f _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.G.mat_fst _root_.GRHPack.G.mat_mul _root_.GRHPack.G.mat_ofMat _root_.GRHPack.G.mat_one _root_.GRHPack.G.mat_snd _root_.GRHPack.G.mat_sum _root_.GRHPack.Gf.codRestrict_apply _root_.GRHPack.Gf.coe_inv _root_.GRHPack.Gf.coe_mul _root_.GRHPack.Gf.coe_mul' _root_.GRHPack.Gf.coe_one _root_.GRHPack.Gf.subtype_apply _root_.GRHPack.IsClassFunction _root_.GRHPack.IsScalarFrame _root_.GRHPack.Kf.map_apply _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adelicTent _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.boxIndicator_apply _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjTranspose_map_toAdele _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.det_star _root_.GRHPack.entryMask _root_.GRHPack.evalAt_locGL _root_.GRHPack.evalAt_locGL_of_ne _root_.GRHPack.finIdeleAbs_locIdele _root_.GRHPack.finIdeleAbs_principalIdele _root_.GRHPack.ideleAbs_nonneg_and_ne_zero _root_.GRHPack.ideleAbs_pos _root_.GRHPack.ideleAbs_star _root_.GRHPack.ideleAt_locIdele _root_.GRHPack.ideleAt_locIdele_of_ne _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isUnit_stdForm _root_.GRHPack.locIdele_of_ne _root_.GRHPack.locIdele_same _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mem_idelesUnitOff _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.star_idem_conjClosure _root_.GRHPack.stdForm_conjTranspose _root_.GRHPack.stdForm_mul_self _root_.GRHPack.stdForm_one _root_.GRHPack.stdSpace_embFin _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.toAdele_half_add_half _root_.GRHPack.twoPowDiagConj _root_.GRHPack.volume_Ô
set_option maxSynthPendingDepth 3

open GRHPack

/-! Known result: base change, discreteness and compact quotient, and the modulus for the adeles of
a number field. Base change is proved for finite adeles only, and the full adeles are those of
totally complex fields with chosen embeddings. The measure is normalised so that the field has
covolume one. Source: J. W. S. Cassels, Global Fields, in Cassels-Fröhlich, Algebraic Number Theory,
1967, ch. II §§14-16; A. Weil, Basic Number Theory, ch. IV.

This file: A minor of a generic matrix is a non-zero polynomial. Gauss q-binomial theorem as a sum
over subspaces of a finite vector space. Functoriality of places and finite adeles under field maps
and complex conjugation. Base change of finite adeles as topological modules; Galois invariants of
finite adeles. Hilbert 90 for finite ideles under a cyclic Galois action. -/

open _root_.Algebra _root_.GRHPack.Ideal _root_.Ideal _root_.GRHPack.Finset _root_.Finset Fint _root_.IsTopologicalAddGroup _root_.Module _root_.NumberField _root_.Submodule _root_.NumberField.mixedEmbedding
  _root_.NumberField.mixedEmbedding.fundamentalCone

variable {K L M} [Field K] [NumberField K] [Field L] [Field M] [NumberField M] (g :
  L →+* M) (f : K →+* L) {Φ l n n'} [Fintype l] (τ : Φ) (i : l → n') (j : l → n) {u v : FinPlace M}

variable [NumberField L]

variable [Algebra K L] {ι} [Fintype ι] (b : Basis ι K L) (f : M →+* L) {σ : Gal(L/K)}

noncomputable instance (priority := low) adeleAlgebra : Algebra (𝔸f K) (𝔸f L) :=
  (finAdeleIncl ..).toAlgebra

@[local simp] lemma algebraMap_eq_finAdeleIncl : algebraMap .. = finAdeleIncl K L := rfl

attribute [local instance] IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  rightUniformSpace isUniformAddGroup_of_addCommGroup

omit [NumberField K]

lemma adeleMap_gal_pow i : adeleMap (σ : L →+* L) ^ i = adeleMap ↑(σ ^ i) := by
  induction i with aesop (add simp [pow_add, AlgEquiv.aut_one])

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.General.Analysis.FundamentalDomain
attribute [-instance] _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instBorelSpaceLocField _root_.GRHPack.instBorelSpace𝔸f _root_.GRHPack.instCharZeroLocField _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousStar𝔸f _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instInvolutiveStarFinPlace _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceLocField _root_.GRHPack.instMeasurableSpace𝔸f _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instProperSpaceLocField _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instStarRing𝔸f _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceDiscreteUnits _root_.GRHPack.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isOpen_ker_cycCharMod _root_.GRHPack.isProper_pi
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! General lemmas of real and complex analysis (textbook or folklore).

This file: Fourier inversion and uniqueness on a compact abelian quotient, via Stone-Weierstrass.
Mean over compact quotient equals fundamental-domain average; unfolding of sums over a lattice.
Bounded fundamental domain for a number field in adeles, with its volume. -/

open _root_.ContinuousMap _root_.Set _root_.Complex _root_.GRHPack.IsDualFamily _root_.GRHPack.MeasureTheory _root_.MeasureTheory _root_.NumberField _root_.QuotientAddGroup _root_.Submodule
  _root_.ZSpan _root_.nonZeroDivisors _root_.MeasureTheory.ContinuousMap _root_.MeasureTheory.Measure _root_.NumberField.mixedEmbedding

variable {B} {I : outParam (Type*)} [AddCommGroup B] [TopologicalSpace B]
  [AddCommGroup I] {B₀ : AddSubgroup B} {F : B → ℂ}
  {χ : outParam (I → B → ℂ)}

variable [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] [hχ : IsDualFamily B₀ χ]

lemma IsDualFamily.quotMean_eq_ite i : quotMean B₀ (χ i) = ite (i = 0) 1 0 := by
  have := quotMean_translate (hχ.1 i)
  split <;> simp_all [hχ.3, quotMean, hχ.zero_apply]; grind [hχ.6 i]

/-- Let χ satisfy `IsDualFamily` for B₀, with B/B₀ compact. For countable ι, ξ : ι → I with zero
set S, and c : ι → ℂ summable, the mean over B/B₀ of x ↦ ∑_i χ_{ξ(i)}(x) c_i is ∑_{i∈S} c_i. -/
lemma IsDualFamily.tsum_coeff_eq_quotMean {ι c} [Countable ι] (ξ : ι → I) {S : Set ι} (h : ∀ i,
  ξ i = 0 ↔ i ∈ S) (s : Summable c) : ∑' i : S, c i = quotMean B₀ (∑' i, χ (ξ i) · * c i) := by
  rw [tsum_subtype, quotMean, ← integral_tsum_of_summable_integral_norm] <;> simp [*,
    ← quotMean.eq_1, quotMean_eq_ite, indicator, hχ.4, s.norm, (hχ.1 _).integrable_out.mul_const]

lemma IsDualFamily.mul_quotMean_translate (hF : IsContPeriodic B₀ F) i a :
  χ i a * quotMean B₀ (fun x ↦ χ i x * F (x + a)) = quotMean B₀ fun x ↦ χ i x * F x := by grind
  [quotMean_translate (isContPeriodic_mul hF i) a, quotMean_const_mul, IsDualFamily]

/-- Fourier inversion for a dual family χ of characters of B modulo B₀: if F is continuous and
B₀-periodic and its coefficients a_i = mean(χ_i F) are summable, then F(x) = Σ_i χ_{−i}(x)
a_i for every x. -/
lemma IsDualFamily.fourier_inversion (hF : IsContPeriodic B₀ F) {a} (h : Summable a)
    (e : ∀ i, a i = quotMean B₀ fun y ↦ χ i y * F y) x : HasSum (fun i ↦ χ (-i) x * a i) (F x) := by
  let c : AddChar I C(_, ℂ) := by
    use (star ⟨_, hχ.1 · |>.continuous_out⟩) <;> simp [DFunLike.ext_iff, hχ.2, hχ.zero_apply]
  simpa [c, hχ.conj_apply, (hχ.1 _).apply_out_mk, ← hF.apply_out_mk x, mul_comm] using! hasSum_apply
    (hasSum_of_hasSum_Lp (g := a • ⇑c) (.of_norm (by simp [c, hχ.4, norm_eq_iSup_norm, h.norm])) (by
    simpa [HilbertBasis.repr_apply_apply, inner_toLp, c, funext e, mul_comm] using! (HilbertBasis.mk
    (by simp [c, inner_toLp, hχ.conj_apply, ← hχ.2, orthonormal_iff_ite, ← quotMean.eq_1,
      hχ.quotMean_eq_ite]; grind : Orthonormal ℂ (toLp 2 (.addHaarMeasure ⊤) ℂ ∘ c)) fun _ _ ↦ by
    erw [range_comp, span_image]
    apply (toLp_denseRange _ _ _ (by simp)).dense_image (by fun_prop) (stone_weierstrass_span
      (MonoidHom.mrange c.toMonoidHom) (by aesop (add simp hχ.conj_apply)) fun p q _ ↦
      p.out_equiv_out.1
      (leftRel_apply.2 (hχ.5 _ (by simp_all [add_neg_cancel_left p.out q.out ▸ hχ.3 .., c, hχ.4,
      ← norm_pos_iff, ← inv_eq_conj]))))).hasSum_repr (toLp 2 _ ℂ ⟨_, hF.continuous_out⟩))) x

/-- Let the χ_i form a dual family of characters of B modulo B₀, and F be continuous and
B₀-periodic. If χ_iF has mean zero for every i such that χ_i(a) = c whenever cF(x+a) = F(x)
for all x, then F = 0. -/
lemma IsDualFamily.eq_zero_of_coeff (hF : IsContPeriodic B₀ F) (h : ∀ i,
  (∀ a c, (∀ x, c * F (x + a) = F x) → χ i a = c) → quotMean B₀ (fun x ↦ χ i x * F x) = 0) x :
  F x = 0 := by simp [← (fourier_inversion hF summable_zero _
  x).tsum_eq, (by_cases id fun n ↦ h · fun a c e ↦ mul_right_cancel₀ n (by
     simpa [← quotMean_const_mul, mul_left_comm c, e] using congr(c * $(mul_quotMean_translate hF _
       a))))]

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.Shimura.ComplexTheta.ThetaDimension
attribute [-instance] _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instDiscreteTopologyDiscreteUnits _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNontrivial𝔸f _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceDiscreteUnits _root_.GRHPack.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Known result: Frobenius' dimension formula and irreducibility of the theta group. The form here
is basis-free and says that the square of the dimension is the index of the lattice in its dual. It
is proved together with irreducibility from a theta kernel on the torus, with no symplectic basis,
and the orthogonality relation and absence of base points follow. Source: G. Frobenius, Über die
Grundlagen der Theorie der Jacobischen Functionen, Crelle 97 (1884); Birkenhake–Lange, Complex
Abelian Varieties, 3.2.7, 4.1.5, 6.4; survey of proofs in D. Bump, A. Pekker, Proc. AMS 130 (2002)
3473–3481.

This file: Theta series converge; Frobenius dimension formula, irreducibility and Schur's lemma for
the theta group. -/

open _root_.FourierTransform _root_.Complex _root_.Module _root_.GRHPack.MeasureTheory _root_.MeasureTheory _root_.QuotientAddGroup _root_.Fintype _root_.Quotient _root_.Module.Quotient _root_.QuotientAddGroup.Quotient
  _root_.LinearMap.BilinForm _root_.Submodule _root_.GRHPack.Finset _root_.Finset _root_.ComplexConjugate _root_.IsZLattice
variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V} [IsFullRankLattice L] {B :
  LatticeForm L} {χ f} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] (hf : f ∈ B.thetaSpace χ)
attribute [local simp] funext_iff neg_div fieldLe mul_add Real.pi_pos pr_iff isAppellHumbert_iff
  finrank_linearMap sq conj_mul' norm_smul conj_ofNat add_smul mk_eq_add_mul_I
attribute [local simp ←] exp_add mul_sum integral_conj Real.exp_add zsmul_eq_mul' map_zsmul

scoped instance IsAppellHumbert.isFullRankLattice_dualLattice :
  IsFullRankLattice B.dualLattice := by rw [RealComplexForm.dualLattice, copy_eq,
  ← (finBasis _ L).ofZLatticeBasis_span ℝ, dualSubmodule_span_of_basis _ hp.nondegenerate]; exact {}

lemma IsPosRiemann.isDualFamily :
  IsDualFamily L.toAddSubgroup fun (a : B.dualLattice) x ↦ 𝐞 (B.riemannForm x a) := by
  use fun a ↦ ⟨by continuity, (a.2 · · |>.rec ?_)⟩, ?_, ?_, ?_, fun x h ↦ ?_,
    fun a h ↦ a.ext (hp.nondegenerate.flip.ker_eq_bot.le (eq_zero_of_exp_eq_one _ h))
  iterate 4 simp_all [riemannForm_swap (_ : B.dualLattice).1, exp_add, exp_neg]
  rw [← (finBasis ℤ L).ofZLatticeBasis_span ℝ, RealComplexForm.dualLattice, copy_eq] at *
  exact (dualSubmodule_flip_dualSubmodule_of_basis _ nondegenerate _).le (by
    simpa [↓Circle.coe_eq_one, ↓fourierChar_eq_one, riemannForm_swap x, eq_comm] using h ⟨·, ·⟩)

include hB hf
omit hp

omit hf

/-- For Appell–Humbert data (B, χ) on the lattice L, real-linear T_c analytic near c = b, and Re
B(x, T_b x) > 0 for x ≠ 0, the series ∑_{l ∈ L} exp(ξ(u + T_c l) − B(l,z) − B(l,T_c
l)/2)/χ(l) converges and is analytic in (c, ξ, u, z) at c = b. -/
lemma IsAppellHumbert.summable_and_analyticAt_tsum {P b} [FinComplexSpace P] {T : P → V →L[ℝ] V}
  (h : ∀ᶠ b in nhds b, ∀ x, AnalyticAt ℂ (T · x) b) (k : ∀ x ≠ 0, 0 < (B x (T b x)).re) p :
  let X := fun (c, (ξ : StrongDual ℂ V), u, z) l ↦ ξ (u + T c l) - B l z - B l (T c l) / 2
  let t q (l : L) := (X q l).exp / χ l
  Summable (t (b, p)) ∧ AnalyticAt ℂ (tsum <| t ·) (b, p) := by
  intro X t; borelize V; have := continuousAt_clm_apply.2 (h.self_of_nhds · |>.continuousAt)
  have ⟨c, k, G⟩ := ((isCompact_sphere (0 : ℝ × _) 1).eventually_forall_of_forall_eventually (x₀ :=
    (0, b, p)) (P := fun (c, q) (s, l) ↦ (X (q.1, (s * c) • q.2) l).re + s * c * ‖l‖ < s ^ 2)
    fun (s, x) m ↦ ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
      simp_all [X]; grind [sq_nonneg, norm_zero, sq_abs, zero_re])).curry_nhds.exists_gt
  have s := (summable_of_isBigO (ZLattice.summable_norm_rpow _ _ (sub_one_lt _)) (.comp_tendsto
    (isLittleO_exp_neg_mul_rpow_atTop one_pos _).isBigO (tendsto_norm_cocompact_atTop.comp
    (L.toAddSubgroup.tendsto_coe_cofinite_of_isDiscrete ⟨‹IsFullRankLattice _›.1⟩)))).mul_left
    (c⁻¹ ^ 2).exp
  exact (fun n ↦ ⟨s.of_norm_bounded (n.self_of_nhds · |>.2), funext (integral_count_eq_tsum <| t ·)
    ▸ analyticAt_of_eventually_differentiable (eventually_differentiableAt_integral
    (integrable_count_iff.2 s.abs) (by fun_prop) n)⟩) (G.mp ((h.prod_inl_nhds p).mono fun q _ G l ↦
    ⟨by fun_prop, by simpa [t, hB.2, X, -Prod.norm_mk, k.ne'] using
    (G (NormedSpace.normalize (c⁻¹, l)) (by aesop)).le⟩))

/-- If Re B(x,x) > 0 for x ≠ 0, the Poincaré series K(x, y) converges, is continuous, and is a
theta function of type (B, χ) in y; K(x, x) has mean χ(0)⁻¹ over V/L and is not identically
zero. -/
lemma IsAppellHumbert.poincareSeries_spec (h : ∀ x ≠ 0, 0 < (B x x).re) : (∀ x y, Summable
  (hB.poincareTerm x y)) ∧ Continuous ↿hB.poincareSeries ∧ (∀ x, hB.poincareSeries x ∈ B.thetaSpace
  χ) ∧ (quotMean L.toAddSubgroup fun x ↦ hB.poincareSeries x x) = (χ 0)⁻¹ ∧ ∃ w, hB.poincareSeries w
  w ≠ 0 := have A := summable_and_analyticAt_tsum (T := 1) (by simp [analyticAt_const]) h
  (fun k ↦ ⟨fun _ _ ↦ (A (_, _, _)).1, .of_at fun _ ↦ (A _
    ).2.continuousAt.comp (f := (I, _, _, Prod.snd ·)) (by fun_prop), fun x ↦ ⟨(.comp (f :=
              (I, _, _, ·)) · (A _).2.differentiableAt (by fun_prop)), fun m hm z ↦ (tsum_congr (by
    have := @hB.ne_zero; simp [poincareTerm, hB.3, *, field]; grind [sub_eq_riemannForm])).trans
    (((Equiv.addLeft ⟨m, hm⟩).tsum_eq _).trans tsum_mul_left)⟩, k, by contrapose! k; simp [k,
    hB.ne_zero, eq_comm]⟩) (by delta poincareSeries; convert ((isPosRiemann_of_re_pos
    h).isDualFamily.tsum_coeff_eq_quotMean (⟨_, hB.le_dualLattice ·.2⟩) (S :=
    {0}) (by simp) (A 0).1).symm <;> simp [poincareTerm, exp_sub, ← hB.sub_eq_riemannForm, field])

include hp

/-- For Appell–Humbert data with positive Riemann form, the twisted translations by the dual
lattice span the endomorphisms of the space of theta functions, whose dimension is positive
and has square the index of L in the dual lattice.

Known result: Frobenius' dimension formula and irreducibility of the theta group. -/
lemma IsAppellHumbert.finrank_sq_eq_relIndex : span ℂ (Set.range hB.thetaShiftEnd) = ⊤ ∧
  finrank ℂ (B.thetaSpace χ) ^ 2 = L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup ∧ 0 <
  finrank ℂ (B.thetaSpace χ) := let T := (I / 2) • (B ∘L .lsmul ℝ ℂ I + I • B)
  have {u v} : T u v = T v u := by
    simpa [T, Complex.ext_iff, hB.1, add_comm] using hB.1 (I • u) (I • v)
  have A : IsAppellHumbert (B + T) χ := by simp_all [riemannForm]
  have ⟨_, _, h, _, w, k⟩ :=
    A.poincareSeries_spec (by clear this A; simp_all [T, riemannForm]; grind)
  let N := (L.submoduleOf _).toAddSubgroup
  have up {n s} (hs : LinearIndependent ℂ s) : ∃ ψ : _ →ₗ[ℂ] _ ⧸ N → ℂ, (⇑ψ).Injective :=
    let P s t b x := (T b b / 2).exp * ∑ i, conj (B.thetaShift x (s i) 0) * B.thetaShift x (t i) b
    have (f : B.thetaSpace χ) : Continuous ↿(B.thetaShift · f) :=
      .mul (by fun_prop) (f.2.1.continuous.comp (by fun_prop))
    have p {s t b} : IsContPeriodic _ (P s t b) := ⟨by fun_prop, (by
      simp_all [add_comm ·, P, hB.thetaShift_add_mem, mul_mul_mul_comm _ (conj _)])⟩
    let m s t b := quotMean L.toAddSubgroup (P s t b)
    have d s t : Differentiable ℂ (m s t) := fun b ↦
      ((isAnalyticFamily_of_differentiable (.of_forall fun _ _ ↦
      ⟨((isQuotientMap_mk _).continuous_lift_prod_right (by simp [p.apply_out_mk]; fun_prop)
      ).continuousAt, by have := (t · |>.2.1); fun_prop⟩)).analyticAt_integral _).differentiableAt
    have k s t b : m t s (-b) = conj (m s t b) := (quotMean_translate p b).symm.trans (by
   simp [m, P, T, quotMean, mul_sum, thetaShift, ← exp_conj, ← mul_assoc, mul_right_comm _ (conj _),
    add_comm b]; congr! 6; simp [Complex.ext_iff, hB.1]; bound)
    have Z {s t} (h : m s t 0 = 0) b := by simpa [*] using congrArg (‖·‖) ((((d s t).comp
      differentiable_id.neg).neg.mul (d t s)).cexp.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.2 ⟨1, by simp [k, mul_nonneg]⟩) b 0)
    ⟨.pi fun q ↦ ⟨⟨(m (thetaShiftEnd q.out ∘ s) · 0), by intros; erw [← integral_add] <;> simp [m,
      quotMean, P, ↓p.integrable_out]⟩, by simp [m, P, mul_left_comm]⟩, .of_ker _
    fun t ht ↦ by ext i y; simpa using linearIndependent_iff.1 hs (conj <| t · |>.1 y) (by
      ext x; simpa [P, thetaShift, mul_mul_mul_comm] using
        hp.isDualFamily.eq_zero_of_coeff (@p t s (x - y)) (fun a _ ↦ by
      have ⟨⟨l, (h : ↑l ∈ L)⟩, e⟩ := mk_out_eq_add N a
      simpa [P, hB.thetaShift_add_mem, *, hB.thetaShift_comm _ a, A.ne_zero, thetaShift_apply B a,
        mul_left_comm
        (conj _), mul_left_comm (exp (_ * _)) (exp _)] using Z congr($ht a) (_ - a)) y) i⟩
  have := @ofFinite (_ ⧸ N) ((finiteQuotient_iff _).2 (by
    simp [ZLattice.rank ℝ, (submoduleOfEquivOfLe hB.le_dualLattice).finrank_eq]))
  have x := of_riemannForm_eq hB (by simp [riemannForm, *]) (by simp) (h w)
  have := Finite.pi_iff.1 ((@up _ ![⟨_, x⟩] (by simp; tauto)).elim .of_injective) 0
  have li := ((iSupIndep.iInf _ fun y ↦ End.eigenspaces_iSupIndep
    (.mulLeftRight _ (hB.thetaShiftEnd (-y), thetaShiftEnd y))).comp (f := fun (q : _ ⧸ N) y ↦
    B.riemannPhase q.out y.1) fun _ _ h ↦ out_equiv_out.1 (leftRel_apply.2 (hp.isDualFamily.5 _
    (by simp_all [exp_add, exp_neg])))).linearIndependent _ (v := (thetaShiftEnd ·.out)) (by
    simp [DFunLike.ext_iff, Subtype.ext_iff, thetaShift, ← mul_assoc, add_assoc]
    grind [sub_eq_riemannForm]) fun q
    h ↦ by simpa [thetaShift, k] using congr(($h ⟨_, x⟩).1 (w - q.out))
  have e := li.fintype_card_le_finrank.antisymm (by
    simpa using finrank_le_iff_exists_linearMap.2 (up (finBasis ..).linearIndependent))
  ⟨eq_top_mono (by gcongr; simp) (li.span_eq_top_of_card_eq_finrank e),
    .trans (by simp) (e ▸ card_eq_nat_card), pos_of_ne_zero (by simp [·] at e)⟩

end GRHPack
section
-- module Solutions.GRHPack.Lib.CM.Sigma.SigmaFunction
attribute [-instance] _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.adeleAlgebra _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceDiscreteUnits _root_.GRHPack.instUniformContinuousConstSMulGpPadicAlgCl _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

namespace GRHPack
open GRHPack
namespace PeriodPair end PeriodPair

/-! Part of: Sigma and theta functions of a lattice, addition and doubling formulas, uniformisation
(known result; see Lib.CM.Sigma.CurveTheta).

This file: From degree two on, theta functions have no common zero. Sigma function as odd canonical
theta function; zeros, dimension, addition formula. -/

open _root_.GRHPack.AddSubgroup _root_.AddSubgroup _root_.Complex _root_.ComplexConjugate _root_.GRHPack.IsAppellHumbert _root_.Module _root_.GRHPack.PeriodPair _root_.PeriodPair _root_.Set _root_.GRHPack.thetaSpace

variable {V : Type} [FinComplexSpace V] (L : PeriodPair) {f g : ℂ → ℂ}

open _root_.PeriodPair in
/-- The hermitian form (l, z) ↦ (π/A)·l̄·z on ℂ, A the area of the lattice of L, as a map
real-linear in l and complex-linear in z. -/
noncomputable def PeriodPair.hermitianForm :
    LatticeForm L.lattice := (.pi / L.area) • .restrictScalars ℝ (.mul ℂ ℂ) ∘L conjCLE

@[simp] lemma area_pos : 0 < L.area := by        simpa [area, Basis.det, Basis.toMatrix,
  det_succ_column_zero'] using basisOneI.isUnit_det L.basis

@[simp] lemma hermitianForm_apply l z : L.hermitianForm l z =
  Real.pi / L.area * (z * conj l) := by simp [hermitianForm, field]

end GRHPack
end

namespace GRHPack
-- module Solutions.GRHPack.Lib.Shimura.AbelianScheme.KernelRing
attribute [-instance] _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_OC _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Abelian schemes: isogenies finite flat, [m]*L = L^{m²}, Cartier, unramified torsion
(known result; see Lib.Shimura.AbelianScheme.ThetaFamily).

This file: Abelian schemes with ring action, translations, Picard pairing, parallelogram law:
definitions. Spec of algebras as schemes over a ring; full faithfulness. Kernel of a finite
homomorphism is the spectrum of a finite algebra. -/

noncomputable section

open _root_.GRHPack.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.Adjunction
  _root_.CommRingCat _root_.CategoryTheory.Over _root_.Equiv _root_.CategoryTheory.Obj _root_.CategoryTheory.AddMonObj _root_.CategoryTheory.AddGrpObj _root_.Functor _root_.GRHPack.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CategoryTheory.MonoidalCategory.Functor _root_.CategoryTheory.Over.OverMorphism _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.MorphismProperty
variable {S S' : Scheme.{0}} (b : S' ⟶ S) (O : outParam Type) [CommRing O] (A : Over S)

attribute [instance] Hom.addCommGroup

export AddMonObj (comp_add add_comp comp_nsmul nsmul_comp comp_zero)

attribute [instance] ModuleObj.homModule

variable {A B T X Y : Over S} [AddObj A] [AddObj B] {R : outParam _} [CommRing R] [ModuleObj R A]
  [ModuleObj R B] (c : R) (f : A ⟶ B)

/-- Isogenies: finite, flat and surjective homomorphisms. -/
class abbrev IsIsogeny := IsAddMonHom f, IsFinite f.left, Flat f.left, Surjective f.left

variable {f}

attribute [simp] comp_add add_comp comp_neg comp_sub sub_comp comp_nsmul
  nsmul_comp comp_zsmul zsmul_comp

instance (priority := low) instModuleObjInt : ModuleObj ℤ A := ⟨by simp⟩

@[irreducible] instance pullbackAddObj : AddObj ((pullback b).obj A) where
  add_comm := by simp [← LaxBraided.braided_assoc, ↓← Functor.map_comp, IsCommAddMonObj.add_comm]

instance instModuleObjObjOverSchemePullback : ModuleObj R ((pullback b).obj A) where
  homModule _ := AddEquiv.module _ (.symm ⟨(mapPullbackAdj b).homEquiv .., by
          delta pullbackAddObj; simp [Adjunction.homEquiv, Functor.map_add']⟩)
  comp_smul := by simp [smul_def, ← homEquiv_naturality_left, homEquiv_counit]

end

end GRHPack


