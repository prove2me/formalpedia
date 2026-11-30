-- Prove2me | Definitions.hex_b7.hex_5c.Def_GRHLeanT015
-- name    : GRHLeanT015
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T18:03:42.239255+00:00
-- url     : https://prove2.me/theorems/b75c7c0a-8e39-421f-96ba-87eb8c56d273
-- title:
--   Definitions bundle GRHLeanT015 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 93 declarations of that development: 19 definitions, 3 inductive types or structures, 7 instances and 64 theorems. The definitions and types are `GRHLean.HasGaussianIntegral`, `GRHLean.Heisenberg.IsVacuum`, `GRHLean.Heisenberg.IsVacuum.Model`, `GRHLean.Heisenberg.IsVacuum.cocycleRadical`, `GRHLean.Heisenberg.IsVacuum.heisOp`, `GRHLean.Heisenberg.IsVacuum.heisRep`, `GRHLean.Heisenberg.IsVacuum.kernelIntegral`, `GRHLean.Heisenberg.IsVacuum.modelEval`, `GRHLean.Heisenberg.IsVacuum.modelInner`, `GRHLean.Heisenberg.IsVacuum.modelSubmodule`, `GRHLean.Heisenberg.IsVacuum.toL1`, `GRHLean.Heisenberg.IsVacuum.vacElem`, `GRHLean.Heisenberg.IsVacuum.weilOp`, `GRHLean.Heisenberg.IsVacuum.weilRep`, `GRHLean.Heisenberg.OrthogonalSum`, `GRHLean.Heisenberg.OrthogonalSum.tmul`, `GRHLean.Heisenberg.Rep.integrated`, `GRHLean.Heisenberg.Rep.left`, `GRHLean.Heisenberg.Rep.right`, `GRHLean.heisDeriv`, `GRHLean.holCoord`, `GRHLean.realMeasure`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.General.Analysis.OstrowskiTaussky`, `Lib.General.Groups.ValuationPair`, `Lib.General.LinearAlgebra.AdelicRingDefs`, `Lib.General.LinearAlgebra.HaarUnique`, `Lib.General.LinearAlgebra.HuaIntegral`, `Lib.General.LinearAlgebra.SubmersionZero`, `Lib.Weil.Construction.Model`, `Lib.Weil.Construction.OrthogonalSum`, `Lib.Weil.Construction.SubmoduleNormedSpace`, `Lib.Weil.Construction.WeilOperators`.
--
--   **Imports.** It imports the bundle `GRHLeanT008` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT025`, `GRHLeanT026`, `GRHLeanT029` and `GRHLeanT031`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.FinEnum
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Norm.Transitivity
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
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_8c.hex_4a.Def_GRHLeanT008

section
-- module Solutions.GRHLean.Lib.General.Analysis.OstrowskiTaussky
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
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

variable {Y X Z : Type*} [MeasurableSpace Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] (μ : Measure Y) (F : Y → X →L[ℂ] Z)

open _root_.HasDerivAt in
lemma HasDerivAt.map_clm {f f'} {t : ℝ} (h : HasDerivAt f f' t) (L : X →L[ℂ] Z) :
    HasDerivAt (L <| f ·) (L f') t := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

open _root_.Matrix.Norms.L2Operator _root_.ComplexOrder _root_.Fintype

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Groups.ValuationPair
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInvolutiveStarFinPlace _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instStarRing𝔸f _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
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

variable {X Y} [TopologicalSpace X] [TopologicalSpace Y] {s K : Set X} {f : Y → X}

variable {E} [NormedAddCommGroup E] [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X}
  [IsFiniteMeasureOnCompacts ν] {f : X → E}

open _root_.IsCompact in
/-- A continuous function f from a Hausdorff space to a normed group is integrable on a compact
set K, for a measure ν finite on compact sets. Continuity is proved automatically by
default. -/
lemma IsCompact.integrableOn [T2Space X] (k : IsCompact K) (f : X → E)
    (c : Continuous f := by fun_prop) : IntegrableOn f K ν := c.continuousOn.integrableOn_compact k

variable {m n R S : Type*}

variable [Fintype n] [CommRing R] [CommRing S] {O : Subring R} (ε : n → ℤˣ)

variable {f : O →+* S} {k : intGL n O}

variable [StarRing R] [StarRing S] (J : Matrix n n R) (f : R →+* S)

variable {J} (g : U J) (hf : ∀ x, f (star x) = star (f x) := by simp)

namespace U

lemma gram_invariant {a b} (A : Matrix n a R) (B : Matrix n b R) : (g.1.1 * A)ᴴ * J * (g.1.1 * B) =
  Aᴴ * J * B := by simp [Matrix.mul_assoc, ← form_mul_inv_eq]

lemma form_mulVec_mulVec x y : star (g *ᵥ x) ⬝ᵥ J *ᵥ g *ᵥ y = star x ⬝ᵥ J *ᵥ y := by
  simp [star_mulVec, ↓dotProduct_mulVec, mem_U.1]

end U

variable [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R] (J : Matrix n n R)

variable {J} [T2Space R]

variable {A} [Fintype m] [AddGroup A] [TopologicalSpace A] [MeasureSpace A]
  [(@volume A _).IsAddHaarMeasure] [SigmaFinite (@volume A _)] [MeasurableAdd A]

open _root_.ComplexConjugate
variable (W) [AddCommGroup W] [TopologicalSpace W]

namespace Heisenberg

variable {W} [MeasurableSpace W] (H) (μ : outParam (Measure W)) (e : outParam (W → ℂ))

/-- The function e: W → ℂ is a vacuum for β and μ: continuous, integrable, even, real-valued,
e(0) = 1, and ∫ e(z)e(x−y−z)β(z,y)β(z+y,x) dμ(z) = e(y)e(x). -/
class IsVacuum where
  cont : Continuous e
  apply_zero : e 0 = 1
  apply_neg x : e (-x) = e x
  conj_apply x : conj (e x) = e x
  twisted_conv y x : ∫ z, e z * (β H z y * (β H (z + y) x * e (x - (z + y)))) ∂μ = e y * e x
  integrable : Integrable e μ

end Heisenberg

attribute [local simp] add_mul mul_add smul_smul mul_sub sub_mul

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.LinearAlgebra.AdelicRingDefs
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of commutative and general algebra (textbook or folklore).

Set-up used by: Gauss sums of a character of the determinant over matrix rings.

This file: Generalised inverses, factorisation through a column space, ye + bx = 1 over a field.
Linear duality: vectors agreeing under all annihilating functionals agree modulo two subspaces.
Integral vectors and matrices over a subring, generalised index, lattices, congruence levels. -/

open _root_.GRHLean.Matrix _root_.Matrix _root_.Pi _root_.Submodule

variable {k l m n} [Field k] [Fintype l] [Fintype m] [Fintype n] {x : Matrix m n k}

lemma exists_generalized_inverse {M N} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  (f : M →ₗ[k]
  N) : ∃ s : N →ₗ[k] M, ∀ x, f (s (f x)) = f x := (f.rangeRestrict.exists_rightInverse_of_surjective
  (by simp)).rec fun g h ↦ g.exists_extend.imp fun | _, rfl => (congr($h ⟨_, ·, rfl⟩))

variable {A} [CommRing A] {R : Subring A} {l : _} {m n : Type*} {M N : Matrix m n A}
  (R' : Subring A) {g : Aˣ}

attribute [local simp] IsIntMatrix mulVec_eq_sum Matrix.mul_apply mul_mem intVectors sum_mem

lemma IsIntMatrix.mulVec [Fintype n] {v} : IsIntMatrix R M → v ∈ intVectors R n →
  M *ᵥ v ∈ intVectors R m := by aesop

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.LinearAlgebra.HaarUnique
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableFinPlace _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInvolutiveStarFinPlace _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasurableSpace𝔸f _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instProperSpaceLocField _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instStarRing𝔸f _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of real and complex analysis (textbook or folklore).

This file: Complex Gaussian integral for matrices of positive real part; linear change of variables.
Determinant is monotone in the semidefinite order; matrix Bessel inequality for contractions.
Reindexing, currying and flipping product measures preserve measure. Haar measures giving one
function integral one are equal. -/

open _root_.CStarAlgebra _root_.Complex _root_.ComplexOrder _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.Matrix _root_.Matrix _root_.MatrixOrder _root_.MeasureTheory _root_.PiLp

variable {ι} [Fintype ι] (x : ι → ℂ) {A P Q : Matrix ι ι ℂ} {Y α} {n : ι → _} [Fintype Y]
  [∀ i, Fintype (n i)] [MeasureSpace α] [SigmaFinite (@volume α _)]

omit [Fintype ι] in
open _root_.Matrix _root_.Matrix.PosDef in
lemma Matrix.PosDef.isAccretive (h : A.PosDef) : A.IsAccretive := h.add h.conjTranspose

/-- Lebesgue measure on ℂ^ι divided by π to the power of the number of coordinates. -/
noncomputable def realMeasure ι [Fintype ι] : Measure (ι → ℂ) :=
  NNReal.pi⁻¹ ^ Fintype.card ι • volume

instance instIsAddHaarMeasureForallComplexRealMeasure : (realMeasure ι).IsAddHaarMeasure := .nnreal_smul _ (by simp [NNReal.pi_ne_zero])

lemma map_mulVec_haar {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure] {u} (h : det u ≠ 0) : μ.map (u *ᵥ
  ·) = (ENNReal.ofReal (‖u.det‖ ^ 2))⁻¹ • μ := by erw [μ.map_linearMap_addHaar_eq_smul_addHaar (f :=
  u.toLin')] <;> simp [LinearMap.det_restrictScalars, Algebra.norm_complex_eq, normSq_eq_norm_sq, h]

lemma star_dot_self_eq_sum : star x ⬝ᵥ x = ∑ i, ‖x i‖ ^ 2 := by simp [dotProduct, conj_mul']

lemma star_dot_self_eq_norm_sq :
    star x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := mod_cast by simp [star_dot_self_eq_sum, norm_sq_eq_of_L2]

lemma norm_sq_le_re_star_dot : ‖x‖ ^ 2 ≤ (star x ⬝ᵥ x).re := by
  grw [(antilipschitzWith_toLp 2 _).le_mul_norm] <;> simp [star_dot_self_eq_norm_sq, sq]

/-- For a bijection e from the disjoint union of finite sets n_i onto Y, the regrouping map α^Y
→ ∏_i α^(n_i), x ↦ (x(e(i,j)))_{i,j}, preserves the product volume measures. -/
lemma measurePreserving_sigma (e : Sigma n ≃ Y) : MeasurePreserving fun (x : _ → α) i j ↦ x
    (e ⟨i, j⟩) := .comp (.symm (.symm (.piCurry fun _ _ ↦ α)) ⟨by fun_prop, .symm
    (Measure.pi_eq (by simp [MeasurableEquiv.map_apply, ↓Fintype.prod_sigma, ← volume_pi_pi,
  Set.pi, Sigma.forall, Sigma.uncurry]))⟩) (volume_preserving_arrowCongr' e.symm (.refl _) (.id _))

lemma measurePreserving_curry :
    MeasurePreserving (MeasurableEquiv.curry ι Y α) := measurePreserving_sigma (.sigmaEquivProd ..)

/-- Two Haar measures μ, ν on a second countable locally compact additive group are equal if
some real function f has integral 1 for both. -/
lemma addHaar_eq_of_integral_eq_one {G} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ ν : Measure G} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] {f : G → ℝ} : integral ν f = 1 →
    integral μ f = 1 → μ = ν := μ.isAddLeftInvariant_eq_smul ν ▸ by simp_intro .. [NNReal.smul_def]

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.LinearAlgebra.HuaIntegral
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousStar𝔸f _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInvolutiveStarFinPlace _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instMeasurableSpace𝔸f _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instStarRing𝔸f _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

Known result: the Ostrowski-Taussky inequality and an upper bound for Hua's determinant integral.
Here the determinant of a complex matrix is bounded below through any positive semidefinite matrix
under twice its hermitian part. Hua's integral is given only as an upper bound, with an affine
change of the rows, in place of the exact value. Source: Ostrowski and Taussky, 1951; Hua, Harmonic
Analysis in the Classical Domains, 1963.

This file: Real Heisenberg bicharacter, Gaussian vacuum, creation and annihilation operators, Lie
algebra action. Euclidean volume normalised by Gaussian integral one; products and powers. Principal
minors: norm bound, multiplicativity, Jacobi's complementary minor theorem. Upper bound for Hua's
determinant integral; beta-type integrals. -/

noncomputable section

open _root_.GRHLean.Matrix _root_.Matrix _root_.Complex _root_.MvPolynomial _root_.MeasureTheory _root_.Real _root_.GaussianFourier _root_.GRHLean.Finset _root_.Finset _root_.Fintype
variable {ι : Type*} [Fintype ι] (ε : ι → ℤˣ) (x : ι → ℂ) (a b : ι)

/-- For signs ε and x in ℂ^ι, the vector whose i-th coordinate is the conjugate of xᵢ if εᵢ = 1
and xᵢ otherwise. -/
def holCoord := (1 + (posProj ε).mulVecBilin ℝ ℝ * ((starL' ℝ).1.1 - 1)).toContinuousLinearMap

lemma holCoord_eq : holCoord ε x = fun i ↦
  ite (ε i = 1) (star x i) (x i) := by aesop (add simp [holCoord, posProj])

/-- With ζ = `holCoord` ε, for x in ℂ^ι the operator Σᵢ (conj(ζᵢ(x))·Xᵢ − ζᵢ(x)·∂/∂Xᵢ) on complex
polynomials. -/
def heisDeriv := ∑ i, (x i • raiseOp ε i - star (x i * ε i) • lowerOp ε i)

variable {V W} [MeasureSpace.{0} V] [MeasureSpace W] {q q'} {a b ι : _} [Fintype ι] [SigmaFinite
  (@volume V _)] [SFinite (@volume W _)]

/-- The volume on V is Gaussian-normalised for the real function q with exponent a: ∫ exp(−t
q(x)) dx = (π/t)^a for all t > 0. -/
class HasGaussianIntegral (a : outParam ℝ) (q : outParam (V → ℝ)) where
  integral_exp_eq {t} : 0 < t → ∫ x, Real.exp (-t * q x) = (π / t) ^ a

variable [h : @HasGaussianIntegral V _ a q]

instance HasGaussianIntegral.pi : HasGaussianIntegral (a * card ι) fun x : ι → V ↦ ∑ i, q (x i) :=
  ⟨(by simp (disch :=
  bound) [rpow_mul, ← h.1 ·, ← integral_fintype_prod_volume_eq_pow, ← Real.exp_sum, mul_sum])⟩

open _root_.CStarAlgebra _root_.ComplexConjugate _root_.ComplexOrder _root_.MatrixOrder _root_.Matrix.Norms.L2Operator _root_.Function

attribute [local aesop 1%] congr

attribute [local simp] Fintype.sum_eq_zero toSquareBlockProp

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.LinearAlgebra.SubmersionZero
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNormedSpaceComplexSubmoduleElem _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

General lemmas of real and complex analysis (textbook or folklore).

This file: Separating forms separate U ⊗ V; ultrametric bound on Mx; vanishing via submersion. -/

/-- Let G be entire on a complex Banach space F, and f: E → F strictly differentiable at a with
surjective derivative. If G∘f vanishes near a, then G = 0. -/
lemma eq_zero_of_submersion {E F} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {G f} {f' : E →L[ℂ] F} {a}
    (hG : AnalyticOnNhd ℂ G .univ) (hf : HasStrictFDerivAt f f' a) (h : f'.range = ⊤)
    (h0 : ∀ᶠ x in nhds a, G (f x) = (0 : ℂ)) y : G y = 0 :=
  congr($(hG.eq_of_eventuallyEq analyticOnNhd_const ((hf.map_nhds_eq_of_surj h).ge h0)) y)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.Construction.SubmoduleNormedSpace
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Elementary identities for the Heisenberg bicharacter and the vacuum function. Heisenberg
representation twisted by a group element preserving the cocycle. Shortcut instance: a complex
subspace of a normed space is normed. -/

attribute [simp] Heisenberg.norm_eq_one Heisenberg.self_eq_one Heisenberg.Rep.norm_map
  Heisenberg.Rep.mul Heisenberg.MultiplierAction.Δ_one Heisenberg.MultiplierAction.Δ_inv

attribute [fun_prop] Heisenberg.cont Heisenberg.Rep.cont

variable {W} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} {X} [NormedAddCommGroup X]
  [NormedSpace ℂ X] (R : H.Rep X) (x y w) {_ : MeasurableSpace W} {μ e}

namespace Heisenberg

lemma IsVacuum.integral_norm_sq_eq_one (he :
  H.IsVacuum μ e) : ∫ x, ‖e x‖ ^ 2 ∂μ = 1 := by simpa [he.2, he.3, he.4,
  ← Complex.ofReal_inj, ← integral_complex_ofReal, ← Complex.mul_conj'] using he.5 0 0

lemma IsVacuum.norm_le_one (he : H.IsVacuum μ e) : ‖e x‖ ≤ 1 := by simpa [he.3, ← sq,
  he.integral_norm_sq_eq_one] using (he.5 x x ▸ MeasureTheory.norm_integral_le_integral_norm _ :)

end Heisenberg

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.Construction.Model
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCharZeroLocField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableFinPlace _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instStarRing𝔸f _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: L¹ (Feichtinger) space of vacuum coefficients, Heisenberg representation, reproducing
formula, Schur's lemma. -/

noncomputable section

open _root_.MeasureTheory _root_.ComplexConjugate _root_.Subtype _root_.GRHLean.LinearMap _root_.LinearMap _root_.DFunLike

namespace Heisenberg

variable {W : Type _} [AddCommGroup W] [TopologicalSpace W] (H : Heisenberg W) [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] {μ : Measure W}
  [μ.IsAddHaarMeasure] {e : W → ℂ} [he : IsVacuum H μ e] {X : Type _} [NormedAddCommGroup X]
  [NormedSpace ℂ X] {Y : Type _} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
attribute [local simp] mul_le_of_le_one_right norm_smul mul_le_mul add_left add_right integral_add
  norm_integral_le_of_norm_le Integrable.norm smul_smul

omit [μ.IsAddHaarMeasure] in
lemma IsVacuum.integrable_mul_kernel x {f} : Integrable f μ → Integrable (fun y ↦
  f y * (H.β y x * e (x - y))) μ := (·.mono (he.rec (by fun_prop)) (by simp [he.norm_le_one]))

/-- The complex subspace of integrable functions v on W satisfying the reproducing identity v(x)
= ∫ v(y) β(y,x) e(x−y) dμ(y) for every x. -/
def IsVacuum.modelSubmodule : Submodule ℂ (W → ℂ) := by
  use! {v | Integrable v μ ∧ ∀ x, ∫ y, v y * (H.β y x * e (x - y)) ∂μ = v x} <;> simp_all
    [add_mul, integrable_mul_kernel, mul_assoc, Integrable.smul]

/-- The space of integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y), as a type; it carries the
L¹ norm. -/
def IsVacuum.Model := ↥he.modelSubmodule

deriving instance AddCommGroup, Module ℂ for (he.Model)

instance instCoeFunModelForallComplex : CoeFun he.Model fun _ ↦ W → ℂ := ⟨val⟩

/-- The complex-linear map sending a function in the reproducing space to its class in L¹(W, μ). -/
def IsVacuum.toL1 : he.Model →ₗ[ℂ] W →₁[μ] ℂ := by use! (·.2.1.toL1) <;> tauto

instance instNormedAddCommGroupModel : NormedAddCommGroup he.Model := .induced _ _ he.toL1 fun v w h ↦ Subtype.ext (funext
  (v.2.2 · ▸ w.2.2 _ ▸ integral_congr_ae (.mul_right (by simp_all [IsVacuum.toL1, coe]))))

instance instNormedSpaceComplexModel : NormedSpace ℂ he.Model := .induced ..

namespace IsVacuum

variable {H} (x : W) (v w : Model H)

section

omit [μ.IsAddHaarMeasure]

@[simp] lemma add_apply : (v + w) x = v x + w x := rfl

@[simp] lemma smul_apply c : (c • v) x = c * v x := rfl

@[simp] lemma zero_apply : (0 : Model H) x = 0 := rfl

@[ext] lemma ext {v w : Model H} : (∀ x, v x = w x) → v = w := Subtype.ext ∘ funext

lemma norm_eq : ‖v‖ = ∫ x, ‖v x‖ ∂μ := L1.norm_of_fun_eq_integral_norm v.2.1

end

omit [μ.IsAddHaarMeasure] in
@[local simp] lemma norm_apply_le : ‖v x‖ ≤ ‖v‖ :=
  v.2.2 x ▸ by simp [norm_eq, v.2.1, he.norm_le_one]

section

omit [μ.IsAddHaarMeasure]

@[fun_prop] lemma continuous : Continuous v := v.2.elim (continuous_of_dominated (he.rec
  (by fun_prop)) (by simp [he.norm_le_one]) ·.norm (.of_forall (he.rec (by fun_prop))) |>.congr)

/-- The Heisenberg representation on the reproducing space of the vacuum e, in which y in W acts
by the L¹ isometry sending v to x ↦ β(y,x)v(x−y). -/
def heisRep : H.Rep (Model H) :=
  let ρ y : _ →ₗᵢ[ℂ] _ := by
    use! fun v ↦ ⟨fun x ↦ H.β y x * v (x - y), (v.2.1.comp_sub_right y).mono
      (by fun_prop) (by simp), fun x ↦ (integral_add_right_eq_self _ y).symm.trans (by
      simp [↓← v.2.2 (x - _), ← integral_const_mul, sub_eq_add_neg]; ac_nf)⟩
    iterate 2 solve_by_elim [ext, mul_add, mul_left_comm]
    simp [↓norm_eq, coe, integral_sub_right_eq_self fun _ ↦ ‖_‖]
  ⟨(ρ · |>.toContinuousLinearMap), by
    simp [↓he.ext_iff, ↓smul_apply, ρ, coe, sub_eq_add_neg]; grind,
    (ρ · |>.2), continuous_prod_of_continuous_lipschitzWith' _ _ (ρ · |>.lipschitz) fun v ↦
    have h (w : Model H) := w.2.1.norm
    .of_at fun a ↦ tendsto_iff_norm_sub_tendsto_zero.2 (by
      simpa [norm_map, integral_sub, h, ← norm_eq, neg_add_eq_sub] using ((continuous_of_dominated
      (fun t ↦ ((h (ρ t v)).sub (h (-ρ a v + ρ t v))).1) (by simp [(abs_norm_sub_norm_le ..).trans])
      (h (-ρ a v)) (.of_forall (by simp [↓add_apply, ρ, coe]; fun_prop))).tendsto a).const_sub ‖v‖)⟩

/-- For x in W, the Heisenberg operator on the reproducing space of the vacuum: it sends v to
the function z ↦ β(x,z) v(z−x). -/
abbrev heisOp : Model H →L[ℂ] Model H := heisRep.ρ x

/-- The function e itself, viewed as an element of the reproducing space it defines. -/
def vacElem : Model H := ⟨e, he.6, by simpa [he.2] using he.5 0⟩

def modelEval : Model H →L[ℂ] ℂ := mkContinuous (by use! (· x) <;> simp) 1 (by simp [coe])

/-- For σ an isometric ring endomorphism of ℂ and strongly continuous linear contractions K(y):
X → Y, the bounded σ-semilinear map v ↦ (x ↦ ∫ σ(v(y)) K(y)x dμ(y)) on the reproducing
space. -/
def kernelIntegral (σ : ℂ →+* ℂ) [RingHomIsometric σ] (K : W → X →L[ℂ] Y) (hK : ∀ x,
  Continuous (K · x)) (hC : ∀ y x, ‖K y x‖ ≤ ‖x‖) : Model H →SL[σ] X →L[ℂ] Y :=
  have hi (v : Model H) x := (v.2.1.smul_const x).mono ((σ.isometry.continuous.comp'
    (continuous v)).fun_smul (hK x)).aestronglyMeasurable (by simp_all)
  mkContinuous₂ (by apply mk₂'ₛₗ _ _ fun v x ↦ ∫ y, σ (v y) • K y x ∂μ <;>
    simp_all [add_smul, ← integral_smul, mul_comm]) 1
    (id fun v ↦ by simp_all [norm_eq, ← integral_mul_const, v.2.1.norm.mul_const])

/-- The bounded sesquilinear form on the reproducing space sending (v, w) to ∫ conj(v) w dμ,
conjugate-linear in the first argument. -/
def modelInner : Model H →L⋆[ℂ] Model H →L[ℂ] ℂ :=
  kernelIntegral _ modelEval continuous norm_apply_le

@[simp] lemma valueAt_apply : modelEval x v = v x := rfl

@[simp] lemma vacElem_apply : he.vacElem x = e x := rfl

end

@[simp] lemma heisOp_apply y : heisOp y v x = H.β y x * v (x - y) := rfl

attribute [irreducible] heisRep

omit [μ.IsAddHaarMeasure] in
lemma integrable_norm_sq : Integrable (‖v ·‖ ^ 2) μ :=
  (v.2.1.smul ‖v‖).mono (by fun_prop) (by simp [sq])

omit [μ.IsAddHaarMeasure] in
@[local simp] lemma modelInner_apply : modelInner v w = ∫ x, conj (v x) * w x ∂μ := rfl

omit [μ.IsAddHaarMeasure] in
lemma conj_modelInner : conj (modelInner v w) =
  modelInner w v := by simp [← integral_conj, mul_comm]

lemma modelInner_heisOp : modelInner (heisOp x v) (heisOp x w) = modelInner v w := by
  simp [mul_mul_mul_comm, ← integral_sub_right_eq_self (_ * w ·) x]

/-- Reproducing property: for v in the reproducing space of a vacuum e and x in W, the inner
product ⟨ρ(x)vac, v⟩ equals v(x). -/
@[simp] lemma modelInner_heisOp_vacElem : modelInner (heisOp x vacElem) v = v x :=
  v.2.2 x ▸ by simp [he.4, ← he.3 (_ - x), mul_comm]

omit [μ.IsAddHaarMeasure] in
lemma modelInner_self : modelInner v v = ∫ x, ‖v x‖ ^ 2 ∂μ := by simp [RCLike.conj_mul]; norm_cast

omit [μ.IsAddHaarMeasure] in
lemma eq_zero_of_modelInner_self {v} (h : he.modelInner v v = 0) : v = 0 :=
  norm_eq_zero.1 (by simp_all [↓modelInner_self, norm_eq, integral_eq_zero_iff_of_nonneg, Pi.le_def,
  integrable_norm_sq, v.2.1, Filter.EventuallyEq])

end IsVacuum

instance instCompleteSpaceModel : CompleteSpace he.Model := NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u
  h ↦ have hv := (Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.2 h)).trans ((ae_all_iff.2
    (u · |>.2.1.coeFn_toL1)).mono fun _ ↦ tsum_congr)
  have hi := .congr (by fun_prop) hv; ⟨⟨_, hi, by simp (maxDischargeDepth := 4) [← tsum_mul_right,
    (u _).2.symm, ← integral_tsum_of_summable_integral_norm, he.integrable_mul_kernel,
    h.of_norm_bounded,
    he.norm_eq, -Real.norm_eq_abs, he.norm_le_one]⟩, ((Topology.IsInducing.hasSum_iff ⟨rfl⟩
    ..).1 (Lp.ext (hv.trans hi.coeFn_toL1.symm) ▸ (Summable.of_norm ‹_›).hasSum)).tendsto_sum_nat⟩

variable {H} [CompleteSpace X] (R : H.Rep X) (T : X →L[ℂ] Y) (x : W)
  (v : Heisenberg.IsVacuum.Model H) (w : Heisenberg.IsVacuum.Model H) (f : X) [CompleteSpace Y]

/-- For a Heisenberg representation R on a Banach space X, the bounded bilinear map (v, f) ↦ ∫
v(y) R(y)f dμ(y), v in the reproducing space, f in X. -/
def Rep.integrated := he.kernelIntegral (.id _) R.ρ (by fun_prop) (by simp)

omit [μ.IsAddHaarMeasure] [CompleteSpace X] in
lemma Rep.integrated_apply : R.integrated v f = ∫ y, v y • R.ρ y f ∂μ := rfl

omit [μ.IsAddHaarMeasure] in
lemma Rep.map_integrated_eq_integral : T (R.integrated v f) = ∫ y, v y • T (R.ρ y f) ∂μ := by
  erw [← T.integral_comp_comm (v.2.1.smul_bdd ‖f‖ (by fun_prop) _)] <;> simp

@[simp] lemma Rep.integrated_heisOp : R.integrated (he.heisOp x v) f = R.ρ x (R.integrated v f) :=
  (integral_add_left_eq_self _ x).symm.trans (by simp [map_integrated_eq_integral, mul_comm])

omit [μ.IsAddHaarMeasure] in
lemma Rep.map_integrated {R' : H.Rep Y} (hT : ∀ y f, T (R.ρ y f) = R'.ρ y (T f)) : T (R.integrated v
  f) = R'.integrated v (T f) := by grind [map_integrated_eq_integral, integrated_apply]

namespace IsVacuum

omit [μ.IsAddHaarMeasure] in
lemma integrated_apply_eq_integral (R : H.Rep (Model H)) : R.integrated v w x = ∫ y,
  v y * R.ρ y w x ∂μ := R.map_integrated_eq_integral (modelEval x) ..

lemma integrated_vacElem : he.heisRep.integrated v vacElem = v :=
  ext (by simp [integrated_apply_eq_integral, v.2.2])

/-- For a bounded linear map T from the reproducing space to a complex Banach space and any v in
that space, Tv = ∫ v(y) T(ρ(y)vac) dμ(y). -/
lemma map_eq_integral (T : Model H →L[ℂ] Y) : T v = ∫ y, v y •
  T (heisOp y vacElem) ∂μ := by rw [← Rep.map_integrated_eq_integral, integrated_vacElem]

/-- Two bounded linear maps from the reproducing space to a complex Banach space that agree on
all translates ρ(y)vac, y in W, are equal. -/
lemma hom_ext {L L' : Model H →L[ℂ] Y} (h : ∀ y, L (heisOp y vacElem) = L' (heisOp y vacElem)) : L =
  L' := by grind +extAll [map_eq_integral]

/-- For v, w in the reproducing space of a vacuum e, with its Heisenberg representation ϱ, one
has v ⊗ w = ∫ v(y) ϱ(y)w dμ(y) = w(0)·v. -/
@[simp] lemma integrated_eq_smul : he.heisRep.integrated v w =
  w 0 • v := congr($(hom_ext (L' := .smulRightL ℂ _ _ (modelEval 0)) fun _ ↦ hom_ext fun _ ↦
  ext (by simp [integrated_apply_eq_integral, he.3, he.5, -add_left, field])) v w)

end IsVacuum
end Heisenberg
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.Construction.WeilOperators
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instStarRing𝔸f _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Abstract Weil operators on vacuum coefficients: cocycle, unitarity, intertwining of
Heisenberg action, continuity. -/

noncomputable section

namespace Heisenberg.IsVacuum

open _root_.MeasureTheory _root_.GRHLean.Heisenberg.Rep _root_.ContinuousLinearMap
variable {W : Type _} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] {μ : Measure W}
  [μ.IsAddHaarMeasure] {e : W → ℂ} [he : IsVacuum H μ e] {G : Type _} [Group G] [TopologicalSpace G]
  [DistribMulAction G W] [ContinuousSMul G W] {c : G → G → ℂ} (B : H.MultiplierAction μ e G c)
  (A : H.MultiplierAction μ e G) (g : G) (h : G) (k : G) (x) (v : Heisenberg.IsVacuum.Model H)
  (w : Heisenberg.IsVacuum.Model H)

/-- For an action B with any cocycle c and multiplier Δ, and g in G, the bounded operator v ↦
Δ(g) ∫ v(y) ρ(gy)vac dμ(y) on the reproducing space. -/
def weilOp := B.Δ g • (heisRep.moveBy B g).integrated.flip vacElem

lemma integrated_moveBy_integrated : (heisRep.moveBy B g).integrated
  ((heisRep.moveBy B k).integrated w v) x = (heisRep.moveBy B (g * k)).integrated w ((heisRep.moveBy
  B g).integrated v x) := by rw [← flip_apply, map_integrated]; rfl; simp [mul_smul]

lemma map_integrated_moveBy (T : _ →L[ℂ] ℂ) : T ((heisRep.moveBy B g).integrated w v) = ∫ y,
  w (g⁻¹ • y) * T (heisOp y v) ∂μ
  := .trans (by simp [map_integrated_eq_integral]) ((B.2 g).integral_comp' (f := .smul g) _)

lemma weilOp_triple : weilOp B (g * h)⁻¹ * weilOp B g * weilOp B h =
  c g h • 1 := have := (map_integrated_moveBy B (T := modelEval ·))
  hom_ext (by simp_all [← B.7, weilOp, integrated_moveBy_integrated, mul_assoc, smul_smul,
    ← neg_add', he.3, -neg_add_rev, mul_left_comm])

omit [μ.IsAddHaarMeasure] in
lemma norm_integrated_flip_le (R : H.Rep (Model H)) : ‖R.integrated.flip v‖ ≤ ‖v‖ := by
  grw [le_opNorm, opNorm_flip, integrated, kernelIntegral, LinearMap.mkContinuous₂_norm_le] <;> simp

@[simp] lemma modelInner_vacElem : he.modelInner vacElem v =
  v 0 := by simp [← modelInner_heisOp_vacElem]

lemma weilOp_one : weilOp B 1 = 1 := hom_ext (by simp [weilOp, he.2])

/-- Cocycle relation for the Weil operators ω attached to a vacuum e and an action with cocycle
c: if c(g,1) = 1 for all g, then ω(g)ω(h) = c(g,h)·ω(gh). -/
lemma weilOp_mul (h1 : ∀ g, c g 1 = 1) h : weilOp B g * weilOp B h = c g h • weilOp B (g * h) := by
  grind [weilOp_triple B (g * h)⁻¹ 1, weilOp_triple, weilOp_one, =_ mul_smul_one, one_smul, inv_inv]

@[simp] lemma modelInner_weilOp (h1 : c g 1 = 1) : modelInner (weilOp B g v) (weilOp B g w) =
  modelInner v w := by
  convert congr(modelInner ($(weilOp_triple B g 1) v) w) using 1 <;> simp_all [weilOp_one,
    ← conj_modelInner w]
  set u := weilOp B g v; simp [weilOp, map_integrated_moveBy _ g, map_integrated_eq_integral,
    conj_modelInner, ← integral_conj, ← conj_modelInner _ u, mul_comm]

/-- For an action with cocycle c satisfying c(g,1)=1 for all g, the subgroup of those s in G
with c(g,s)=1 for every g. -/
def cocycleRadical (h1 : ∀ g, c g 1 = 1) : Subgroup G := by
  have H g h k := congr(modelInner (weilOp B (g * h * k) vacElem)
    ($(mul_assoc (weilOp B g) (weilOp B h) (weilOp B k)) vacElem))
  simp_all [weilOp_mul, he.2]; use! {s | ∀ g, c g s = 1}, ?_, h1 <;> grind [inv_mul_cancel]

/-- The Weil representation: for an action A with trivial cocycle, the homomorphism from G to
bounded operators sending g to v ↦ Δ(g) ∫ v(y) ρ(gy)vac dμ(y). -/
def weilRep := MonoidHom.mk ⟨_, weilOp_one A⟩ (by simp [weilOp_mul])

lemma modelInner_weilRep : modelInner (weilRep A g v) (weilRep A g w) =
  modelInner v w := by simp [weilRep]

attribute [simp] weilOp modelInner_weilRep

lemma weilRep_heisOp : weilRep A g (heisOp x v) =
  heisOp (g • x) (weilRep A g v) := by simp [weilRep]

lemma conj_delta_mul_weilRep_vacElem : starRingEnd _ (A.Δ g) * weilRep A g vacElem 0 = 1 := by
  simpa [integrated_moveBy_integrated, he.2] using! congr($(weilOp_triple A 1 g⁻¹) vacElem 0)

@[fun_prop] lemma continuous_weilRep [FirstCountableTopology G] : Continuous ↿(weilRep A · ·) := by
  refine A.4.fst'.smul (continuous_prod_of_continuous_lipschitzWith' _ _ (lipschitzWith_of_opNorm_le
    <| norm_integrated_flip_le _ <| moveBy _ A ·) fun v ↦ continuous_of_dominated ?_ ?_
    (v.2.1.smul_const he.vacElem).norm (.of_forall ?_)) <;> simp [norm_smul] <;> fun_prop

attribute [irreducible] weilRep
end Heisenberg.IsVacuum
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Weil.Construction.OrthogonalSum
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instMeasurableSpace𝔸f _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Adelic Weil representation of a unitary group and the invariant theta functional (known
result; see Lib.Weil.DualPair.PairSplitting).

This file: Tensor products of Heisenberg vacuum models; Wiener amalgam bound for coefficients. -/

namespace Heisenberg

open _root_.MeasureTheory _root_.GRHLean.Heisenberg.Rep _root_.GRHLean.Heisenberg.IsVacuum _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Set _root_.GRHLean.Heisenberg.MultiplierAction
variable {W : Type _} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  {μ : Measure W} [μ.IsAddHaarMeasure] {e : W → ℂ} {W₁ : Type _} [AddCommGroup W₁]
  [TopologicalSpace W₁] {H₁ : Heisenberg W₁} [MeasurableSpace W₁] [IsTopologicalAddGroup W₁]
  [BorelSpace W₁] [SecondCountableTopology W₁] [LocallyCompactSpace W₁] {μ₁ : Measure W₁}
  [μ₁.IsAddHaarMeasure] {e₁ : W₁ → ℂ} {W₂ : Type _} [AddCommGroup W₂] [TopologicalSpace W₂]
  {H₂ : Heisenberg W₂} [MeasurableSpace W₂] [IsTopologicalAddGroup W₂] [BorelSpace W₂]
  [SecondCountableTopology W₂] [LocallyCompactSpace W₂] {μ₂ : Measure W₂} [μ₂.IsAddHaarMeasure]
  {e₂ : W₂ → ℂ} {X : Type _} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- An isomorphism φ: W₁ × W₂ → W of topological groups under which the bicharacter of H and the
function e are the products of those of the factors (β₁β₂, e₁e₂). -/
structure OrthogonalSum H H₁ H₂ (e : W → ℂ) [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂] where
  equiv : W₁ × W₂ ≃ₜ+ W
  beta_equiv x y : β H (equiv x) (equiv y) = β H₁ x.1 y.1 * β H₂ x.2 y.2
  vac_equiv x : e (equiv x) = e₁ x.1 * e₂ x.2

variable (R : Rep H X) [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂] (S : H.OrthogonalSum H₁ H₂ e)
  [he : H.IsVacuum μ e] (v : Heisenberg.IsVacuum.Model H₁) (w : Heisenberg.IsVacuum.Model H₂)
  (x : W) (f : X)
attribute [local simp] IsVacuum.ext_iff OrthogonalSum.beta_equiv weilRep
  integrated_apply_eq_integral

attribute [local simp ←] integral_smul map_add map_sub integral_prod_mul

/-- From a Heisenberg representation R of H and a decomposition φ, the representation of H₁ on
the same space sending x to R(φ(x,0)). -/
@[local simp] def Rep.left : H₁.Rep X := ⟨(R.ρ <| S.equiv ⟨·, 0⟩), by simp, by simp, by fun_prop⟩

/-- From a Heisenberg representation R of H and a decomposition φ, the representation of H₂ on
the same space sending x to R(φ(0,x)). -/
@[local simp] def Rep.right : H₂.Rep X := ⟨(R.ρ <| S.equiv ⟨0, ·⟩), by simp, by simp, by fun_prop⟩

/-- The bounded bilinear map between reproducing spaces sending (v₁, v₂) to ∫ v₁(x) ϱ(φ(x,0)) (∫
v₂(y) ϱ(φ(0,y))vac dy) dx, ϱ the Heisenberg representation of the sum. -/
noncomputable def OrthogonalSum.tmul : Model H₁ →L[ℂ] Model H₂ →L[ℂ] Model H :=
  ((heisRep.left S).integrated.flip ∘L (heisRep.right S).integrated.flip vacElem).flip

lemma OrthogonalSum.isVacuum : H.IsVacuum ((μ₁.prod μ₂).map S.equiv) e := by
  unhygienic cases_type* IsVacuum OrthogonalSum; cases (equiv.eq_comp_symm ..).2 (funext ‹_›)
  use (by fun_prop) <;> simp (disch := fun_prop) [*, equiv.surjective.forall, integral_map,
    integrable_map_measure, Function.comp_def, Integrable.mul_prod]
  simp [← twisted_conv, ← twisted_conv_1, mul_mul_mul_comm]

lemma OrthogonalSum.measurePreserving_equiv [LocallyCompactSpace W] :
    MeasurePreserving S.equiv (μ₁.prod μ₂) μ :=
  ⟨by fun_prop,
  addHaar_eq_of_integral_eq_one he.integral_norm_sq_eq_one S.isVacuum.integral_norm_sq_eq_one⟩

omit [CompleteSpace X] in
lemma OrthogonalSum.integral_eq_integral_prod [LocallyCompactSpace W]
    (f : W → X) : ∫ x, f x ∂μ = ∫ x, f
  (S.equiv x) ∂μ₁.prod μ₂ := S.measurePreserving_equiv.2 ▸ S.equiv.isClosedEmbedding.integral_map f

omit [LocallyCompactSpace W₁] [μ₁.IsAddHaarMeasure] [LocallyCompactSpace W₂]
  [μ₂.IsAddHaarMeasure] in
@[local simp] lemma OrthogonalSum.tmul_apply : S.tmul v w x =
  v (S.equiv.symm x).1 * w (S.equiv.symm x).2 := by
  erw [← valueAt_apply, ← v.2.2, ← w.2.2,
    map_integrated_eq_integral _ (modelEval _ ∘L integrated _ v)]
  revert x; simp [map_integrated_eq_integral, S.equiv.surjective.forall, ← integral_const_mul,
    ← integral_mul_const, S.vac_equiv]; grind

lemma Rep.integrated_tmul [LocallyCompactSpace W] : R.integrated (S.tmul v w) f =
  (R.left S).integrated v ((R.right S).integrated w f) :=
  by simp [↓map_integrated_eq_integral, integrated_apply, S.integral_eq_integral_prod, smul_smul,
       mul_comm]
     exact integral_prod_symm _ ((v.2.1.mul_prod w.2.1).smul_bdd ‖f‖ (by fun_prop) (by simp))

omit [LocallyCompactSpace W₁] [μ₁.IsAddHaarMeasure] [LocallyCompactSpace W₂]
  [μ₂.IsAddHaarMeasure] in
lemma OrthogonalSum.tmul_vacElem : S.tmul vacElem vacElem = vacElem := by simp [← S.3]

omit [LocallyCompactSpace W₁] [LocallyCompactSpace W₂] in
lemma OrthogonalSum.heisOp_tmul : heisOp x (S.tmul v w) = S.tmul (heisOp (S.equiv.symm x).1 v)
  (heisOp (S.equiv.symm x).2 w) := by simp [map_sub, mul_mul_mul_comm, ← S.2]
end Heisenberg

end GRHLean
end


