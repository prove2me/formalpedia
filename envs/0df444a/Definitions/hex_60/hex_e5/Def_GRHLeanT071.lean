-- Prove2me | Definitions.hex_60.hex_e5.Def_GRHLeanT071
-- name    : GRHLeanT071
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T18:31:47.015647+00:00
-- url     : https://prove2.me/theorems/60e5e02e-30e1-5b47-ac96-502cfe926903
-- title:
--   Definitions bundle GRHLeanT071 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 78 declarations of that development: 11 definitions, 9 instances and 58 theorems. The definitions and types are `GRHLean.Amax`, `GRHLean.Amax.X`, `GRHLean.BPlus`, `GRHLean.Bcris`, `GRHLean.BdRPlus`, `GRHLean.OC.toPadicIntAlgHom`, `GRHLean.amaxImage`, `GRHLean.thetaAmax`, `GRHLean.thetaBPlus`, `GRHLean.thetaBdR`, `GRHLean.thetaEquiv`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.PadicHodge.PeriodRings.AmaxStructure`, `Lib.PadicHodge.PeriodRings.BdR`, `Lib.PadicHodge.PeriodRings.BdRPlus`, `Lib.PadicHodge.PeriodRings.ThetaKernel`.
--
--   **Imports.** It imports the bundles `GRHLeanT040` and `GRHLeanT046` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT081`, `GRHLeanT084`, `GRHLeanT086`, `GRHLeanT087`, `GRHLeanT088`, `GRHLeanT089`, `GRHLeanT090`, `GRHLeanT091`, `GRHLeanT092`, `GRHLeanT093` and `GRHLeanT095`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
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
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Rat.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.CompletePartialOrder
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_ea.hex_a3.Def_GRHLeanT040
import Definitions.hex_59.hex_3a.Def_GRHLeanT046

section
-- module Solutions.GRHLean.Lib.PadicHodge.PeriodRings.ThetaKernel
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.fact_embFin_injective _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCharZeroLocField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: A_inf: kernel of θ, divisibility by μ and τ, φ-equations, completeness. -/

attribute [local instance high] RingHomClass.toMonoidHomClass SubringClass.toSubsemiringClass
attribute [-simp] pow_eq_one_iff IsUnit.dvd map_eq_zero map_smul


open _root_.WittVector _root_.IsLocalRing _root_.MulSemiringAction _root_.ZMod _root_.Set
variable {p} [ThePrime p]

variable {k} [CommRing k] [CharP k p] [PerfectRing k p] {a c : WittVector p k}

open _root_.GRHLean.Ideal _root_.Ideal _root_.GRHLean.Witt _root_.Witt _root_.Function _root_.RingHom _root_.PadicComplex _root_.Pi _root_.GRHLean.OFlat _root_.NeZero _root_.Fact _root_.SModEq _root_.IsUltrametricDist

open _root_.Witt in
lemma Witt.mem_span_pair_iff : a ∈ span {↑p, c} ↔ constantCoeff c ∣ constantCoeff a := by
  simp [span_insert, ← ker_constantCoeff, sup_comm, mem_span_singleton,
  ← comap_map_of_surjective', constantCoeff_surjective]

open _root_.Witt in
/-- Let I be an ideal of W(k), k perfect of characteristic p, such that px ∈ I implies x ∈ I. If
c ∈ I and its zeroth Witt coordinate divides that of every element of I, then c generates I. -/
lemma Witt.dvd_of_mem_of_constantCoeff_dvd {I : Ideal _} (hc : c ∈ I) (hp : ∀ x, p.cast * x ∈ I →
  x ∈ I) (h : ∀ a ∈ I, constantCoeff c ∣ constantCoeff a) : ∀ a ∈ I, c ∣ a := by simpa [eq_comm]
  using! (mem_range_of_approx (.mulLeft c) (mul_smul_comm (p : type_of% c) c) I.subtype fun ⟨x, k⟩ ↦
  have ⟨a, b, _⟩ := mem_span_pair.1 (mem_span_pair_iff.2 (h x k))
  ⟨b, ⟨a, by grind [mul_mem_left, add_mem_cancel_right]⟩, by simp; grind⟩)

variable (g : Gp p) (m : FrobGal) (t : OFlat) (a : Ainf)

lemma frobEnd_eq_frobenius : frobEnd a = frobenius a := by ext; simpa using! frobEnd_apply _

@[simp] lemma frobEnd_teichmuller : frobEnd (teichmuller p t) = teichmuller p t ^ p := by
  erw [map_teichmuller, frobEnd_apply, map_pow]

@[simp] lemma theta_smul : theta (g • a) = g • theta a :=
  (fontaineTheta_map_tiltMap (toRingHom ..) a).subst (by congr with; apply pow_one)

lemma constantCoeff_frobEnd : constantCoeff (frobEnd a) = constantCoeff a ^ p := frobEnd_apply _

variable {c a δ y : Ainf}
open _root_.GRHLean.Ainf _root_.Multiplicative

lemma associated_smul_of_dvd (h : ∀ g : Gp p, a ∣ g • a) : Associated (g • a) a :=
  associated_of_dvd_dvd (by simpa using map_dvd (toRingHom _ _ g) (h g⁻¹)) (h g)

attribute [local simp] p_dvd_iff epsTilt tau constantCoeff_frobEnd algebraMap_toAlgebra
  Ainf.isUnit_iff_isUnit_constantCoeff mem_span_pair_iff toWittResidue map_sub
  associated_smul_of_dvd mu epsRoot faithfulSMul_iff_algebraMap_injective

/-- Let c ∈ A_inf with θ(c) = 0, and let c₀ ∈ O^♭ be its reduction modulo p. If c₀^♯ divides p
in the integers of C_p, then c generates the kernel of θ. -/
lemma theta_eq_zero_iff_dvd_of_untilt_dvd (h : theta c = 0) (h' : (constantCoeff c).untilt ∣ p) :
  theta a = 0 ↔ c ∣ a := ⟨dvd_of_mem_of_constantCoeff_dvd (mem_ker.2 h) (by simp [ne]) (fun _ _ ↦
  untilt_dvd_iff.1 (h'.trans (by simp_all [
  ← Quotient.eq_zero_iff_dvd, ← mk_fontaineTheta]))) a, by simp_all [dvd_def]⟩

lemma frobEnd_bijective : Bijective (frobEnd : Ainf → _) :=
  funext frobEnd_eq_frobenius ▸ frobenius_bijective ..

lemma theta_surjective : Surjective theta := fontaineTheta_surjective_of_isAIC

@[simp] lemma frobEnd_tau : frobEnd tau = mu := by simp

@[simp] lemma theta_tau_ne_zero :
  theta tau ≠ 0 := by simp [(isPrimitiveRoot_untilt_epsPow _).ne_one, ne, elim]

@[simp] lemma theta_iterate_frobEnd_mu j :
  theta (frobEnd^[j] mu) = 0 := by induction j <;> simp_all [-epsTilt]

lemma theta_iterate_frobEnd_xi j : theta (frobEnd^[j + 1] xi) = p := by
  have := theta_iterate_frobEnd_mu j; simp_all [← coe_pow, xi]

@[simp] lemma theta_xi :
  theta xi = 0 := by simpa [-tau, ↓← xi_mul_tau] using theta_iterate_frobEnd_mu 0

lemma toWittResidue_tau : toWittResidue tau = 0 := (by simp_all [← isUnit_map_iff (residue _)] :
  ¬IsUnit tau → _) (by simpa [-tau, -epsTilt] using ·.map (theta.comp frobEnd))

lemma associated_p_xi_sub_teichmuller : Associated ↑p (xi - teichmuller p (constantCoeff xi)) :=
  Dvd.elim (by simp) fun u e ↦
  ⟨IsUnit.unit (by have := toWittResidue_tau; apply_fun toWittResidue at e; simp_all [← map_coeff,
  p_nonzero, xi, CharP.cast_eq_zero, ← isUnit_map_iff (residue _)]), e.symm⟩

attribute [local simp] mul_assoc mul_pow isUnit_iff_dvd_one

lemma untilt_constantCoeff_xi_dvd_p : xi.constantCoeff.untilt ∣ p := by simpa using
  (associated_p_xi_sub_teichmuller.map theta).dvd'

variable {t g}

lemma not_p_dvd_tau : ¬↑p ∣ tau := theta_tau_ne_zero ∘ by aesop

attribute [-simp] constantCoeff_apply tau mu

lemma constantCoeff_mu_ne_zero : constantCoeff mu ≠ 0 := by simpa [← frobEnd_tau, ne] using
  not_p_dvd_tau

/-- For a in A_inf, θ(a) = 0 if and only if ξ divides a; that is, the kernel of Fontaine's map θ
is generated by ξ. -/
lemma theta_eq_zero_iff_xi_dvd : theta a = 0 ↔ xi ∣ a :=
  theta_eq_zero_iff_dvd_of_untilt_dvd theta_xi untilt_constantCoeff_xi_dvd_p

attribute [local simp ←] theta_eq_zero_iff_xi_dvd xi_mul_tau mk_fontaineTheta

@[simp] lemma not_p_dvd_xi : ¬↑p ∣ xi := constantCoeff_mu_ne_zero ∘ by aesop

lemma OFlat.exists_dvd_pow {u} (h : ¬IsUnit u) (k : t ≠ 0) : ∃ n, t ∣ u ^ n := by
  simp_all [OFlat, ← zero_dvd_iff, ← untilt_dvd_iff, OC.exists_dvd_pow, ← theta_teichmuller]

/-- If t in O^♭ is not a unit, then O^♭ is t-adically separated, and the map (x_j) ↦ (x_j − t
x_{j+1}) on sequences in O^♭ is surjective. -/
lemma OFlat.isHausdorff_and_shiftDiff_surjective (h : ¬IsUnit t) : IsHausdorff (span {t}) OFlat ∧
  Surjective (shiftDiff OFlat t) := by
  choose N H using fun k ↦ (exists_dvd_pow h (pow_ne_zero (p ^ k) constantCoeff_mu_ne_zero)).imp
    fun _ ↦ (by simpa [OFlat, ← iterate_frobenius, PreTilt.coeff_iterate_frobenius',
    constantCoeff_apply, id theta_xi] using map_dvd (PreTilt.coeff k) ·)
  use ⟨fun x e ↦ Perfection.ext fun k ↦ by
    simpa [H] using! map_dvd (PreTilt.coeff k) (smodEq_span_pow_iff_dvd.1 (e (N k)))⟩, fun b ↦ ?_
  choose u hu U using fun k ↦ ((Module.End.isUnit_iff (1 - t.coeff k • LinearMap.funLeft (ModP OC
    p) _ .succ)).1 (IsNilpotent.isUnit_one_sub ⟨N k, by simp [smul_pow, H]⟩)).existsUnique
    (b · |>.coeff k)
  exact ⟨(⟨_, fun k ↦ congrFun (U k _ (by simpa [funext_iff, sub_pow_char] using congr($(hu k.succ)
    ^ p))) ·⟩), funext fun n ↦ Perfection.ext (congr($(hu ·) n))⟩

/-- If a ∈ A_inf satisfies θ(φ^j a) = 0 for all j ≥ 0, then μ divides a in A_inf. -/
lemma mu_dvd_of_theta_frobEnd (h : ∀ j, theta (frobEnd^[j] a) = 0) : mu ∣ a := by
  apply dvd_of_mem_of_constantCoeff_dvd (I := ⨅ j, ker (theta.comp (frobEnd ^ j))) <;>
    simp [ne p, h, iterate_fixed, -xi_mul_tau]
  by_contra! ⟨a, h, this⟩; choose c e using (ValuationRing.dvd_total ..).resolve_left this
  refine constantCoeff_mu_ne_zero ((c.isHausdorff_and_shiftDiff_surjective (by aesop)).1.1 _
    fun n ↦ ?_)
  grw [smodEq_span_pow_iff_dvd, @n.lt_pow_self p out]; clear this
  induction' n with _ ih generalizing a c; aesop
  obtain ⟨b, rfl⟩ := theta_eq_zero_iff_xi_dvd.1 (h 0)
  exact pow_mul' c .. ▸ ih (frobEnd b)
    (by simpa [-iterate_succ, theta_iterate_frobEnd_xi, ne] using! h ·.succ) _
    (frobEnd_tau ▸ by simp_all [← p_dvd_iff, -frobEnd_tau])

/-- If a in A_inf satisfies θ(φ^j a) = 0 for all j ≥ 1, then τ = [ε^{1/p}] − 1 divides a in
A_inf. -/
lemma tau_dvd_of_theta_frobEnd (h : ∀ j, theta (frobEnd^[j + 1] a) = 0) : tau ∣ a := (map_dvd_iff
  (MulEquiv.ofBijective _ frobEnd_bijective)).1 (frobEnd_tau ▸ mu_dvd_of_theta_frobEnd h)

/-- The prime number p is a prime element of the ring A_inf = W(O^♭). -/
lemma Ainf.prime_p : Prime (p : Ainf) := by simp [Prime, p_nonzero]

/-- The element ξ, the sum of [ε^{1/p}]^i for 0 ≤ i < p, is a prime element of the ring A_inf. -/
lemma Ainf.prime_xi : Prime xi := ⟨constantCoeff_mu_ne_zero ∘ by aesop, by simp⟩

lemma smul_xi_mem_span : m • xi ∈ span {↑p, xi} := mem_span_pair_iff.2
  ((map_dvd _ (by simp : xi ∣ m.2 • xi)).trans (pow_dvd_pow _ one_le))

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.PadicHodge.PeriodRings.AmaxStructure
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.fact_embFin_injective _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCharZeroLocField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteDimensionalPadicSubtypeMemIntermediateFieldAdjoinRangeCoeRingHom_new _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adeleExtension_algebraMap _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_placeOfEmb _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.natCast_mem_placeOfEmb _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of commutative and general algebra (textbook or folklore).

Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: Adic extension of linear maps; existence of (p,z)-adic topological bases with
coordinates. Subgroup of multiples of n in an abelian group; link with adic filtration. Separated
module of bounded rank with regular parameters over complete base is finite free. Coordinates of an
adic topological basis: approximation, submodule membership, separation. Colmez's A_max, B_max^+,
B_max with Frobenius, Galois action and θ. A_max modulo p is a polynomial ring; how A_inf lies in
A_max. -/

noncomputable section

section

attribute [-simp] sup_of_le_right sup_of_le_left

open _root_.Quot _root_.GRHLean.Ideal _root_.Ideal _root_.Submodule _root_.Finsupp _root_.AdicCompletion _root_.SModEq _root_.Function _root_.Module

attribute [local simp] Ideal.span_insert pow_succ' mul_smul sup_smul mem_sup span_smul_eq

end

attribute [-simp] map_smul isUnit_map_iff map_eq_zero Nat.cast_eq_zero IsUnit.dvd mul_eq_zero

open _root_.GRHLean.Ideal _root_.Ideal _root_.Polynomial _root_.AdjoinRoot _root_.nonZeroDivisors _root_.Localization _root_.IsScalarTower _root_.algebraMap
variable {p} [ThePrime p] (m : FrobGal) (a : Ainf) {R S} [CommRing R] [CommRing S] [Algebra R S]

/-- The period ring A (Colmez's A_max): the p-adic completion of A_inf[X]/(pX − ξ). -/
def Amax := let A := AdjoinRoot (C p.cast * X - C xi); AdicCompletion (span {(p : A)}) A
deriving CommRing, Algebra Ainf, Algebra ℤ_[p], IsScalarTower ℤ_[p] Ainf

/-- The period ring B^+ = A[1/p], where A is `Amax`. -/
def BPlus := Away (p : Amax) deriving CommRing, Algebra Ainf, Algebra ℤ_[p], Algebra Amax,
  IsScalarTower ℤ_[p] Ainf, IsScalarTower Ainf Amax, IsScalarTower ℤ_[p] Amax

/-- The period ring B = B^+[1/μ] (Colmez's B_max), over which crystalline representations are
defined. -/
def Bcris := Away (algebraMap _ BPlus mu)

/-- The ring B_dR^+, defined as the completion of B^+ with respect to the ideal generated by the
image of ξ. -/
def BdRPlus := AdicCompletion (span {algebraMap _ BPlus xi}) BPlus

variable [Algebra R BPlus] [Algebra S BPlus] [IsScalarTower R S BPlus] in
deriving instance CommRing, Algebra R, IsScalarTower R S for @Bcris p _, @BdRPlus p _

attribute [instance 50] instAlgebraBcrisOfBPlus instAlgebraBdRPlusOfBPlus

instance instIsAdicCompleteSpanSingletonSetCastAmax [Algebra R Amax] : IsAdicComplete (span {(p : R)}) Amax :=
  isAdicComplete_over_base isAdicComplete

/-- The image of the period ring A in B^+ = A[1/p], as an A_inf-subalgebra. -/
def amaxImage := (toAlgHom Ainf Amax BPlus).range

/-- The element X = ξ/p of the period ring A: the image of the variable of A_inf[X]/(pX − ξ). -/
def Amax.X : Amax := .of _ _ (root _)

open _root_.GRHLean.Amax _root_.IsLocalization _root_.Localization.Away _root_.IsLocalization.Away _root_.Function _root_.MulSemiringAction _root_.Quotient _root_.Ideal.Quotient _root_.Set

instance isLocalizationAway_p_bPlus : Away (p : Amax) BPlus := isLocalization

@[simp] lemma BPlus.isUnit_p : IsUnit (p : BPlus) := mod_cast algebraMap_isUnit (p : Amax)

/-- For a commutative Z_p-algebra R and a ring homomorphism f: R → O_C, the composite of f with
the inclusion O_C ⊂ C_p, as a Z_p-algebra homomorphism R → C_p. -/
abbrev OC.toPadicIntAlgHom [Algebra ℤ_[p] R] (f : R →+* OC) : R →ₐ[ℤ_[p]] ℂ_[p] :=
  ⟨𝓞_ℂ_[p].subtype.comp f,
  (congr($((ringHom_ext_of_approx (⟨_, by simp, mem_span_singleton.1 <| ·.appr_spec ·⟩) :
  f.comp _ = .codRestrict _ _ (by simpa using! (norm_algebraMap' ..).trans_le ·.2))) · |>.1))⟩

@[simp ←] lemma p_mul_X : p * X = xi := congr(.of _ _ $(sub_eq_zero.1 mk_self))

/-- The prime p is not a zero divisor in the period ring A, so A is p-torsion free. -/
lemma Amax.p_mem_nonZeroDivisors : ↑p ∈ Amax⁰ := mem_nonZeroDivisors_iff_left.2 fun _ ↦
  IsSMulRegular.right_eq_zero_of_smul
  (isSMulRegular_completion (.of_right_eq_zero_of_smul (Quot.ind fun _ h ↦
  ((prime_C_iff.2 Ainf.prime_p).left_dvd_or_dvd_right_of_dvd_mul (by simpa using mk_eq_zero.1 h)
  ).rec (by simpa using map_dvd constantCoeff ·) mk_eq_zero.2))) ∘ by simp

lemma Amax.exists_lift [IsAdicComplete (span {(p : R)}) R] (f : _ →+* R) x (h : f xi = p * x)
    : ∃ F : _ →+* R, (∀ a, F ↑a = f a) ∧ F X = x := ⟨(AdicCompletion.ofAlgEquiv
  (span {↑p})).symm.toRingHom.comp (adicMap (AdjoinRoot.lift f x (by aesop)) (by simp)), by
  and_intros <;> intros <;> erw [RingHom.comp_apply, adicMap_algebraMap] <;> simp⟩

lemma Amax.p_pow_dvd_of_mem_pow {n a} (h : a ∈ span {↑p, xi} ^ n) : (p : Amax) ^ n ∣ a
    := mem_span_singleton.1 ((span_singleton_pow ..).le (le_comap_pow _ _
  (pow_right_mono (by simp [span_insert, mul_mem_right]) n h)))

lemma Amax.exists_p_pow_dvd_sub_aeval a n : ∃ P : Ainf[X],
  p.cast ^ n ∣ a - aeval X P := by simpa [← aeval_eq,
  AdjoinRoot.mk_surjective.exists, ← aeval_algebraMap_apply] using! exists_approx a n

lemma Amax.exists_algebraMap_eq_p_pow_mul_sub y n : ∃ d a w, (a : Ainf) =
  p ^ d * (y - p ^ n * w : Amax) := (y.exists_p_pow_dvd_sub_aeval n).rec fun
  f ⟨c, h⟩ ↦ ⟨_, _, c, by simpa [p_mul_X, ← h] using! f.scaleRoots_eval₂_mul (algebraMap ..) X p⟩

attribute [local simp] IsUnit.pow smul_xi_mem_span NeZero.ne IsUnit.map

/-- Frobenius and `G_p` act on `A`. -/
instance actAmax : MulSemiringAction FrobGal Amax :=
  extendAction _ _ _ (fun _ ↦ (exists_lift ((algebraMap ..).comp (toRingHom ..)) _ (@pow_one .. ▸
  p_pow_dvd_of_mem_pow (by simp)).choose_spec).choose_spec.1) fun h ↦ ringHom_ext_of_approx
  (exists_algebraMap_eq_p_pow_mul_sub · · |>.rec fun _ ⟨a, _, e⟩ ↦ ⟨_, by simpa [e, pow_mem,
  mul_cancel_left_mem_nonZeroDivisors, p_mem_nonZeroDivisors] using (h a), _, sub_sub_self ..⟩)

instance instSMulDistribClassFrobGalAinfAmax : SMulDistribClass FrobGal Ainf Amax :=
  smulDistribClass_of_tower (by delta actAmax; generalize_proofs; tauto)

/-- Frobenius and `G_p` act on `B⁺`. -/
instance actBPlus : MulSemiringAction FrobGal BPlus := locAction _ (p : Amax) (by simp)

instance instSMulDistribClassFrobGalAinfBPlus : SMulDistribClass FrobGal Ainf BPlus := smulDistribClass_of_tower (lift_eq _)

instance instAlgebraPadicBPlus : Algebra ℚ_[p] BPlus := (IsLocalization.lift (g := algebraMap ℤ_[p] _) fun y : _⁰ ↦
  PadicInt.unitCoeff_spec (coe_ne_zero y) ▸ by simp).toAlgebra

instance instIsScalarTowerPadicIntPadicBPlus : IsScalarTower ℤ_[p] ℚ_[p] BPlus := of_algHom ⟨_, lift_eq _⟩

/-- The ring homomorphism from the period ring A to the integers of C_p that extends Fontaine's
θ on A_inf and sends X = ξ/p to 0. -/
def thetaAmax := (exists_lift theta 0 (by simp)).choose

/-- The ring homomorphism θ: B^+ = A[1/p] → C_p extending `thetaAmax`. -/
def thetaBPlus : BPlus →ₐ[ℚ_[p]] ℂ_[p] :=
  (liftAlgHom ↑p (f := OC.toPadicIntAlgHom thetaAmax) (by simp)).extendScalarsOfIsLocalization _ _⁰

/-- The map θ on the period ring A extends Fontaine's map: for a in A_inf, θ of the image of a
in A equals θ(a) in the ring of integers of C_p. -/
@[simp] lemma thetaAmax_algebraMap : thetaAmax a = theta a := by grind [thetaAmax]

/-- The map θ: B^+ → C_p extends θ on A: for a in the period ring A, θ of the image of a in B^+
equals θ(a), viewed in C_p. -/
@[simp] lemma thetaBPlus_algebraMap_Amax (a : Amax) : thetaBPlus a = (thetaAmax a).1 := lift_eq _ a

@[simp] lemma thetaBPlus_ainf : thetaBPlus a = (theta a).1 :=
  (thetaBPlus_algebraMap_Amax _).trans (by simp)

/-- The ring homomorphism θ: B^+ → C_p is surjective. -/
lemma thetaBPlus_surjective : Surjective thetaBPlus := (IsLocalization.lift_surjective_iff _).2
  (surj ↑p · |>.elim fun n ⟨a, _⟩ ↦ (theta_surjective a).rec fun b _ ↦
  ⟨⟨b, _, n, rfl⟩, by simp_all⟩)

namespace Amax

variable {p : _} [ThePrime p] {f : Ainf[X]}

/-- There is a ring homomorphism from A to (A_inf/(p, ξ))[X] with kernel pA that sends P(ξ/p) to
the reduction of P for every polynomial P over A_inf; so A/p = (A_inf/(p, ξ))[X]. -/
lemma exists_reduction_mod_p : ∃ F : _ →+* _,
  (∀ P, F (aeval X P) = P.map (Ideal.Quotient.mk (span {↑p, xi}))) ∧ ∀ y, ↑p ∣ y ↔
  F y = 0 := have := by simpa [image_pair] using congr($(map_quotient_self (span {↑p, xi})).map C)
  (@exists_lift _ _ _ _ (by simpa [*] using {}) (algebraMap ..) .X (by aesop)).imp fun F H ↦
    (⟨·, (exists_p_pow_dvd_sub_aeval · 1 |>.rec fun P hP ↦ ⟨by simp_all [dvd_def], fun _ ↦ by
    obtain ⟨a, b, rfl⟩ := mem_span_pair.1 (by simpa [*, ext_iff, eq_zero_iff_mem,
      ← mem_map_C_iff, image_pair] using map_dvd F hP)
    simp_all [mul_left_comm, dvd_sub_left, dvd_add]⟩)⟩)
    (by simp [*, aeval_def, eval₂, sum, Polynomial.map])

lemma p_pow_dvd_of_monic_mul (h : f.Monic) y m : p.cast ^ m ∣ aeval X f * y → p.cast ^ m ∣ y :=
  pow_dvd_of_map
  (by grind) p_mem_nonZeroDivisors (exists_reduction_mod_p.rec (by simp_all [(h.map _).isRegular]))

/-- Let ν in A_inf with ξ in the ideal (p, ν). For every n and every y in A there are a in A_inf
and z in A with p^n y = a + ν^n z. -/
lemma exists_p_pow_mul_eq_add {ν} (h : ∃ b, ν ∣ xi - p * b) n (y : Amax) : ∃ a z, p ^ n * y =
  (a : Ainf) + ν ^ n * z := h.rec fun b ⟨g, e⟩ ↦ n.rec ⟨0, by simp⟩ fun n ⟨a, z, k⟩ ↦
  (mem_range_of_approx (s := ⟨fun y ↦ ((@Fact.out (shiftDiff _ _).Surjective).prodMap (g :=
  shiftDiff _ _) Fact.out (_, _)).imp' ↿Function.prod fun _ ↦ congrArg ↿Function.prod⟩)
  ((algebraMap ..).toAddMonoidHom.coprod (.mulLeft _)) (map_natCast_smul _ Ainf ℤ p) id
  (by simpa using (exists_p_pow_dvd_sub_aeval · 1 |>.rec fun P ⟨c, k⟩ ↦ ⟨_, _, c, by
  simpa using congr(aeval X $((P.modByMonic_add_div (.X - C b)).symm) + $k)⟩)) z).elim fun c l ↦ ⟨p
  * (a + ν ^ n * c.1), g * c.2, by replace e := congr(($e : Amax)); simp_all; grind⟩

end Amax
end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.PadicHodge.PeriodRings.BdRPlus
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Fontaine's period rings and the fundamental exact sequence (known result; see
Lib.PadicHodge.PeriodRings.BdR).

This file: B_max^+ is a domain, kernel of theta; B_dR^+ is a discrete valuation ring. -/

noncomputable section

attribute [-simp] map_eq_zero isUnit_map_iff algebraMap.coe_inj IsUnit.dvd


open _root_.algebraMap _root_.GRHLean.Ideal _root_.Ideal _root_.Polynomial _root_.IsLocalization.Away _root_.IsScalarTower _root_.Algebra _root_.Ideal.Algebra _root_.IsScalarTower.Algebra _root_.GRHLean.Amax _root_.Function _root_.GRHLean.BPlus
variable {p R} [ThePrime p] {y : BPlus} [CommRing R] [Algebra R BPlus] {x : BdRPlus} {a : Ainf}
private alias theta_eq_zero_iff_xi_dvd_loc := theta_eq_zero_iff_xi_dvd
attribute [local simp] IsUnit.pow smul_def theta_eq_zero_iff_xi_dvd_loc sub_eq_iff_eq_add
  IsUnit.mul_right_inj IsUnit.mul_right_eq_zero mul_assoc mem_span_singleton mul_pow SModEq.sub_mem
attribute [local simp ←] IsScalarTower.algebraMap_apply mul_sub mul_sub_one

lemma injective_Amax_BPlus : Injective ((↑) : Amax → BPlus) :=
  IsLocalization.injective _ (Submonoid.powers_le.2 p_mem_nonZeroDivisors)

lemma BPlus.exists_p_pow_mul_eq_amax : ∃ m b, p ^ m * y =
  (b : Amax) := by grind [surj (p : Amax) y, map_natCast]

lemma tau_dvd_xi_sub_p : tau ∣ xi - p :=
  tau_dvd_of_theta_frobEnd (by simpa [iterate_fixed] using theta_iterate_frobEnd_xi)

/-- For y in B^+ and natural numbers k, n there are m, an element a of A_inf and w in the image
of A with p^m y = a + p^(m+k) μ^n w. -/
lemma BPlus.exists_Ainf_approx y k n : ∃ m a, ∃ w ∈ amaxImage, p ^ m * y =
  ↑(a : Ainf) + p ^ (m + k) * mu ^ n * w := y.exists_p_pow_mul_eq_amax.rec fun m ⟨b,
  _⟩ ↦ let ⟨d, c, w, _⟩ := b.exists_algebraMap_eq_p_pow_mul_sub (m + k + n + n)
  let ⟨a, z, _⟩ := w.exists_p_pow_mul_eq_add ⟨1, tau_dvd_xi_sub_p.trans (by simp)⟩ n
  let ⟨e, x, _⟩ := z.exists_p_pow_mul_eq_add ⟨0, dvd_rfl⟩ n
  ⟨d + m, c + p ^ (d + m + k) * (p ^ n * a + tau ^ n * e), _, ⟨x, rfl⟩, by
  simp_all [← injective_Amax_BPlus.eq_iff, ← xi_mul_tau, pow_add, -p_mul_X]; grind⟩

@[simp] lemma BPlus.iterate_frobEnd_algebraMap j : frobEnd^[j] (a : BPlus) = frobEnd^[j] a :=
  j.rec (by simp) (by aesop) a

/-- Let ν be in A_inf and s: ℕ → ℕ, and suppose ν divides every a in A_inf with θ(φ^(s(j)) a) =
0 for all j. Then ν divides in B^+ every y with θ(φ^(s(j)) y) = 0 for all j. -/
lemma BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero y {ν} {s : ℕ → ℕ} (H : ∀ {a},
  (∀ j, theta (frobEnd^[s j] a) = 0) → ν ∣ a) (h : ∀ j, thetaBPlus (frobEnd^[s j] y) = 0) :
  ↑ν ∣ y := let ⟨n, a, z, _, e⟩ := y.exists_Ainf_approx 0 1
  by grw [← IsUnit.dvd_mul_left, e, dvd_add_right (map_dvd _ (H (by
            simpa [h] using congr(thetaBPlus <| frobEnd^[s ·] $e.symm)))), @H mu] <;> simp

/-- For y in B^+, θ(y) = 0 if and only if ξ divides y in B^+; that is, the kernel of θ: B^+ →
C_p is ξB^+. -/
@[local simp ←] lemma thetaBPlus_eq_zero_iff : thetaBPlus y = 0 ↔ ↑xi ∣ y :=
  ⟨by simpa using @y.dvd_of_thetaBPlus_frobEnd_eq_zero p _ xi 0, by simp_all [dvd_def]⟩

/-- The isomorphism of Q_p-algebras from B^+/ξB^+ onto C_p induced by the surjective extension
of θ to B^+, whose kernel is generated by ξ. -/
def thetaEquiv := (quotientEquivAlgOfEq _ (by aesop : span {↑xi} = _)).trans
  (quotientKerAlgEquivOfSurjective thetaBPlus_surjective)

/-- The ring homomorphism θ from B_dR^+ to C_p: projection to B^+/ξB^+ followed by the
isomorphism of that quotient with C_p. -/
def thetaBdR : BdRPlus →ₐ[ℚ_[p]] ℂ_[p] := .comp thetaEquiv ⟨(AdicCompletion.evalOneₐ _).1, by tauto⟩

/-- The map θ: B_dR^+ → C_p extends θ on B^+: for a in B^+, θ of the image of a in B_dR^+ equals
θ(a). -/
@[simp] lemma thetaBdR_algebraMap_BPlus : thetaBdR y = thetaBPlus y := (rfl)

@[simp] lemma thetaBdR_ainf : thetaBdR a = (theta a).1 := thetaBPlus_ainf a

/-- For y in B^+ and a natural number n, ξ^n divides the image of y in B_dR^+ if and only if ξ^n
divides y in B^+. -/
lemma BdRPlus.xi_pow_dvd_iff {n} : (xi : BdRPlus) ^ n ∣ y ↔ (xi : BPlus) ^ n ∣ y :=
  pow_dvd_iff (y := y)

open _root_.GRHLean.BdRPlus

lemma BdRPlus.exists_xi_pow_dvd_sub x n : ∃ y : BPlus, (xi : BdRPlus) ^ n ∣ x - y :=
  exists_approx ..

/-- For x in B_dR^+, θ(x) = 0 if and only if ξ divides x. -/
@[local simp ←] lemma thetaBdR_eq_zero_iff : thetaBdR x = 0 ↔ ↑xi ∣ x := by
  obtain ⟨_, _, _, _⟩ := @xi_pow_dvd_iff (n := 1), x.exists_xi_pow_dvd_sub 1
  simp_all [dvd_add_right]

@[simp] lemma BdRPlus.isUnit_iff : IsUnit x ↔ thetaBdR x ≠ 0 := ⟨(·.map _ |>.ne_zero),
  isUnit_of_dvd_unit ⟨↑(surjInv thetaBPlus_surjective (thetaBdR x)⁻¹), rfl⟩ ∘ @isUnit_of_dvd_sub
    _ _ _ _ _ isAdicComplete isUnit_one ∘ thetaBdR_eq_zero_iff.1 ∘ by simp_all [surjInv_eq]⟩

lemma BdRPlus.exists_associated_xi_pow (h : x ≠ 0) : ∃ n, Associated (xi ^ n : BdRPlus) x :=
  (exists_eq_pow_mul_of_not_forall_dvd
  ↑xi x (h <| _root_.GRHLean.eq_zero_of_forall_pow_dvd ·)).imp (by simp_all [associated_mul_unit_right])

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.PadicHodge.PeriodRings.BdR
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.PeriodPair.IsIsogeny _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.sphereDensity _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Fontaine's period rings and the fundamental exact sequence. Here Colmez's B_max
stands in place of B_cris, the period t is built without logarithms, and regularity is proved
through a Kummer chart. Source: P. Colmez, Théorie d'Iwasawa des représentations de de Rham d'un
corps local, Ann. of Math. 148 (1998), III.2-III.3; J.-M. Fontaine, Le corps des périodes p-adiques,
Astérisque 223 (1994); X. Caruso, An introduction to p-adic period rings (2019), §3.

This file: The ideal W(m♭) and continuity of the Galois action on W(C♭) modulo p^m. Galois acts on
[ε]−1 by the cyclotomic character modulo its square. Existence of Fontaine's period t with φt = pt,
gt = χ(g)t, without logarithm. Frobenius contraction: solutions of ξ^n v = uφ(w) in A_max lie in
A_inf[1/p]. B_dR with Galois action, embedding of Q̄_p; surjectivity in the fundamental exact
sequence. -/
seal Finset.univ Finset.sum Finset.prod

noncomputable section

variable {p} [ThePrime p]

@[simp] lemma Lift.iterate_frobEnd_teichmuller (x : OFlat) n : frobEnd^[n] (WittVector.teichmuller p
  x) = .teichmuller p x ^ p ^ n := by induction n <;> simp_all; ring

open _root_.Algebra _root_.NeZero _root_.algebraMap _root_.GRHLean.Ideal _root_.Ideal _root_.GRHLean.Amax _root_.IsScalarTower _root_.MulSemiringAction _root_.nonZeroDivisors
  _root_.AdicCompletion _root_.IsLocalization _root_.IsLocalization.Away _root_.GRHLean.BdRPlus _root_.Algebra.FormallySmooth _root_.GRHLean.BPlus _root_.IsFractionRing _root_.Ideal.IsFractionRing

attribute [local simp ←] xi_mul_tau IsScalarTower.algebraMap_apply

attribute [-simp] map_smul smul_algebraMap p_mul_X

attribute [local instance] FormallyEtale.of_isSeparable

end

end GRHLean
end


