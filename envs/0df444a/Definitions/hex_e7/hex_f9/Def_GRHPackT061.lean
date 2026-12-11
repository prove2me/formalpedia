-- Prove2me | Definitions.hex_e7.hex_f9.Def_GRHPackT061
-- name    : GRHPackT061
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-10T20:19:29.846185+00:00
-- url     : https://prove2.me/theorems/e7f96842-09ab-50b1-b23a-0315e72c1336
-- title:
--   Definitions bundle GRHPackT061 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHPack.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHPack.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHPack). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 1 declaration of that development: 1 theorem.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cyclotomic.Voronoi.StickelbergerInteger`.
--
--   **Imports.** It imports the bundle `GRHPackT044` of this split.
--
--   **Imported by** (directly, in this split): the bundle `GRHPackT329`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development Packed copy for a shorter route: namespace GRHLean renamed GRHPack, imports pointed at the packed GRHPack bundles, and the per-section scaffolding repeated from the source modules (empty sections, unused variable/open lines, repeated set_option) removed. Declarations are unchanged. Original: GRHLeanT061 (4c413616-d2b3-5472-82ae-1fbf25e209f7).

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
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
import Mathlib.Data.Int.Star
import Mathlib.Data.Rat.Star
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Interval.Set.Defs
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Replace
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Connected.Separation
import Definitions.hex_01.hex_c8.Def_GRHPackT044

set_option maxHeartbeats 4000000

section
-- module Solutions.GRHPack.Lib.Cyclotomic.Voronoi.StickelbergerInteger
attribute [-instance] _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QZChar.instNonarchimedeanGroup _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCharZeroLocField _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousConstSMul_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instCountable_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactIsOpenCoeSubgroup_solutions _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHPack.instIsAlgebraicRingOfIntegers_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instNeZeroMeasureQms _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNontrivial𝔸f _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instStarRingRingOfIntegers_solutions _root_.GRHPack.instStarRing𝔸f _root_.GRHPack.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHPack.instTopologicalSpaceDiscreteUnits _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.smulSubgroupSelf _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.map_star_complex _root_.GRHPack.mem_OC _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

namespace GRHPack
open GRHPack
namespace Nat end Nat

/-! Known result: Voronoi's congruence for twisted power sums and trivial zeros of Dirichlet
L-functions. The form here is twisted by a possibly imprimitive character and stated for power sums.
One non-zero integer with an explicit size bound is divisible by the Stickelberger elements for all
primes, characters ψ with ψ(−1) = −(−1)^e, and coefficient rings. Source: K. Ireland, M. Rosen, A
Classical Introduction to Modern Number Theory, 2nd ed. 1990; for the untwisted statement also M.
Eberl, Kummer's congruence, Archive of Formal Proofs 2024.

This file: Twisted Voronoi congruence, trivial zeros, one bounded integer divisible by all
Stickelberger elements. -/

open _root_.GRHPack.Finset _root_.Finset _root_.DirichletCharacter _root_.GRHPack.Matrix _root_.Matrix _root_.GRHPack.Nat _root_.Nat _root_.Finset.Nat _root_.Polynomial _root_.Complex _root_.NeZero _root_.ZMod _root_.Real

variable (N e : ℕ) [NeZero N]

attribute [local grind =] neg_one_pow_eq_ite Even.eval_neg Odd.eval_neg

/-- For N, e ≥ 1 there is an integer 1 ≤ X ≤ 2^{(N+e+3)^6} with the property `IsStickelbergerBound`
N e X. -/
lemma exists_isStickelbergerBound (he : e ≠ 0) : ∃ X ≠ 0, X ≤ 2 ^ (N + e + 3) ^ 6 ∧
  IsStickelbergerBound N e X := by
  obtain ⟨⟨p, hp⟩, _⟩ := smul_bernoulli_mem_lifts N (e + 2), ne N
  let D := (e + 3)! * (e + 2) * N; let b := p.derivative.eval
  let M := D * N ^ e * (e + 1)!
  have (K) [RCLike.{0} K] t : b t = D * N ^ e * aeval (t / N : K) (bernoulli (e + 1)) := by
    have := congr((derivative $hp).aeval (t : K))
    simp [aeval_def, eval₂_comp, derivative_comp, derivative_bernoulli, derivative_pow] at *; grind
  replace hp t : p.eval (N.cast + t) = p.eval t + t ^ (e + 1) * D := by
    qify; replace hp (t : ℤ) := congr(eval ↑t $hp)
    simp_all [D, mul_add, bernoulli_eval_one_add, mul_pow]; field
  let g t := 2 * b (@val N t) + ite (t = 1) ((-1) ^ e) 0 + ite (t = -1) 1 0
  let T := of fun s t : _ˣ ↦ g (t / s).1
  have key O [CommRing O] (ψ : MulChar _ O) : T.map (↑) *ᵥ (ψ ·.1) = (∑ t, ψ t * g t) • (ψ ·.1) :=
    by
    ext s; apply (Equiv.sum_comp (.mulLeft s) _).symm.trans; simp [sum_mul]
    apply sum_of_injOn (↑) <;> simp_all [T, ψ.map_nonunit, IsUnit, Units.val_injective]; grind
  have := (Int.cast_det T).trans_ne (separatingLeft_iff_det_ne_zero.1 (separatingLeft_def.2 fun w h
    ↦ have k χ := (by simpa using (key ℂ χ ▸ h _ :) :).resolve_left (by
    have := (LFunction_neg_nat_eq_zero_iff N e χ he).symm.trans mul_eq_zero
    simp_all [g, mul_add, -natCast_val, toAddCircle_apply, ← mul_sum, val_le,
      mul_left_comm, HurwitzZeta.hurwitzZeta_neg_nat, cast_add_one_ne_zero, ↓unitInterval.div_mem]
    grind [even_or_odd χ, @ne ℂ _ M ⟨by norm_cast; positivity⟩])
    by ext a; simpa [dotProduct, sum_mul, sum_comm, ← mul_sum, mul_assoc, ← map_mul, ne,
      sum_characters_eq, -map_units_inv, Units.val_inj] using congr(∑ χ, $(k χ) * χ a⁻¹)))
  refine ⟨_, by simp_all [tsub_eq_zero_iff_le, add_assoc], ?_, fun l h ↦ (coprime_or_dvd_of_prime
    h _).elim (⟨_, add_modEq_right, ·, _, rfl⟩) (⟨1 + N + N, by simp, .of_dvd_left · (by simp),
    .mul_left ⟨T.det.natAbs, rfl⟩ _⟩), fun c h₃ O _ _ _ χ _ ↦ Dvd.elim (.trans ⟨_, by simpa
    [adjugate_mul, ← Int.cast_det] using (congr(toLin' (T.map (↑)).adjugate $(key O
    χ) 1))⟩ (by simp [← mul_assoc, ← sign_mul_self])) fun u U ↦ ⟨u * D * c ^ e * (e + 1), fun m _ hv
    ↦ (voronoi_congruence N e χ rfl hv h₃).elim fun v _ ↦
    ⟨2 * N * u * (D * v - (c ^ (e + 1) - 1) * ∑ t, χ t *
    p.binomExpansion t.val (N * m)), congr(_ * $U - _).trans (mul_left_cancel₀ (ne ↑(N * m)) ?_)⟩⟩⟩
  have (t) (_ : t ≤ N) : |b t| < M * 17 := by
    have := (@hasSum_one_div_nat_pow_mul_fourier (e + 1) (by lia) (t / N) ·
      |>.norm_le_of_bounded (hasSum_zeta_two.mul_right 6) fun n ↦ by
      grw [norm_mul, norm_add_le]; cases n <;> simp [-Nat.cast_add]; bound [he.pos])
    rify; simp [M, *, field, bernoulliFun] at *
    grw [← one_le_pow₀, pi_lt_four] at this <;> grind [two_le_pi]
  grw [show Int.natAbs _ ≤ _ * (M * 64) ^ _ by
    zify; simpa using T.det_le (abv := .abs) (by simp [T]; grind)]
  trans; apply_rules [tsub_le_self.trans, (factorial_le_pow _).trans,
    pow_le_pow_left', mul_le_mul', Nat.lt_two_pow_self.le]
  simp only [← pow_mul, ← pow_add]; gcongr; case ha => norm_num
  grw [totient_le]; lia
  have : ∀ f [NeZero f] F, (range f).sum F = ∑ a, (F (@val f a) : O) | _ + 1, _ => sum_range
  replace U := congr(∑ t ∈ range $(add_comm N (N * m)), χ t * p.eval ↑t)
  simp_all [add_comm (N * _), (p.binomExpansion _ (_ * _)).2, mul_add, g,
    ← mul_assoc, ← sum_mul, ↓sum_range_add, two_mul]; grind

end GRHPack
end


