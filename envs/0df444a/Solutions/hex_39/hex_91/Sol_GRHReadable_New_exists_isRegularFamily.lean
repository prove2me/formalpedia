-- Prove2me | solution 1 for GRHReadable.New.exists_isRegularFamily
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:17:09.64308+00:00
-- url     : https://prove2.me/submissions/fd2ce939-048b-43b5-8172-5f53872d46cd

import Mathlib
import Definitions.hex_bb.hex_7d.Def_GRHReadableT178
import Definitions.hex_0c.hex_d1.Def_GRHReadableT185
import Theorems.hex_c5.hex_9e.Thm_GRHReadable_New_Selmer_exists_mFoldTwist_hasDenominatorsLe
import Theorems.hex_8d.hex_dc.Thm_GRHReadable_New_Selmer_isNegligible_denominatorError
import Theorems.hex_c7.hex_5a.Thm_GRHReadable_New_Selmer_sum_localDefectBound_mul_log_le

section
-- module Solutions.GRHReadable.New.Reduction.Lattices.Heights
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The height of a family over all places: products, monotonicity and the product formula

A height for families of complex numbers indexed by the pairs `ι` of a prime `l` and an isomorphism
`ℂ ≃+* ℚ̄_l` (`New.PrimePadicIso`).

* `New.HeightLe c y`: for some multiplier `H ≠ 0` and some `h l ≥ 0`, the conjugates of `H` are
  bounded by `exp α`, the numbers `H * y ι` are bounded `l`-adically by `l ^ h l`, and
  `α + ∑ h l * log l ≤ c` over every finite set of primes.
* `New.HeightLe.of_mul_le`, `New.HeightLe.of_le`, `New.HeightLe.mono`, `New.HeightLe.mul`,
  `New.HeightLe.prod`, `New.HeightLe.pow`: the calculus of heights.
* `New.HeightLe.nonneg_of_one`: the constant family `1` has height at least `0`, by the product
  formula (`New.log_product_formula`) for the norm of `H`. `New.HeightLe.neg_le_of_norm_map_le` is
  the form for a number `z ≠ 0`.

## Relation to the literature

The multiplier H, and so the bound at infinity, does not depend on ι, while y ι may; so each prime
may use its own twist. Related work: Gaudron, Pentes des fibrés vectoriels adéliques sur un corps
global, 2006; Bombieri–Gubler, Heights in Diophantine Geometry, ch. 1, 2006.
-/

open _root_.Algebra _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.Filter _root_.IntermediateField _root_.IntermediateField.AdjoinSimple _root_.Padic _root_.PadicAlgCl

namespace New

variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

namespace HeightLe

/-! ### The calculus of heights -/

/-- Let `y` be a family of complex numbers indexed by the pairs `ι` of a prime `l` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`. Suppose `H ≠ 0` has `|σ H| ≤ exp α` for all automorphisms `σ` of
`ℂ`, `H * y ι` has `l`-adic norm at most `exp (e l)` under each `ι.iso`, and `α + ∑ e l ≤ c` for the
sum over every finite set of primes. Then `y` has height at most `c`. The `e l` may have any
sign. -/
lemma of_mul_le {H : ℂ} {α : ℝ} {e : ℕ → ℝ} (hH : H ≠ 0) (hα : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α)
    (he : ∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ exp (e ι.prime))
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, e l ≤ c) : HeightLe c y := by
  -- Take `h_l = (e l)₊ / log l`. The sum of `(e l)₊` over `T` is that of `e l` over a part of `T`.
  have h_cancel {l : ℕ} (hl : l.Prime) : (e l)⁺ / log l * log l = (e l)⁺ := by simp [hl.log_pos.ne']
  refine ⟨H, α, fun l ↦ (e l)⁺ / log l, hH, fun l ↦ by positivity, hα, fun ι ↦ ?_, fun T hT ↦ ?_⟩
  · rw [rpow_def_of_pos (mod_cast ι.prime.prop.pos), mul_comm (log _), h_cancel ι.prime.prop]
    exact (he ι).trans (exp_le_exp.2 (le_posPart _))
  · calc α + ∑ l ∈ T, (e l)⁺ / log l * log l = α + ∑ l ∈ T with 0 ≤ e l, e l := by
          rw [sum_filter, sum_congr rfl fun l hl ↦ h_cancel (hT l hl)]
          simp only [posPart_def, max_def'] -- `(e l)⁺` is `e l` if `0 ≤ e l`, and else `0`
      _ ≤ c := h_sum _ fun l hl ↦ hT l (mem_filter.1 hl).1

/-- If reals `e l` have sum at most `c` over every finite set of primes, and `y ι` has `l`-adic norm
at most `exp (e l)` under `ι.iso` for every pair `ι` of a prime `l = ι.prime` and an isomorphism
`ι.iso : ℂ ≃+* ℚ̄_l`, then the family `y` has height at most `c`: some `H ≠ 0`, `α` and `h l ≥ 0`
satisfy `|σ H| ≤ exp α` for all automorphisms `σ` of `ℂ`, `‖ι.iso (H * y ι)‖ ≤ l ^ h l` for all `ι`,
and `α + ∑ h l * log l ≤ c` over finite sets of primes. -/
lemma of_le {e : ℕ → ℝ} (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, e l ≤ c)
    (h_norm : ∀ ι : PrimePadicIso, ‖ι.iso (y ι)‖ ≤ exp (e ι.prime)) : HeightLe c y :=
  of_mul_le (α := 0) one_ne_zero (by simp) (by simpa using h_norm) (by simpa using h_sum)

end HeightLe

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FitTwistsExist
attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.adicFiltration
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# All data have regular families of m-fold twists

This file states the conclusion of the Selmer group argument.

* `New.exists_isRegularFamily`: for all data `D` there is a family of `m`-fold twists, one for each
  prime `ℓ` and isomorphism `ι : ℂ ≃ ℚ̄_ℓ`, that is regular (`New.Data.IsRegularFamily`): for the
  first `m` powers of its members the inverse ratios of `L`-values have height at most `D.x₁`, and
  the logarithms of the denominators of the projections to lifts sum over the primes to at most
  `D.denominatorBudget`.
* `New.Selmer.exists_mFoldTwist_hasDenominatorsLe`: the twist for one prime and one isomorphism.
* `New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial`: the lifts are spanned by forms that
  lift one of finitely many eigensystems, which do not depend on the twist.

Notions from other files:
* `New.Data.MFoldTwist`: a twist ϑ whose tame part ψ has ψ_wⁿ non-trivial for all places w in its
  set Q and 1 ≤ n ≤ m.
* `New.Data.IsNegligible`: nonnegative reals `e l` with `∑ e l log l ≤ x ^ C` over every finite set
  of primes, where `x = D.x` is the length of the prime sum, the smallest scale of the data.
* `New.Selmer.IsMainSummand`: an `ℓ`-adic Galois representation satisfies the local and global
  conditions `IsMainSummandLike` and, up to a twist and a string of characters, gives the traces of
  the representations attached to the lifts of a Hecke eigensystem, for all twists of a descent
  pair.
* `New.Selmer.DenominatorLe`: an operator `Λ` on a space `Z` of forms, with determinant of norm at
  least `exp (-(dim Z · r · β))` at `ι`, clears the denominators of the orthogonal projection to
  `Z`. Here `r` is the rank of the source of the lift.

## Relation to the literature

For each prime ℓ and each identification of the complex numbers with the algebraic closure of the
ℓ-adic numbers, there is a twist whose first m powers have few congruences. For these twists, the
denominators of projections to theta lifts and the divisibility of ratios of Hecke values sum over
all ℓ to a total that the heights afford. It is known that denominators of projections to lifts give
Selmer classes and that twisting lowers Selmer ranks. Related work: Prasanna, Integrality of a ratio
of Petersson norms, 2006 (after Ribet, 1976; Wiles); Klosin, Congruences among modular forms on
U(2,2) and the Bloch–Kato conjecture, 2009; Mazur–Rubin, Ranks of twists of elliptic curves, 2010.
-/

open _root_.GRHReadable.New _root_.GRHReadable.New.Selmer _root_.Submodule _root_.GRHReadable.New.Data _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Multiset _root_.GRHReadable.Finset _root_.Finset _root_.Real

/-- Summed over a finite set `T` of primes `l` with weights `log l`, the `l`-adic valuations of a
natural number `a` are at most `log b` for every natural number `b ≥ a`. -/
lemma New.Selmer.sum_padicValNat_mul_log_le (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) {a b : ℕ}
    (hab : a ≤ b) : ∑ l ∈ T, (padicValNat l a : ℝ) * log l ≤ log b :=
  calc ∑ l ∈ T, (padicValNat l a : ℝ) * log l = ∑ l ∈ T, a.factorization l * log l :=
      sum_congr rfl fun l hl ↦ by rw [a.factorization_def (hT l hl)]
    _ ≤ ∑ l ∈ T ∪ a.factorization.support, a.factorization l * log l := by
      grw [← T.subset_union_left]
    _ = log a := by
      rw [log_nat_eq_sum_factorization,
        Finsupp.sum_of_support_subset _ subset_union_right _ (by simp)]
    _ ≤ log b := by
      rw [← log_of_nat_eq_posLog, ← log_of_nat_eq_posLog]
      exact posLog_le_posLog (by linarith [a.cast_nonneg (α := ℝ)]) (Nat.cast_le.2 hab)

lemma New.Selmer.sum_half_pow_mul_log_le (T : Finset ℕ) :
    ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l ≤ 2 :=
  calc ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l ≤ ∑ l ∈ T, l * (1 / 2 : ℝ) ^ l :=
      sum_le_sum fun l _ ↦ by grw [log_le_self l.cast_nonneg, mul_comm]
    _ ≤ 1 / 2 / (1 - 1 / 2) ^ 2 :=
      sum_le_hasSum T (by simp) (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num))
    _ = 2 := by norm_num

/-- The numbers `twistError l D = (4 f + 3) r v_l(D.chosenGroupOrder) + 2⁻ˡ` are negligible with
the exponent `999`: with weights `log l` they sum to at most `D.x ^ 999` over every finite set of
primes. -/
lemma New.Selmer.isNegligible_twistError {P : Parameters} (D : Data P) :
    D.IsNegligible 999 fun l : ℕ ↦ twistError l D := by
  refine ⟨fun l ↦ NNReal.coe_nonneg _, fun T hT ↦ ?_⟩
  calc ∑ l ∈ T, (twistError l D : ℝ) * log l
      = (4 * D.f + 3) * D.r * ∑ l ∈ T, (padicValNat l D.chosenGroupOrder : ℝ) * log l +
          ∑ l ∈ T, (1 / 2 : ℝ) ^ l * log l := by
        simp [twistError, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    _ ≤ (4 * D.f + 3) * D.r * log D.chosenGroupOrder + 2 := by
        grw [sum_padicValNat_mul_log_le T hT le_rfl, sum_half_pow_mul_log_le T]
    _ ≤ D.x ^ 999 := D.le_of_hasLogBound

/-- The `l`-adic valuations of the class number of `U(1)` at the level `D.chosenLevel` (the number
of double cosets `StdClasses`) are negligible with the exponent `30`: with weights `log l` they sum
to at most `D.x ^ 30` over every finite set of primes. -/
lemma New.Selmer.isNegligible_padicValNat_card_stdClasses {P : Parameters} (D : Data P) :
    D.IsNegligible 30 fun l : ℕ ↦
      padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) := by
  refine ⟨fun l ↦ Nat.cast_nonneg _, fun T hT ↦ ?_⟩
  have h_classes : (Nat.card (StdClasses (n := Unit) D.chosenLevel) : ℝ) ≤ exp (D.x ^ 30) :=
    D.card_stdClasses_le_exp (D.principalLevel_le_chosenLevel (dvd_mul_right ..))
      (Fintype.card_unit.trans_le D.nat_le_of_hasLogBound)
  calc ∑ l ∈ T, (padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) : ℝ) * log l
      ≤ log (Nat.card (StdClasses (n := Unit) D.chosenLevel)) :=
        sum_padicValNat_mul_log_le T hT le_rfl
    _ ≤ D.x ^ 30 := (log_le_iff_le_exp (Nat.cast_pos.2 Nat.card_pos)).2 h_classes

/-- The number `clearingBound D l` is the bound for the exponent of `l` in the denominator of a
projection to lifts, per dimension and per unit of rank of the source: a sum of the local loss
`localDefectBound D l`, multiples of the twist and error terms, and the valuation of
`D.chosenGroupOrder`. The number of `StdClasses` at the level `D.chosenLevel` is the class number of
`U(1)` there. Summed over a finite set `T` of primes `l` with weights `log l`, the clearing bounds
and the `l`-adic valuations of this class number are at most
`D.denominatorBudget = D.errorUnit / (m k)`, for `m` the number of lifts and `k = r + 1 - m`. -/
lemma New.Selmer.sum_clearingBound_add_padicValNat_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, (clearingBound D l * log l +
      padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log l) ≤
        D.denominatorBudget := by
  -- the terms are the local loss and negligible numbers, and all are small against
  -- `denominatorBudget`
  calc _ = ∑ l ∈ T, (localDefectBound D l : ℝ) * log l +
        (1 + 2 * D.t) * ∑ l ∈ T, (twistError l D : ℝ) * log l +
        ∑ l ∈ T, (denominatorError D l).toReal * log l +
        ∑ l ∈ T, (padicValNat l D.chosenGroupOrder : ℝ) * log l +
        ∑ l ∈ T, (padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) : ℝ) * log l := by
        simp only [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        push_cast [clearingBound, ENNReal.coe_toNNReal_eq_toReal]
        ring
    _ ≤ 4 * 10 ^ 6 * exp 180 * (D.f * ((D.m : ℝ) / D.k) * D.b * D.logB) +
        (1 + 2 * D.t) * D.x ^ 999 + D.x ^ 4000 + log D.chosenGroupOrder + D.x ^ 30 := by
        grw [sum_localDefectBound_mul_log_le D T hT,
          (isNegligible_twistError D).sum_mul_log_le T hT,
          (isNegligible_denominatorError D).sum_mul_log_le T hT,
          sum_padicValNat_mul_log_le T hT (a := D.chosenGroupOrder) le_rfl,
          (isNegligible_padicValNat_card_stdClasses D).sum_mul_log_le T hT]
    _ ≤ D.denominatorBudget := D.le_of_hasLogBound

/-- **Twists with few congruences.** All data `D` have a regular family of `m`-fold twists `θ κ`,
one for each pair `κ` of a prime `ℓ` and an isomorphism `ℂ ≃ ℚ̄_ℓ`. The modulus of `θ κ` is prime to
`ℓ`. -/
lemma New.exists_isRegularFamily_oai {P : Parameters} (D : Data P) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ := by
  have h_twist (κ : PrimePadicIso) : ∃ τ : D.MFoldTwist, Nat.Coprime κ.1 τ.normQ ∧
      (∀ (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ‖κ.2 (p.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (twistError κ.1 D * log (κ.1 : ℕ))) ∧
      ∀ j : D.LiftIndex, D.HasDenominatorsLe κ.2 (τ.powTwist j) j
        (clearingBound D κ.1 * log (κ.1 : ℕ) +
          padicValNat κ.1 (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log (κ.1 : ℕ)) :=
    have : ThePrime κ.1 := ⟨⟩
    exists_mFoldTwist_hasDenominatorsLe D ⟨κ.2⟩
  choose θ h_coprime h_ratio h_denominators using h_twist
  -- it remains to sum the bounds over the primes
  have h_error (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) : ∑ l ∈ T, twistError l D * log l ≤ D.x₁ :=
    ((isNegligible_twistError D).sum_mul_log_le T hT).trans D.le_of_hasLogBound
  exact ⟨θ,
    { coprime := h_coprime
      height_le j p s hp := HeightLe.of_le h_error fun κ ↦ h_ratio κ j p s hp
      exists_denominator_bound j := ⟨_, sum_clearingBound_add_padicValNat_le D, fun κ ↦
        h_denominators κ j⟩ }⟩
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.exists_isRegularFamily_oai := @GRHReadable.New.exists_isRegularFamily_oai
