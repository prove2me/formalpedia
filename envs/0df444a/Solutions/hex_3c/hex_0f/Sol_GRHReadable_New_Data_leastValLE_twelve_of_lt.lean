-- Prove2me | solution 1 for GRHReadable.New.Data.leastValLE_twelve_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:08:35.936191+00:00
-- url     : https://prove2.me/submissions/82dd619e-b96d-4a4f-b2ed-fe6cc9b32faa

import Mathlib
import Definitions.hex_2a.hex_51.Def_GRHReadableT160
import Definitions.hex_51.hex_f7.Def_GRHReadableT161
import Definitions.hex_cd.hex_a7.Def_GRHReadableT166
import Definitions.hex_df.hex_80.Def_GRHReadableT167

section
-- module Solutions.GRHReadable.Lib.General.Algebra.SeriesCongruences
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Power series with prime power exponents, congruences and convergent sums

This file studies power series of the form `∑_{i ∈ I} z ^ p ^ i` and congruences between power
series modulo a constant `π`, with the facts on continuity and convergent sums that are needed to
work with such congruences.

## Main definitions and results

* `New.primePowerSeries`: the series `∑_{i ∈ I} z ^ p ^ i`.
* `New.primePowerSeries_even_pow`: in characteristic `p` the `p`-th power of `∑_{i even} z ^ p ^ i`
  is `∑_{i odd} z ^ p ^ i`.
* `New.exists_eq_pow_add_pow_of_coeff_mul_ne_zero`: a product of two series `∑_{i ∈ I} z ^ p ^ i`
  has only terms of the degrees `p ^ i + p ^ j`.
* `New.dvd_sum_pow_sub_sum`: for a prime `p` the `p ^ j`-th powers are additive modulo a divisor of
  `p`.
* `New.continuous_subst_of_constantCoeff_eq_zero`, `New.continuous_pderiv`: substitution of finitely
  many series without constant term and differentiation are continuous.
* `New.C_dvd_of_hasSum`: over the valuation ring of `ℂ_[p]` a convergent sum of power series
  divisible by `π` is divisible by `π`.

Power series carry the topology of coefficientwise convergence.

## Relation to the literature

Known result: elementary facts on power series in characteristic `p`.

Known result: elementary facts on formal power series with the topology of coefficientwise
convergence. Source: Bourbaki, Algebra II, Chapter IV.
-/

/-! ## Series with prime power exponents -/

/-! ## Congruences and infinite sums of power series -/

section SeriesCongruences

open _root_.MvPowerSeries _root_.MvPowerSeries.WithPiTopology

namespace New

variable {R σ τ ι : Type*} [CommRing R]

/-- Partial differentiation of power series is continuous in the topology of coefficientwise
convergence. -/
lemma continuous_pderiv [TopologicalSpace R] [IsTopologicalRing R] (y : σ) :
    Continuous (pderiv_p0 y : MvPowerSeries σ R → MvPowerSeries σ R) := by
  refine continuous_pi fun d ↦ ?_
  change Continuous fun F : MvPowerSeries σ R ↦ coeff d (pderiv_p0 y F)
  simp only [New.pderiv_p0, coeff_pderiv]
  exact (continuous_coeff R _).mul continuous_const

end New

end SeriesCongruences

/-! ## Congruences in one variable -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Divisibility.NormalForm
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Couplings and the normal form

* `New.coupling`, `New.couplingSum`, `New.HasNormalForm`: the couplings `Γ_e` and the normal form
  `F(ϖ z) = W exp (c_ϖ Ξ)` with `W` integral, `c_ϖ = ϖ ^ (p + 1) / p` and
  `Ξ = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`, for any rule that assigns partners to places.
* `New.HasNormalForm.rescale`: the normal form is kept, with other numbers `λ_{e j}`, under
  `z ↦ α z` with `α` integral; so its existence depends only on the valuation of `ϖ`
  (`New.HasNormalForm.exists_of_norm_eq`).
* `New.HasNormalForm.norm_coeff_subst_le_one`: if `F` has the normal form and `Z` is integral
  without constant term, then `F(ϖ Z)` is integral in degrees at most `B` if the couplings `Γ_e(Z)`
  with `e ∈ S`, `e ≤ log_p B` are divisible by some `π` with `‖c_ϖ π‖ ≤ p ^ (-1 / (p - 1))`.
* `New.HasNormalForm.of_dvd_sub`: it is enough to know the exponent modulo such a `π`.
* `New.dvd_pderiv_couplingSum_sub`: the derivatives of `Ξ` modulo `p`, if `0 ∉ S`. They are not
  needed for the divisibility bound, only for its sharpness.

## Notation

* `valRingCp p` is the valuation ring `𝒪` of `ℂ_[p]`; a series over it is called integral.
* `seriesToCp W` is the series `W` over `𝒪`, seen as a series over `ℂ_[p]`.
* `expSubst g` is the series `exp g`, for `g` without constant term.
* The variables `z_x` are indexed by pairs `x = (τ, i)` in `Φ × c`, for finite types `Φ` and `c`;
  the elements `τ` of `Φ` are called places.
-/

open _root_.MvPowerSeries _root_.MvPowerSeries.WithPiTopology _root_.IsLocalRing

namespace New

variable {p : ℕ} [Fact p.Prime] {Φ c : Type} [Fintype Φ] [Fintype c]

variable {S : Set ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]} {l : ℕ → ℕ → valRingCp p}
  {F : MvPowerSeries (Φ × c) ℂ_[p]}

variable [DecidableEq Φ] [DecidableEq c]

/-- The derivatives of a `p ^ e`-th power vanish modulo `p`, for `e > 0`. -/
lemma dvd_pderiv_pow_pow {σ : Type} (G : MvPowerSeries σ (valRingCp p)) {e : ℕ} (he : e ≠ 0)
    (y : σ) : C (p : valRingCp p) ∣ pderiv_p1 y (G ^ p ^ e) := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, Nat.cast_pow, map_natCast]
  exact (dvd_pow_self _ he).mul_right _

/-- For `e > 0`, only the linear factors of the coupling
`Γ_e = coupling pr e = ∑_{(τ, i)} z_(τ,i) ^ p ^ e * z_(pr e τ, i)` have a derivative modulo `p`:
`∂Γ_e / ∂z_y` is congruent to `partnerPowerSum pr e y`, the sum of the `z_x ^ p ^ e` over the
`x = (τ, i)` whose partner `(pr e τ, i)` is `y`. -/
lemma dvd_pderiv_coupling_sub {e : ℕ} (he : e ≠ 0) (y : Φ × c) :
    C (p : valRingCp p) ∣ pderiv_p1 y (coupling pr e) - partnerPowerSum pr e y := by
  classical
  rw [coupling, map_sum, partnerPowerSum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x _ ↦ ?_
  have h_linear : X x ^ p ^ e * pderiv_p1 y (X (pr e x.1, x.2)) =
      if (pr e x.1, x.2) = y then X (R := valRingCp p) x ^ p ^ e else 0 := by
        simp [pderiv_X, Pi.single_apply]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_linear, add_sub_cancel_left]
  exact (dvd_pderiv_pow_pow (X x) he y).mul_left _

/-- If `y` is the partner of `x` for `e`, then `z_x ^ p ^ e` has coefficient `1` in
`partnerPowerSum pr e y`. -/
lemma coeff_partnerPowerSum_self (e : ℕ) (x : Φ × c) :
    coeff (.single x (p ^ e)) (partnerPowerSum (p := p) pr e (pr e x.1, x.2)) = 1 := by
  classical
  simp [partnerPowerSum, coeff_X_pow,
    Finsupp.single_left_inj (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]

/-- The only monomials of `partnerPowerSum pr e y` are the `z_x ^ p ^ e` with `y` the partner of
`x` for `e`. -/
lemma exists_single_of_coeff_partnerPowerSum_ne_zero {e : ℕ} {y : Φ × c} {d : Φ × c →₀ ℕ}
    (h_ne : coeff d (partnerPowerSum (p := p) pr e y) ≠ 0) :
    ∃ x : Φ × c, (pr e x.1, x.2) = y ∧ d = .single x (p ^ e) := by
  classical
  rw [partnerPowerSum, map_sum] at h_ne
  obtain ⟨x, hx, h_coeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_ne
  exact ⟨x, (Finset.mem_filter.1 hx).2, by simpa [coeff_X_pow] using h_coeff⟩

/-- The series `partnerPowerSum pr e y` has order at least `p ^ e`. -/
lemma le_order_partnerPowerSum (e : ℕ) (y : Φ × c) :
    ((p ^ e : ℕ) : ℕ∞) ≤ (partnerPowerSum (p := p) pr e y).order := by
  refine le_order fun d hd ↦ by_contra fun h_ne ↦ ?_
  obtain ⟨x, -, rfl⟩ := exists_single_of_coeff_partnerPowerSum_ne_zero h_ne
  simp at hd

/-- The sum `∑_{e ∈ S} λ_{e 0} * partnerPowerSum pr e y`, where `λ_{e 0} = l e 0` and
`partnerPowerSum pr e y` is the sum of the `z_x ^ p ^ e` over the `x = (τ, i)` with partner
`(pr e τ, i) = y`, converges, as the term `e` has order at least `p ^ e`. -/
lemma summable_smul_partnerPowerSum (y : Φ × c) :
    Summable fun e : S ↦ l e 0 • partnerPowerSum (p := p) pr e y := by
  refine summable_of_finite_order_le fun n ↦ ?_
  refine ((Set.finite_Iic n).preimage Subtype.val_injective.injOn).subset fun e he ↦ ?_
  have h_le : ((p ^ (e : ℕ) : ℕ) : ℕ∞) ≤ n :=
    ((le_order_partnerPowerSum e y).trans le_order_smul).trans he
  exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le.trans (Nat.cast_le.1 h_le)

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If `0 ∉ S`, then
modulo `p` only the linear factors in the terms `j = 0` count in the derivatives:
`∂Ξ / ∂z_y ≡ ∑_{e ∈ S} λ_{e 0} * partnerPowerSum pr e y`. -/
lemma dvd_pderiv_couplingSum_sub (hS : 0 ∉ S) (y : Φ × c) :
    C (p : valRingCp p) ∣
      pderiv_p1 y (couplingSum S pr l) - ∑' e : S, l e 0 • partnerPowerSum pr e y := by
  have h_deriv :
      HasSum (fun x : S × ℕ ↦ pderiv_p1 y (l x.1 x.2 • coupling pr x.1 ^ p ^ x.2))
        (pderiv_p1 y (couplingSum S pr l)) :=
    hasSum_couplingSum.map (pderiv_p1 y).toLinearMap (continuous_pderiv y)
  -- The second sum, written over the pairs `(e, j)` with zero terms for `j > 0`.
  have h_main : HasSum (fun x : S × ℕ ↦ if x.2 = 0 then l x.1 0 • partnerPowerSum pr x.1 y else 0)
      (∑' e : S, l e 0 • partnerPowerSum (p := p) pr e y) := by
    refine ((Prod.mk_left_injective 0).hasSum_iff fun x hx ↦ ite_eq_right fun hj : x.2 = 0 ↦
      hx ⟨x.1, Prod.ext rfl hj.symm⟩).1 ?_
    simpa [Function.comp_def] using (summable_smul_partnerPowerSum y).hasSum
  refine C_dvd_of_hasSum (h_deriv.sub h_main) ?_
  rintro ⟨⟨e, he⟩, _ | j⟩
  · simpa [← smul_sub, smul_eq_C_mul, ← mul_sub] using
      (dvd_pderiv_coupling_sub (ne_of_mem_of_not_mem he hS) y).mul_left (C (l e 0))
  · rw [ite_eq_right j.succ_ne_zero, sub_zero, Derivation.map_smul, smul_eq_C_mul]
    exact (dvd_pderiv_pow_pow _ j.succ_ne_zero y).mul_left _

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If `0 ∉ S`, then
modulo the maximal ideal of `valRingCp p` the coefficients of `∂Ξ / ∂z_y` are those of
`∑_{e ∈ S} λ_{e 0} * partnerPowerSum pr e y`. -/
lemma residue_coeff_pderiv_couplingSum_eq (hS : 0 ∉ S) (y : Φ × c) (d : Φ × c →₀ ℕ) :
    residue (valRingCp p) (coeff d (pderiv_p1 y (couplingSum S pr l))) =
      residue (valRingCp p) (∑' e : S, l e 0 * coeff d (partnerPowerSum pr e y)) := by
  have h_sum : ∑' e : S, l e 0 * coeff d (partnerPowerSum pr e y) =
      coeff d (∑' e : S, l e 0 • partnerPowerSum pr e y) :=
    (hasSum_iff_hasSum_coeff.1 (summable_smul_partnerPowerSum y).hasSum d).tsum_eq
  obtain ⟨a, ha⟩ : (p : valRingCp p) ∣ coeff d (pderiv_p1 y (couplingSum S pr l)) -
      ∑' e : S, l e 0 * coeff d (partnerPowerSum pr e y) := by
    simpa only [h_sum, ← map_sub] using
      C_dvd_iff_forall_dvd_coeff.1 (dvd_pderiv_couplingSum_sub hS y) d
  rw [sub_eq_iff_eq_add'] at ha
  simp only [ha, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. Let `0 ∉ S` and
`e ∈ S`, and let `y = (pr e τ, i)` be the partner of `x = (τ, i)` for `e`. Modulo the maximal ideal
of `valRingCp p`, the coefficient of the one monomial `z_x ^ p ^ e` in `∂Ξ / ∂z_y` is `λ_{e 0}`. -/
lemma residue_coeff_pderiv_couplingSum (hS : 0 ∉ S) {e : ℕ} (he : e ∈ S) (x : Φ × c) :
    residue (valRingCp p)
        (coeff (.single x (p ^ e)) (pderiv_p1 (pr e x.1, x.2) (couplingSum S pr l))) =
      residue (valRingCp p) (l e 0) := by
  have h_zero (e' : S) (h_ne : e' ≠ ⟨e, he⟩) :
      coeff (.single x (p ^ e)) (partnerPowerSum (p := p) pr e' (pr e x.1, x.2)) = 0 := by
    by_contra h_ne_zero
    obtain ⟨x', -, h_eq⟩ := exists_single_of_coeff_partnerPowerSum_ne_zero h_ne_zero
    have h_pow : p ^ (e' : ℕ) = p ^ e := by
      rw [← Finsupp.degree_single x (p ^ e), h_eq, Finsupp.degree_single]
    exact h_ne (Subtype.ext (Nat.pow_right_injective (Fact.out : p.Prime).two_le h_pow))
  rw [residue_coeff_pderiv_couplingSum_eq hS, tsum_eq_single ⟨e, he⟩ fun e' h_ne ↦ by
    simp [h_zero e' h_ne], coeff_partnerPowerSum_self, mul_one]

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If `0 ∉ S`, then
modulo the maximal ideal of `𝒪 = valRingCp p` the series `∂Ξ / ∂z_y` has only monomials
`z_x ^ p ^ e` with `e ∈ S` and `y = (pr e τ, i)` the partner of `x = (τ, i)` for `e`. -/
lemma exists_eq_single_of_residue_coeff_pderiv_ne_zero (hS : 0 ∉ S) {y : Φ × c} {d : Φ × c →₀ ℕ}
    (h_ne : residue (valRingCp p) (coeff d (pderiv_p1 y (couplingSum S pr l))) ≠ 0) :
    ∃ e ∈ S, ∃ x : Φ × c, (pr e x.1, x.2) = y ∧ d = .single x (p ^ e) := by
  by_contra h_none
  have h_zero (e : S) : coeff d (partnerPowerSum (p := p) pr e y) = 0 :=
    by_contra fun he ↦ h_none ⟨e, e.property, exists_single_of_coeff_partnerPowerSum_ne_zero he⟩
  simp [residue_coeff_pderiv_couplingSum_eq hS, h_zero] at h_ne

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.TightFrames
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.hasLogBound_add _root_.GRHReadable.New.Data.hasLogBound_mul _root_.GRHReadable.New.Data.hasLogBound_natCast _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealAHAddLogBLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHReadable.New.Data.instHasLogBoundCastRealCeilIteEqBoolTrueOfHasLogUpperHAddAbsOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealHAddNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHMulNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHPowNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundCastRealLevelPrimeHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealNMHAddHMulOfScientificTrueLogXIteEqBoolOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTowerDegTowerExpHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundExp _root_.GRHReadable.New.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatOfNatTowerExp _root_.GRHReadable.New.Data.instHasLogBoundLogBLog _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundLogX₁Log _root_.GRHReadable.New.Data.instHasLogBoundOfNatReal _root_.GRHReadable.New.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundPiIteRealEqBoolTrueOfNat _root_.GRHReadable.New.Data.instHasLogBoundSqrtHDivRealOfNat _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHReadable.New.Data.instHasLogUpperAbsReal _root_.GRHReadable.New.Data.instHasLogUpperCastRealCardΦOfF _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperCastRealTowerExpLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperConstantBoundLogLogB _root_.GRHReadable.New.Data.instHasLogUpperHSubRealHAddMaxOfNat _root_.GRHReadable.New.Data.instHasLogUpperInvRealNegOfHasLogLower _root_.GRHReadable.New.Data.instHasLogUpperLogCastRealFactorialOfHMul _root_.GRHReadable.New.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHReadable.New.Data.instHasLogUpperLogHPowRealNatOfHMulCast _root_.GRHReadable.New.Data.instHasLogUpperSumRealHAddOfCastCard _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.k_pos _root_.GRHReadable.New.Data.piMBar_ne_zero _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.jetScale_ne_zero _root_.GRHReadable.New.Parameters.vacuumScale_ne_zero _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Scale of theta Taylor series, tight frames, jet series along lines

Let `P` be parameters, `d = P.d` and `K = ℚ(i√d)`. The file fixes the scale at which Taylor series
of theta functions are taken, and it builds theta functions from tight frames. For a space `V` with
all signs `1` and `f` in `New.Space.finitePart`, the function `New.Space.entireTheta f` is entire on
`ℂ^(places × n)`. A tight frame of length `M` is a finite family of vectors `y` of the lattice `𝔞₀`,
counted with multiplicities, such that `∑ y, (y† z) y = M z` for all `z` in `ℂ^places`, where `y`
stands for the vector of its images `τ y` under the CM type and `y† z = ∑ τ, conj (τ y) * z τ`.

## Main definitions and results

* `New.Parameters.areaScale` is `√(2π / √d)`, and `New.Parameters.periodFactor` is `vacuumRoot`
  divided by the unit of `New.CMLattice.chowla_selberg`.
* `New.Parameters.jetScale`: the scale `periodFactor * areaScale / cmPeriod`.
* `New.Parameters.isTightFrame_pow`: the powers of a primitive `q₁`-th root of unity are a tight
  frame of length `q₁`.
* `New.Space.taylor_line_eq_subst_jetSeries`: the Taylor series of `z ↦ entireTheta f (a • z)` on
  the line spanned by a vector `v` is the restriction of `jetSeries V a f`.
* `New.Parameters.IsResolutionProduct`: the theta functions of the rational translates of a vector
  are products of translated entire functions of linear forms; `IsResolutionProduct.theta_translate`
  and `IsResolutionProduct.jetSeries_translate` give their theta values and Taylor series.
* `New.Parameters.exists_isResolutionProduct_of_isTightFrame`: a product of monomial sections,
  pulled back along a tight frame, is the theta function of a vector with integral values.

Notions from other files:
* `New.Parameters`: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with
  `d ≡ q₀/2 - 1 mod q₀`. The CM field `E = P.E s` is generated over `K` by a primitive `q₁`-th root
  of unity `ζ`, `q₁ = P.q₁ s`, and `Φ τ : E →+* ℂ` is the embedding of its CM type at the infinite
  place `τ`.
* `New.finiteImage`: for a family `γ` in `E`, the finite adeles `α⁻¹ γ k`, with `α = P.α s` the
  idele of the fractional ideal `𝔞₀`; so `finiteImage id y ∈ Ô E` says that `y` lies in
  `𝔞₀ = E ∩ α Ô`.
* `New.PadicPlace`: a `p`-adic place of `ℂ`, that is, a ring homomorphism `ιₚ : ℂ →+* ℂ_[p]`.
* `New.Space.entireTheta`: for `f` in the space `𝒮 V` of a hermitian space `V`, the function
  `y ↦ θ(ϱ(y) f) exp(|y|²/2)` of a real vector `y` in Fock coordinates, with `θ` the theta
  functional `V.θ` and `ϱ` the Heisenberg representation `V.ϱ`.
* `finVec x`: the adelic vector with finite part `α x` and real part zero. So
  `V.ϱ (finVec (finiteImage γ)) f` is the translate of `f` by the finite image of `γ`.
* `New.CMLattice`: a lattice `C.Λ` in `ℂ`, stable under the integers of `K`, with a marked point of
  order two. Its hermitian form is `C.hermitianForm l z = (π / A) * conj l * z`, with `A = C.area`
  the area of a period parallelogram, and `C.twistedTranslate m l g` is the translate
  `z ↦ g (z + l)` times the Gaussian factor of the form `m • C.hermitianForm`. A section of degree
  `m` is multiplied by `C.multiplier l ^ m` under this translation for `l` in `C.Λ`, where
  `C.multiplier l` is a number of absolute value one.
* `pullForm φ B`: the pull-back `(u, v) ↦ B (φ u) (φ v)` of a form along a linear map `φ`.
* `New.Space.jetSeries`: the series whose coefficient of `z ^ k` is `a ^ |k| / k!` times the theta
  functional of `v ⊗ f`, where `v` is the Fock vector of the monomial `z ^ k`.

## Relation to the literature

A product of monomial sections of a CM curve, pulled back along a tight frame at scale `a / δ̄`, for
an integer `δ` of `K` and a point `a` of the lattice of the curve, is the theta function of a vector
of the finite part, by Fourier inversion. The theta value and the jet series of each rational
translate are the products of those of the translated sections. The values of the vector are
products of torsion values of monomials, so they are integral at every `p`-adic place. Eutactic
stars (sets of vectors that form a tight frame), the isogeny formula for theta functions and
integrality via torsion values are known from the literature. Related work: Conway–Sloane,
Low-dimensional lattices V, 1989; Finis, Divisibility of anticyclotomic L-functions and theta
functions with CM, 2006; Mumford, On the equations defining abelian varieties I, 1966.
-/

noncomputable section

/-! ## The CM curve and the constants fixing the scale -/

/-!
## The lattice `𝔞₀` and the powers of `ζ`

The ideal `𝔞₀ conj 𝔞₀` is the inverse different of `E / K`. In comments `α` is the idele of `𝔞₀`,
and `P'(ζ)` is `relDifferentGen`, the value at `ζ` of the derivative of the `q₁`-th cyclotomic
polynomial, which generates the different.
-/

section TightFrameExists

open _root_.GRHReadable.Finset _root_.Finset _root_.ComplexConjugate _root_.NumberField

namespace New

namespace Parameters

variable {P : Parameters} {s p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

/-- For `y` in `𝔞₀` (that is, `α⁻¹ y` is an integral adele) the coefficients
`periodFactor * conj (τ y)` of the linear form `z ↦ periodFactor * y† z` are integral at the
`p`-adic place `ιₚ` of `ℂ`. -/
lemma norm_periodFactor_mul_conj_le_one {y : P.E s} (hy : finiteImage id y ∈ Ô (P.E s))
    (τ : P.Φ s) : ‖ιₚ (P.periodFactor s * conj (Φ τ y))‖ ≤ 1 := by
  -- The left side is the absolute value of `α⁻¹ y` at the place of `weightEmbedding ιₚ τ`.
  simpa [finiteImage_id_eq_inv_alpha_mul, norm_iota_periodFactor τ, starRingEnd_apply y] using
    norm_adeleExtension_le_one (weightEmbedding ιₚ τ) hy

end Parameters

end New

end TightFrameExists

/-!
## Jet series as Taylor series along lines

`New.taylorAtZero g` is the Taylor series at `0` of `g : ℂ → ℂ`, and `New.linearSeries μ` is the
linear form `∑ p, μ p * X p`. The space `V.finitePart` is spanned by the translates of the vacuum
under the finite Heisenberg operators.
-/

/-!
## Vectors built from sections along a tight frame

Fourier inversion turns a product of monomial sections into the theta function of a vector.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Sharpness.LeastValuation
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Least valuations of coefficients of theta products

The file bounds the least valuation `val_n(ν)` of a coefficient of degree `ν` in a product
`∏ (H_c Θ)(z_c)` over `n` copies of the variables.

The imported notions used in the statements are:

* `CMLattice d`: a lattice in `ℂ`, with a marked point `t` of order two and normalized at `t`, that
  is stable under the ring of integers of `ℚ(√-d)` if `d ≠ 0`. The results that need `d` to be a
  prime with `d ≡ 7 (mod 8)` assume `PrimeSevenModEight d`. Its function `C.θ` is the twisted
  translate by `t` of the sigma function with value `1` at `0`, and `C.translatedY` is an affine
  combination of `℘'(z + t)` and `℘(z + t)`.
* `PadicPlace p`: a ring homomorphism `ιₚ : ℂ →+* ℂ_[p]`. By `taylorVia ιₚ f` is meant the Taylor
  series of `f` at `0` with `ιₚ` applied to the coefficients.
* `C.thetaProd μ m`: the series `Θ = ∏ θ(μ_j z) ^ m j`, where `θ` is the Taylor series of `C.θ`
  and the `μ_j` are linear forms over `ℂ_p`.
* `C.multiSeriesRing μ`: the ring of integral power series in the series `y(μ_j z)`, where `y` is
  the Taylor series of `C.translatedY`.
* `varpiValuation d p`: the number `ρ_p`, equal to `1 / (p - 1)`, `1 / (p² - 1)`, `1 / (2 p - 2)`
  when `p` is split, inert, ramified in `ℚ(√-d)`. A scaling of valuation at least `ρ_p` makes the
  series in `y` integral.
* `gammaPrime d p`: the rate `γ_p = 1 / (p - 1) - ρ_p`.

## Main definitions and results

* `New.CMLattice.LeastValLE`: the relation `val_n(ν) ≤ r` for the least valuation of a coefficient
  of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies of the variables.
* `New.CMLattice.LeastValLE.add`, `New.CMLattice.leastValLE_of_copySubst`: the two rules, for
  products and for integral substitutions.
* `New.CMLattice.scaledThetaProd`: the product `∏ Θ(δ_c z)` of scaled copies of `Θ`.
* `New.CMLattice.exists_scaledThetaProd_mem_mul_eq_one`: six scaled copies of `Θ` multiply to a unit
  of the ring of integral series in the `y(μ_j z)`.
* `New.CMLattice.leastValLE_of_unit_coefficients`, `New.CMLattice.leastValLE_zero_of_span`: two
  bounds for `val₆` in all degrees, when one form has unit coefficients and when integral
  combinations of the forms give the coordinates up to a unit.
-/

/-!
## Least valuations of coefficients of theta products

For suitable scales in `ℤ_p` whose squares add up to zero, the product of six scaled copies of `Θ`
is a unit of the ring of integral series in the `y(μ_j z)`.
-/

section LeastValuation

open _root_.MvPowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

namespace New

section LowestTerm
variable {X R : Type} [CommRing R]

/-- The lowest term of a product is the product of the lowest terms: if `f` has lowest term
`c * z ^ D` and `g` has lowest term `d * z ^ D'` for the weights `w`, then `f * g` has lowest term
`(c * d) * z ^ (D + D')`. -/
lemma IsLowestTerm.mul {w : X → ℕ} {f g : MvPowerSeries X R} {D D' : X →₀ ℕ} {c d : R}
    (hf : IsLowestTerm w f D c) (hg : IsLowestTerm w g D' d) :
    IsLowestTerm w (f * g) (D + D') (c * d) := by
  classical
  intro e he
  -- Compare the coefficients of the two products at `e` term by term, over all `x + y = e`.
  rw [← monomial_mul_monomial, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ hxy ↦ ?_
  obtain rfl : x + y = e := mem_antidiagonal.1 hxy
  rw [map_add, map_add] at he
  by_cases hx : x.weight w ≤ D.weight w
  · by_cases hy : y.weight w ≤ D'.weight w
    · rw [hf x hx, hg y hy]
    · -- `y` is heavier than `D'`, so `x` is lighter than `D` and both first factors vanish.
      rw [hf x hx, coeff_monomial_ne (by grind : x ≠ D), zero_mul, zero_mul]
  · -- `x` is heavier than `D`, so `y` is lighter than `D'` and both second factors vanish.
    rw [hg y (by omega), coeff_monomial_ne (by grind : y ≠ D'), mul_zero, mul_zero]

end LowestTerm

/-- If each factor `f i` has lowest term `c i * z ^ α i` for the weights `w`, then the product of
the `f i` has lowest term `(∏ c i) * z ^ (∑ α i)`. -/
lemma IsLowestTerm.prod {X R ι : Type} [Fintype X] [CommRing R] {w : X → ℕ} {s : Finset ι}
    {f : ι → MvPowerSeries X R} {α : ι → X →₀ ℕ} {c : ι → R}
    (hf : ∀ i ∈ s, IsLowestTerm w (f i) (α i) (c i)) :
    IsLowestTerm w (∏ i ∈ s, f i) (∑ i ∈ s, α i) (∏ i ∈ s, c i) := by
  induction s using cons_induction with
  | empty => simp [IsLowestTerm]
  | cons i s hi ih =>
    simp only [prod_cons, sum_cons]
    exact (hf i (mem_cons_self i s)).mul (ih fun j hj ↦ hf j (mem_cons_of_mem hj))

/-- If `f` has lowest term `c * z ^ α`, then `f ^ k` has lowest term `c ^ k * z ^ (k • α)`. -/
lemma IsLowestTerm.pow {X R : Type} [Fintype X] [CommRing R] {w : X → ℕ} {f : MvPowerSeries X R}
    {α : X →₀ ℕ} {c : R} (hf : IsLowestTerm w f α c) (k : ℕ) :
    IsLowestTerm w (f ^ k) (k • α) (c ^ k) := by
  simpa using IsLowestTerm.prod (s := range k) fun _ _ ↦ hf

section copySubst
variable {X K R : Type} [Fintype X] [Fintype K] [CommRing R]

lemma hasSubst_sum_smul_X (a : K → R) :
    HasSubst fun x : X ↦ ∑ k : K, a k • (MvPowerSeries.X (x, k) : MvPowerSeries (X × K) R) :=
  hasSubst_of_constantCoeff_zero (by simp)

lemma copySubst_apply (a : K → R) (F : MvPowerSeries X R) :
    copySubst a F = F.subst fun x : X ↦ ∑ k : K, a k • MvPowerSeries.X (x, k) :=
  substAlgHom_apply _ F

/-- The chain rule: the derivative of `F (∑ a_l z_l)` in the `k`-th copy of the variable `x` is
`a_k` times `(∂_x F) (∑ a_l z_l)`. -/
lemma pderiv_copySubst (a : K → R) (F : MvPowerSeries X R) (x : X) (k : K) :
    _root_.MvPowerSeries.pderiv _ (x, k) (copySubst a F) = a k • copySubst a (_root_.MvPowerSeries.pderiv _ x F) := by
  classical
  have h_form (y : X) : _root_.MvPowerSeries.pderiv _ (x, k) (∑ k' : K, a k' • MvPowerSeries.X (y, k')) =
      if y = x then a k • (1 : MvPowerSeries (X × K) R) else 0 := by
    simp [pderiv_X, Pi.single_apply, Prod.ext_iff, ite_and]
  -- `-map_sum`: the derivative of each linear form is rewritten as a whole by `h_form`
  simp [copySubst_apply, pderiv_subst (hasSubst_sum_smul_X a), h_form, -map_sum]

/-- The substitution of copies commutes with a change of coefficients along a ring map. -/
lemma map_copySubst {S : Type} [CommRing S] (f : R →+* S) (a : K → R) (F : MvPowerSeries X R) :
    map f (copySubst a F) = copySubst (fun k : K ↦ f (a k)) (map f F) := by
  rw [copySubst_apply, copySubst_apply, map_subst (hasSubst_sum_smul_X a)]
  simp [smul_eq_C_mul]

/-- Setting all copies but the `k`-th to zero turns `F (∑ a_l z_l)` into `F (a_k z)`. -/
lemma killCompl_copySubst (a : K → R) (F : MvPowerSeries X R) (k : K) :
    killCompl (Function.Embedding.sectL X k) (copySubst a F) = rescale (fun _ : X ↦ a k) F := by
  have h_form (x : X) : killCompl (Function.Embedding.sectL X k)
      (∑ k' : K, a k' • MvPowerSeries.X (x, k')) = a k • MvPowerSeries.X (R := R) x := by
    rw [map_sum, sum_eq_single_of_mem k (mem_univ k), map_smul]
    · exact congrArg (a k • ·) (killCompl_X x)
    exact fun k' _ hk' ↦ by simp [killCompl_X_eq_zero, Prod.ext_iff, hk'.symm]
  ext d
  -- Both coefficients are sums over the monomials of `F`; compare them term by term.
  rw [coeff_killCompl, copySubst_apply, coeff_subst (hasSubst_sum_smul_X a), rescale_eq_subst,
    coeff_subst (HasSubst.smul_X _)]
  refine finsum_congr fun n ↦ ?_
  simp only [← coeff_killCompl, map_finsuppProd, map_pow, h_form, Pi.smul_apply']

/-- Scaling all variables by `r` commutes with the substitution of copies: both composites send
`F` to `F (∑ r a_k z_k)`. -/
lemma rescale_copySubst (a : K → R) (r : R) (F : MvPowerSeries X R) :
    rescale (fun _ : X × K ↦ r) (copySubst a F) = copySubst a (rescale (fun _ : X ↦ r) F) := by
  rw [copySubst_apply, copySubst_apply, rescale_eq_subst, rescale_eq_subst,
    subst_comp_subst_apply (hasSubst_sum_smul_X a) (HasSubst.smul_X _),
    subst_comp_subst_apply (HasSubst.smul_X _) (hasSubst_sum_smul_X a)]
  congr 1
  funext x
  -- both sides are the linear form `∑ r a_k z_k`
  trans ∑ k : K, r • a k • (MvPowerSeries.X (x, k) : MvPowerSeries (X × K) R)
  · simp only [← coe_substAlgHom (HasSubst.smul_X _), map_sum, map_smul, substAlgHom_X,
      Pi.smul_apply', smul_comm r]
  · simp [← coe_substAlgHom (hasSubst_sum_smul_X a), smul_sum,
      hasSubst_of_constantCoeff_zero]

/-- The exponent `γ.mapDomain Prod.fst` adds up the copies of each variable in `γ`. -/
lemma mapDomain_fst_apply (γ : X × K →₀ ℕ) (x : X) :
    γ.mapDomain Prod.fst x = ∑ k : K, γ (x, k) := by
  classical simp [Finsupp.mapDomain, Finsupp.sum_fintype, Finsupp.single_apply,
    Fintype.sum_prod_type]

/-- For `γ : X × K →₀ ℕ`, let `γ.mapDomain Prod.fst` be the exponent on `X` that adds up `γ (x, k)`
over `k`. Then `∏ x, (γ.mapDomain Prod.fst x)!` is `∏ y, (γ y)!` times the product over `x` of the
multinomial coefficients of the exponents `γ (x, k)`, `k : K`. -/
lemma prod_factorial_mapDomain_fst (γ : X × K →₀ ℕ) :
    ∏ x : X, (γ.mapDomain Prod.fst x)! =
      (∏ y : X × K, (γ y)!) * ∏ x : X, multinomial univ fun k : K ↦ γ (x, k) := by
  simp only [mapDomain_fst_apply, ← multinomial_spec, Fintype.prod_prod_type, prod_mul_distrib]

/-- Let `δ` be the exponent that adds up the copies of each variable in `γ`. Then `γ!` times the
coefficient of `z ^ γ` in `F (∑ a_k z_k)` is `a ^ γ` times `δ!` times the coefficient of `z ^ δ`
in `F`. -/
lemma prod_factorial_mul_coeff_copySubst (a : K → R) (F : MvPowerSeries X R) (γ : X × K →₀ ℕ) :
    (∏ y : X × K, ((γ y)! : R)) * coeff γ (copySubst a F) =
      (∏ y : X × K, a y.2 ^ γ y) * (∏ x : X, ((γ.mapDomain Prod.fst x)! : R)) *
        coeff (γ.mapDomain Prod.fst) F := by
  classical
  -- Apply the chain rule along `z ^ γ`.
  -- `jet R P F` is `P(∂)F(0)`, and `linSubst M` substitutes `∑ M x y • z_x` for the variable `y`.
  set δ : X →₀ ℕ := γ.mapDomain Prod.fst with hδ
  let M : Matrix X (X × K) R := fun x y ↦ if y.1 = x then a y.2 else 0
  have h_subst : copySubst a F = F.subst fun x : X ↦ linearSeries (M x) := by
    simp [copySubst, linearSeries, M, Fintype.sum_prod_type, ite_smul]
  have h_monomial : linSubst M (.monomial γ 1) = .monomial δ (∏ y : X × K, a y.2 ^ γ y) := by
    simp [linSubst, M, MvPolynomial.monomial_eq, Finsupp.prod_fintype, ite_smul, hδ,
      mapDomain_fst_apply, MvPolynomial.smul_eq_C_mul, mul_pow, prod_mul_distrib,
      Fintype.prod_prod_type, prod_pow_eq_pow_sum]
  calc _ = jet R (.monomial γ 1) (copySubst a F) := by simp [jet_monomial, Finsupp.prod_fintype]
    _ = jet R (.monomial δ (∏ y : X × K, a y.2 ^ γ y)) F := by
      rw [h_subst, jet_subst_linearSeries, h_monomial]
    _ = (∏ y : X × K, a y.2 ^ γ y) * (∏ x : X, ((δ x)! : R)) * coeff δ F := by
      simp [jet_monomial, Finsupp.prod_fintype, mul_assoc]

/-- Over a domain of characteristic zero, the coefficient of `z ^ γ` in `F (∑ a_k z_k)` is `a ^ γ`
times a product of multinomial coefficients times the coefficient of `F` whose exponent adds up the
copies of each variable in `γ`. -/
lemma coeff_copySubst [IsDomain R] [CharZero R] (a : K → R) (F : MvPowerSeries X R)
    (γ : X × K →₀ ℕ) :
    coeff γ (copySubst a F) = (∏ y : X × K, a y.2 ^ γ y) *
      (∏ x : X, multinomial univ fun k : K ↦ γ (x, k) : ℕ) * coeff (γ.mapDomain Prod.fst) F := by
  have h_factorial : (∏ x : X, ((γ.mapDomain Prod.fst x)! : R)) = (∏ y : X × K, ((γ y)! : R)) *
      (∏ x : X, multinomial univ fun k : K ↦ γ (x, k) : ℕ) :=
    mod_cast congrArg (Nat.cast (R := R)) (prod_factorial_mapDomain_fst γ)
  refine mul_left_cancel₀ (a := ∏ y : X × K, ((γ y)! : R))
    (by simp [prod_ne_zero_iff, factorial_ne_zero]) ?_
  rw [prod_factorial_mul_coeff_copySubst, h_factorial]
  ring

/-- A coefficient of `F (∑ a_k z_k)` with integral `a_k` is at most as large as the coefficient of
`F` of the same degree, of which it is an integral multiple. The degree of the exponent `γ` adds up
the copies of each variable. -/
lemma norm_coeff_copySubst_le {p : ℕ} [Fact p.Prime] {a : K → ℂ_[p]} (ha : ∀ k : K, ‖a k‖ ≤ 1)
    (F : MvPowerSeries X ℂ_[p]) (γ : X × K →₀ ℕ) :
    ‖coeff γ (copySubst a F)‖ ≤ ‖coeff (γ.mapDomain Prod.fst) F‖ := by
  rw [coeff_copySubst, norm_mul, norm_mul, norm_prod]
  refine mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (IsUltrametricDist.norm_natCast_le_one _ _))
  exact prod_le_one (fun _ _ ↦ by positivity) fun y _ ↦ by simpa using pow_le_one₀ (norm_nonneg _) (ha y.2)

end copySubst

/-- Every `p`-adic integer is a sum of four squares, by Lagrange's theorem and compactness. -/
lemma padicInt_sum_four_squares {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    ∃ a : Fin 4 → ℤ_[p], ∑ i : Fin 4, a i ^ 2 = x := by
  -- The range of the sum of four squares is closed and contains the dense set of naturals.
  change x ∈ Set.range fun a : Fin 4 → ℤ_[p] ↦ ∑ i : Fin 4, a i ^ 2
  refine PadicInt.denseRange_natCast.induction_on x
    (isCompact_range (by fun_prop)).isClosed fun k : ℕ ↦ ?_
  obtain ⟨a, b, c, e, h_sum⟩ := k.sum_four_squares
  exact ⟨![a, b, c, e], by simp [Fin.sum_univ_four, ← h_sum]⟩

namespace CMLattice

variable {d : ℕ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {J X : Type} [Fintype J] [Fintype X]

/-- The series `Θ = ∏ θ(μ_j z) ^ m j` has constant term `1`, because `θ(0) = 1`. -/
lemma constantCoeff_thetaProd {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} :
    constantCoeff (C.thetaProd μ m) = 1 := by
  simp [thetaProd]

/-- The series `Θ = ∏ θ(μ_j z) ^ m j` has lowest term `1` for the total degree. -/
lemma isLowestTerm_thetaProd (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) :
    IsLowestTerm (fun _ : X ↦ 1) (C.thetaProd μ m) 0 1 := by
  intro β hβ
  obtain rfl : β = 0 := by
    simpa [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_zero_iff] using hβ
  simpa using constantCoeff_thetaProd

/-- If `val_n(ν) ≤ r` and `r ≤ r'`, then `val_n(ν) ≤ r'`, where `val_n(ν)` is the least valuation
of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies of the variables. -/
lemma LeastValLE.mono {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ} {ν : X →₀ ℕ}
    {r r' : ℝ} (hν : C.LeastValLE μ m n ν r) (hr : r ≤ r') : C.LeastValLE μ m n ν r' := by
  obtain ⟨H, hH, α, hα, h_le⟩ := hν
  refine ⟨H, hH, α, hα, le_trans ?_ h_le⟩
  gcongr
  exact mod_cast (Fact.out : p.Prime).one_le

/-- `C.LeastValLE μ m n 0 0`: in degree `0`, some product `∏ (H_c Θ)(z_c)` over `n` copies `z_c` of
the variables, with `Θ = C.thetaProd μ m`, has a coefficient of valuation at most `0`: take all
`H_c = 1`. -/
lemma leastValLE_zero {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ} :
    C.LeastValLE μ m n 0 0 :=
  ⟨fun _ ↦ 1, fun _ ↦ one_mem _, fun _ ↦ 0, sum_const_zero, by simp [constantCoeff_thetaProd]⟩

/-- Least valuations are subadditive: if `val_n(ν) ≤ r` and `val_n'(ν') ≤ r'`, then
`val_(n+n')(ν + ν') ≤ r + r'`. -/
lemma LeastValLE.add {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n n' : ℕ}
    {ν ν' : X →₀ ℕ} {r r' : ℝ} (hν : C.LeastValLE μ m n ν r)
    (hν' : C.LeastValLE μ m n' ν' r') : C.LeastValLE μ m (n + n') (ν + ν') (r + r') := by
  obtain ⟨H, hH, α, rfl, h_le⟩ := hν
  obtain ⟨H', hH', α', rfl, h_le'⟩ := hν'
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  refine ⟨Fin.append H H', fun c ↦ ?_, Fin.append α α', by simp [Fin.sum_univ_add], ?_⟩
  · induction c using Fin.addCases <;> simp [hH, hH']
  · -- multiply the two bounds
    simp only [neg_add, Real.rpow_add hp, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    gcongr

/-- Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_c ∈ C.multiSeriesRing μ` for `c < n`.
Substitute `z_c = ∑ A c k z'_k` in `∏ (H_c Θ)(z_c)`, with the `A c k` integers of `ℂ_p`. If the
coefficient of `z' ^ γ` in the result has `p`-adic valuation at most `r`, then
`C.LeastValLE μ m n ν r` holds for the degree `ν` that adds up the copies of each variable in `γ`:
some coefficient of degree `ν` in some product `∏ (H'_c Θ)(z_c)` over `n` copies `z_c` of the
variables, with `H'_c ∈ C.multiSeriesRing μ`, has valuation at most `r`. -/
lemma leastValLE_of_copySubst {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ} {r : ℝ}
    {K : Type} [Fintype K] {A : Fin n → K → ℂ_[p]} (hA : ∀ (c : Fin n) (k : K), ‖A c k‖ ≤ 1)
    {H : Fin n → MvPowerSeries X ℂ_[p]} (hH : ∀ c : Fin n, H c ∈ C.multiSeriesRing μ)
    {γ : X × K →₀ ℕ}
    (hγ : (p : ℝ) ^ (-r) ≤ ‖coeff γ (∏ c : Fin n, copySubst (A c) (H c * C.thetaProd μ m))‖) :
    C.LeastValLE μ m n (γ.mapDomain Prod.fst) r := by
  classical
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  let term (β : Fin n → X × K →₀ ℕ) : ℂ_[p] :=
    ∏ c, coeff (β c) (copySubst (A c) (H c * C.thetaProd μ m))
  -- one term of the sum that gives the coefficient of the product is as large as the sum
  obtain ⟨β, hβ, h_term⟩ : ∃ β ∈ finsuppAntidiag univ γ, (p : ℝ) ^ (-r) ≤ ‖term β‖ := by
    rw [coeff_prod] at hγ
    obtain h_empty | h_nonempty := (finsuppAntidiag (univ : Finset (Fin n)) γ).eq_empty_or_nonempty
    · simp [h_empty, (Real.rpow_pos_of_pos hp _).not_ge] at hγ
    obtain ⟨β, hβ, h_max⟩ :=
      IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h_nonempty fun b ↦ term b
    exact ⟨β, hβ, hγ.trans h_max⟩
  refine ⟨H, hH, fun c ↦ (β c).mapDomain Prod.fst, ?_, h_term.trans ?_⟩
  · obtain ⟨rfl, -⟩ := mem_finsuppAntidiag.1 hβ
    exact (Finsupp.mapDomain_finsetSum ..).symm
  · simp only [term, norm_prod]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun c _ ↦ norm_coeff_copySubst_le (hA c) _ _

/-- Let `θ` and `y` be the Taylor series of `C.θ` and `C.translatedY`, read in `ℂ_p` through the
place `ιₚ`, for a lattice `C` with multiplication by the integers of `ℚ(√-d)`: `C.θ` is its
normalized sigma function translated by the marked point `t` of order two, and `C.translatedY` a
combination of its Weierstrass functions at `z + t`. If `∑ δ_c ^ 2 = 0` in `ℤ_p`, then `∏ θ(δ_c z)`
is an integral series in `y`. -/
lemma prod_rescale_theta_mem [PrimeSevenModEight d] (C : CMLattice d) {n : ℕ} {δ : Fin n → ℤ_[p]}
    (hδ : ∑ c : Fin n, δ c ^ 2 = 0) :
    ∏ c : Fin n, (taylorVia ιₚ C.θ).rescale (algebraMap ℚ_[p] ℂ_[p] (δ c)) ∈
      C.integralSeriesRing := by
  -- With `θ = exp (-g)` the product is `∏ exp (δ_c ^ 2 g(z) - g(δ_c z))`.
  let η : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have hη (x : ℤ_[p]) : η x = algebraMap ℚ_[p] ℂ_[p] x := rfl
  let g : PowerSeries ℂ_[p] := C.negLogTheta
  have hg : PowerSeries.constantCoeff g = 0 := C.constantCoeff_negLogTheta
  have h_cont : Continuous fun x : ℤ_[p] ↦ (η x, η x ^ 2) := by
    simp only [hη]
    fun_prop
  -- `(x, x ^ 2)` is a limit of pairs `(k, k * k)` with `k` natural
  have h_pair (x : ℤ_[p]) : (η x, η x ^ 2) ∈ normPairClosure d :=
    PadicInt.denseRange_natCast.induction_on (p := fun x ↦ (η x, η x ^ 2) ∈ normPairClosure d) x
      (isClosed_closure.preimage h_cont) fun k ↦ subset_closure ⟨k, by simp [sq]⟩
  have h_sum : ∑ c, η (δ c) ^ 2 = 0 := by simp only [← map_pow, ← map_sum, hδ, map_zero]
  have h_prod : ∏ c, (taylorVia ιₚ C.θ).rescale (η (δ c)) =
      ∏ c, expSubst (η (δ c) ^ 2 • g - g.rescale (η (δ c))) := calc
    _ = ∏ c, expSubst (-g.rescale (η (δ c))) := by
      simp only [taylorVia_theta_eq_expSubst, ← map_neg, g,
        ← rescale_subst (show PowerSeries.constantCoeff (-g) = 0 by simp [hg])]
    _ = expSubst (∑ c, -g.rescale (η (δ c))) := (expSubst_sum fun c ↦ by simpa using hg).symm
    _ = expSubst (∑ c, (η (δ c) ^ 2 • g - g.rescale (η (δ c)))) := by
      simp [sum_sub_distrib, ← sum_smul, h_sum]
    _ = ∏ c, expSubst (η (δ c) ^ 2 • g - g.rescale (η (δ c))) := expSubst_sum fun c ↦ by simp [hg]
  simp only [← hη, h_prod]
  exact prod_mem fun c _ ↦ C.expSubst_sub_rescale_mem (h_pair (δ c))

/-- The product `∏ Θ(δ_c z)` of the scaled copies of `Θ = ∏ θ(μ_j z) ^ m j` has constant term
`1`. -/
lemma constantCoeff_scaledThetaProd (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    (δ : Fin n → ℤ_[p]) :
    constantCoeff (C.scaledThetaProd μ m δ) = 1 := by
  rw [scaledThetaProd, map_prod]
  refine prod_eq_one fun c _ ↦ ?_
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp [constantCoeff_thetaProd]

/-- With `u(z) = ∏ θ(δ_c z)`, the product `∏ Θ(δ_c z)` of the scaled copies of
`Θ = ∏ θ(μ_j z) ^ m j` is `∏ u(μ_j z) ^ m j`. -/
lemma scaledThetaProd_eq_prod_subst (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    (δ : Fin n → ℤ_[p]) :
    C.scaledThetaProd μ m δ = ∏ i : J, PowerSeries.subst (linearSeries (μ i))
      (∏ c : Fin n, (taylorVia ιₚ C.θ).rescale (algebraMap ℚ_[p] ℂ_[p] (δ c))) ^ m i := by
  simp only [scaledThetaProd, thetaProd, map_prod, map_pow, rescale_subst_linearSeries]
  -- substitution is multiplicative; exchange the products over `c` and `j`
  simp only [← PowerSeries.coe_substAlgHom (hasSubst_linearSeries _), map_prod, ← prod_pow]
  exact prod_comm

variable [PrimeSevenModEight d]

/-- If `∑ δ_c ^ 2 = 0` in `ℤ_p`, then the product `C.scaledThetaProd μ m δ = ∏ Θ(δ_c z)` of the
scaled copies of `Θ = ∏ θ(μ_j z) ^ m j` lies in `C.multiSeriesRing μ`.

Here `C` is a lattice in `ℂ` with multiplication by the integers of `ℚ(√-d)`, for a prime
`d ≡ 7 (mod 8)`, and with a marked point `t` of order two. The series `θ` and `y` are the Taylor
series at `0`, read in `ℂ_p` through the embedding `ιₚ` of `ℂ`, of `C.θ` (the twisted translate by
`t` of the sigma function, with value `1` at `0`) and of `C.translatedY` (the function
`(℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`, where `a₁² = 12 ℘(t)`). The `μ_j z = ∑ μ j x * z_x`, for
`j : J`, are linear forms in the variables `z_x`, for `x : X`, and `C.multiSeriesRing μ` is the ring
of power series in the `y(μ_j z)` with coefficients in the integers of `ℂ_p`. -/
lemma scaledThetaProd_mem (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    {δ : Fin n → ℤ_[p]} (hδ : ∑ c : Fin n, δ c ^ 2 = 0) :
    C.scaledThetaProd μ m δ ∈ C.multiSeriesRing μ := by
  rw [scaledThetaProd_eq_prod_subst]
  exact prod_mem fun i _ ↦ pow_mem (subst_mem_multiSeriesRing μ (C.prod_rescale_theta_mem hδ) i) _

/-- If `∑ δ_c ^ 2 = 0` in `ℤ_p`, then the product `C.scaledThetaProd μ m δ = ∏ Θ(δ_c z)` of the
scaled copies of `Θ = ∏ θ(μ_j z) ^ m j` has an inverse in `C.multiSeriesRing μ`. -/
lemma exists_scaledThetaProd_mul_eq_one (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    {δ : Fin n → ℤ_[p]} (hδ : ∑ c : Fin n, δ c ^ 2 = 0) :
    ∃ V ∈ C.multiSeriesRing μ, C.scaledThetaProd μ m δ * V = 1 := by
  -- invert `u(z) = ∏ θ(δ_c z)` in one variable, put `μ_j z` for `z` and multiply over `j`
  rw [scaledThetaProd_eq_prod_subst]
  set u : PowerSeries ℂ_[p] :=
    ∏ c : Fin n, (taylorVia ιₚ C.θ).rescale (algebraMap ℚ_[p] ℂ_[p] (δ c)) with hu_def
  have hu : u ∈ C.integralSeriesRing := C.prod_rescale_theta_mem hδ
  have hu₀ : PowerSeries.constantCoeff u = 1 := by simp [hu_def]
  obtain ⟨v, hv, huv⟩ : ∃ v ∈ C.integralSeriesRing, u * v = 1 :=
    C.isSeriesGenerator_translatedY.exists_mul_eq_one hu (by simp [hu₀])
  have h_mul (i : J) : u.subst (linearSeries (μ i)) * v.subst (linearSeries (μ i)) = 1 := by
    rw [← PowerSeries.coe_substAlgHom (hasSubst_linearSeries _), ← map_mul, huv, map_one]
  refine ⟨∏ i : J, v.subst (linearSeries (μ i)) ^ m i,
    prod_mem fun i _ ↦ pow_mem (subst_mem_multiSeriesRing μ hv i) _, ?_⟩
  simp only [← prod_mul_distrib, ← mul_pow, h_mul, one_pow, prod_const_one]

/-- There are six `p`-adic integers `δ 0 = 1, δ 1, …, δ 5` such that the product
`C.scaledThetaProd μ m δ` of the scaled copies `Θ(δ_c z)` of `Θ = ∏ θ(μ_j z) ^ m j` is a unit of
`C.multiSeriesRing μ` with constant term `1`. -/
lemma exists_scaledThetaProd_mem_mul_eq_one (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) :
    ∃ δ : Fin 6 → ℤ_[p], δ 0 = 1 ∧
    C.scaledThetaProd μ m δ ∈ C.multiSeriesRing μ ∧
    (∃ V ∈ C.multiSeriesRing μ, C.scaledThetaProd μ m δ * V = 1) ∧
    constantCoeff (C.scaledThetaProd μ m δ) = 1 := by
  -- the squares of `1`, four numbers with square sum `-1`, and `0` add up to zero
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → ℤ_[p], ∑ i : Fin 4, a i ^ 2 = -1 := padicInt_sum_four_squares _
  let δ : Fin 6 → ℤ_[p] := ![1, a 0, a 1, a 2, a 3, 0]
  have hδ : ∑ c : Fin 6, δ c ^ 2 = 0 := by
    rw [Fin.sum_univ_four] at ha
    simp only [δ, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    linear_combination ha
  exact ⟨δ, rfl, C.scaledThetaProd_mem μ m hδ, C.exists_scaledThetaProd_mul_eq_one μ m hδ,
    C.constantCoeff_scaledThetaProd μ m δ⟩

/-- If each coordinate `z_x`, up to a unit `s`, is a combination `∑ a x j • μ_j z` with coefficients
in the ring `valRingCp p` of integers of `ℂ_p`, then `val₆(ν) ≤ 0` in every degree `ν`: some
coefficient of degree `ν` in some product `∏ (H_c Θ)(z_c)` over six copies `z_c` of the variables,
with `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_c ∈ C.multiSeriesRing μ`, has `p`-adic
valuation at most `0`. -/
lemma leastValLE_zero_of_span [DecidableEq X] (C : CMLattice d) {μ : J → X → ℂ_[p]}
    (m : J → ℕ) {a : X → J → valRingCp p} {s : ℂ_[p]} (hs : ‖s‖ = 1)
    (ha : ∀ x x' : X, ∑ i : J, (a x i : ℂ_[p]) * μ i x' = if x = x' then s else 0) (ν : X →₀ ℕ) :
    C.LeastValLE μ m 6 ν 0 := by
  let y : PowerSeries ℂ_[p] := taylorVia ιₚ C.translatedY
  have hy_const : y.constantCoeff = 0 := C.isSeriesGenerator_translatedY.constantCoeff_eq_zero
  have hy_linear : y.coeff 1 = 1 := C.isSeriesGenerator_translatedY.coeff_one
  -- the series `G x = ∑ a x i • y(μ_i z)` begins with `∑ a x i • μ_i z = s z_x`
  let G (x : X) : MvPowerSeries X ℂ_[p] := ∑ i, (a x i : ℂ_[p]) • y.subst (linearSeries (μ i))
  have hG_mem (x : X) : G x ∈ C.multiSeriesRing μ := sum_mem fun i _ ↦ by
    -- by definition, the ring contains the constants of the valuation ring
    have h_const : MvPowerSeries.C (a x i : ℂ_[p]) ∈ C.multiSeriesRing μ := ⟨.C (a x i), by simp⟩
    rw [smul_eq_C_mul]
    exact mul_mem h_const
      (subst_mem_multiSeriesRing μ C.isSeriesGenerator_translatedY.generator_mem i)
  have hG_low (x : X) : IsLowestTerm (fun _ ↦ 1) (G x) (.single x 1) s := by
    intro β hβ
    obtain h_zero | h_one := le_one_iff_eq_zero_or_eq_one.1
      (by simpa [← Finsupp.degree_eq_weight_one] using hβ : β.degree ≤ 1)
    · obtain rfl : β = 0 := β.degree_eq_zero_iff.1 h_zero
      simp [G, hy_const, coeff_monomial, eq_comm]
    · obtain ⟨x', rfl⟩ : ∃ x', β = .single x' 1 := (Finsupp.sum_eq_one_iff β).1 h_one
      -- by `ha`, the linear term of `G x` is `s z_x`
      simp [G, coeff_subst_linearSeries, hy_linear, coeff_monomial, Finsupp.single_apply, ha,
        Finsupp.single_left_inj, eq_comm, apply_ite factorial]
  have h_low : IsLowestTerm (fun _ ↦ 1) ((∏ x, G x ^ ν x) * C.thetaProd μ m) ν (∏ x, s ^ ν x) := by
    simpa using (IsLowestTerm.prod (s := univ) fun x _ ↦ (hG_low x).pow (ν x)).mul
      (C.isLowestTerm_thetaProd μ m)
  -- one copy has a unit coefficient at `ν`; the other five are taken in degree `0`
  have h_one_copy : C.LeastValLE μ m 1 ν 0 := ⟨fun _ ↦ ∏ x, G x ^ ν x,
    fun _ ↦ prod_mem fun x _ ↦ pow_mem (hG_mem x) _, fun _ ↦ ν, by simp,
    by simp [h_low ν le_rfl, hs]⟩
  simpa using h_one_copy.add (leastValLE_zero (n := 5))

/-- If the coefficients of the forms `μ_j` are integers of `ℂ_p` and `ϖ` has `p`-adic valuation at
least `ρ_p = varpiValuation d p`, then a series `H ∈ C.multiSeriesRing μ` has integral coefficients
after the scaling `z ↦ ϖ z`: the result is in the range of `seriesToCp`, the inclusion of series
over the integers of `ℂ_p`. -/
lemma rescale_mem_range_seriesToCp_of_mem_multiSeriesRing (C : CMLattice d) {μ : J → X → ℂ_[p]}
    (hμ : ∀ (i : J) (x : X), ‖μ i x‖ ≤ 1) {ϖ : ℂ_[p]} (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p))
    {H : MvPowerSeries X ℂ_[p]} (hH : H ∈ C.multiSeriesRing μ) :
    H.rescale (fun _ : X ↦ ϖ) ∈ seriesToCp.range := by
  obtain ⟨g, rfl⟩ := hH
  obtain ⟨y₀, hy₀⟩ :=
    C.rescale_mem_range_seriesToCp hϖ C.isSeriesGenerator_translatedY.generator_mem
  -- `y₀` is the integral series `y(ϖ z)`, so `y(μ_i ϖ z)` is the integral series `Y i`
  let Y (i : J) : MvPowerSeries X (valRingCp p) :=
    PowerSeries.subst (linearSeries fun x ↦ (⟨μ i x, hμ i x⟩ : valRingCp p)) y₀
  have hY (i : J) : seriesToCp (Y i) =
      ((taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))).rescale fun _ ↦ ϖ := by
    rw [rescale_subst_linearSeries, ← hy₀, PowerSeries.map_subst (hasSubst_linearSeries _)]
    simp [linearSeries, smul_eq_C_mul, PowerSeries.map]
  have hY₀ (i : J) : constantCoeff (Y i) = 0 := Subtype.ext <|
    show constantCoeff (seriesToCp (Y i)) = 0 by simp [hY, rescale_subst_linearSeries]
  refine ⟨g.subst Y, ?_⟩
  -- both sides substitute the series `y(μ_i ϖ z)` into `g`
  rw [map_subst (hasSubst_of_constantCoeff_zero hY₀), RingHom.comp_apply]
  simp only [hY, rescale_eq_subst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  -- the two substituted families agree by definition of composition
  exact (subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun i ↦ by simp) (.smul_X _) _).symm

end CMLattice

end New

end LeastValuation
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Sharpness.Couplings
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Least valuations along couplings

Throughout, `v` is the valuation of `ℂ_[p]` with `‖x‖ = p ^ (-v x)`, a series is integral if its
coefficients lie in the valuation ring `valRingCp p`, and `seriesToCp` views an integral series as a
series over `ℂ_[p]`.

## Main definitions and results

* `New.IsCouplingFamily`: each selected coupling `z_τ ^ p ^ e τ * z_(τ⁺)` has `e τ` odd and has
  strictly the lowest exponent among such couplings of selected places with the same partner.
* `New.powerDegree`, `New.partnerDegree`: the degrees `ν'` and `ν''` of the two parts of a product
  of couplings, with their values at a place and their total degrees.
* `New.pairExponent`, `New.couplingSubst`: the exponent of `z' ^ ν' * z'' ^ ν''`, and the
  substitution `z_0 = δ_0 z' + z''`, `z_c = δ_c z'`.
* `New.IsCouplingFamily.norm_coeff_pairExponent`: the valuation of the coefficient of
  `z' ^ ν' * z'' ^ ν''` in `F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` for `F = W exp (κ Ξ)`, where `κ` is a
  scalar of negative valuation.
* `New.CMLattice.leastValLE_six_of_isCouplingFamily`: at an inert prime `p > 2` the least valuation
  `val₆` on six copies satisfies `val₆(ν) ≤ -|j|` and `v(ν'! ν''!) + val₆(ν) ≤ γ_p |ν| - |j|`, where
  `ν = ν' + ν''` and `γ_p = gammaPrime d p = 1 / (p - 1) - varpiValuation d p`.

The variable `z'` that is raised to the power `p ^ e` is separated from the variable `z''` that
occurs linearly; the term in which every derivative in `z''` brings down `κ` dominates.

Notions from other files:
* `couplingSum S pr l` is the series `Ξ = ∑ l a b • Γ_a ^ p ^ b` over `a ∈ S` and `b : ℕ`, where
  `Γ_a` is the sum of the couplings `z_τ ^ p ^ a * z_(pr a τ)` over all `τ`.
* `copySubst a` substitutes `z ↦ ∑ a_k z_k` in copies `z_k` of the variables.
* `C : CMLattice d` is a lattice with multiplication by the integers of `ℚ(√-d)` and a chosen point
  `t` of order two; `C.θ` is the twisted translate by `t` of its sigma function, normalized to `1`
  at `0`, and `C.thetaProd μ m = ∏ θ(μ_i z) ^ m i`, read over `ℂ_[p]` through the embedding of `ℂ`
  that `PadicPlace p` fixes.
* `C.LeastValLE μ m n ν r` says `val_n(ν) ≤ r` for the least valuation `val_n(ν)` of a coefficient
  of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies, where `Θ = C.thetaProd μ m` and the
  `H_c` run through the ring `C.multiSeriesRing μ`.
-/

/-! ## Families of couplings -/

namespace New

section families

variable {Φ : Type}

lemma powerDegree_apply_of_mem {p : ℕ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} {τ : Φ} (hτ : τ ∈ Φ₀) :
    powerDegree p Φ₀ e j (τ, ()) = p ^ e τ * j τ := by
  classical simp [powerDegree, Finsupp.finsetSum_apply, Finsupp.single_apply, hτ]

lemma partnerDegree_apply {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} [DecidableEq Φ] (t : Φ) :
    partnerDegree pr Φ₀ e j (t, ()) = ∑ τ ∈ Φ₀ with pr (e τ) τ = t, j τ := by
  simp [partnerDegree, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_filter]

lemma degree_powerDegree {p : ℕ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} :
    (powerDegree p Φ₀ e j).degree = ∑ τ ∈ Φ₀, p ^ e τ * j τ := by
  simp only [powerDegree, map_sum, Finsupp.degree_single]

lemma degree_partnerDegree {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} :
    (partnerDegree pr Φ₀ e j).degree = ∑ τ ∈ Φ₀, j τ := by
  simp only [partnerDegree, map_sum, Finsupp.degree_single]

end families

end New

/-! ## The coefficient of a product of couplings in a product of copies -/

open _root_.MvPowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

namespace New

section steps
open _root_.IsLocalRing

variable {p : ℕ} [Fact p.Prime] {X Y : Type}

/-- For integral series `W`, `Ξ` with `W` a unit and `Ξ(0) = 0`, and for any scalar `κ ∈ ℂ_[p]`, the
logarithmic derivative of `W exp (κ Ξ)` in the variable `x` is `κ ∂Ξ + B` with `B = ∂W / W`
integral. Here `expSubst a` is the series `exp a` and `seriesToCp` views an integral series as a
series over `ℂ_[p]`. -/
lemma exists_pderiv_mul_expSubst {W Ξ : MvPowerSeries X (valRingCp p)} (hW : IsUnit W)
    (hΞ : Ξ.constantCoeff = 0) (κ : ℂ_[p]) (x : X) : ∃ B : MvPowerSeries X (valRingCp p),
    _root_.MvPowerSeries.pderiv _ x (seriesToCp W * expSubst (κ • seriesToCp Ξ)) =
      (κ • seriesToCp (_root_.MvPowerSeries.pderiv _ x Ξ) + seriesToCp B) *
        (seriesToCp W * expSubst (κ • seriesToCp Ξ)) := by
  obtain ⟨B, hB⟩ : W ∣ _root_.MvPowerSeries.pderiv _ x W := hW.dvd
  -- the chain rule for the exponential series
  have h_exp : _root_.MvPowerSeries.pderiv _ x (expSubst (κ • seriesToCp Ξ)) =
      expSubst (κ • seriesToCp Ξ) * κ • seriesToCp (_root_.MvPowerSeries.pderiv _ x Ξ) := by
    simp [hΞ, PowerSeries.subst, pderiv_subst, hasSubst_of_constantCoeff_zero, ← map_pderiv,
      ← PowerSeries.derivative.eq_def, PowerSeries.derivative_exp, smul_eq_C_mul]
  refine ⟨B, ?_⟩
  rw [Derivation.leibniz, h_exp, ← map_pderiv, hB, map_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Let `κ ∈ ℂ_[p]` have norm greater than `1`, and let `∂` be the derivative in the variable `y`.
If `∂G = (κ A + B) G` with `A`, `B` integral, then for integral `g` we have `∂(g G) = κ g' G` with
`g'` integral and congruent to `g A` modulo the maximal ideal. -/
lemma exists_pderiv_mul_eq_smul {κ : ℂ_[p]} (hκ : 1 < ‖κ‖) {G : MvPowerSeries Y ℂ_[p]}
    {A B : MvPowerSeries Y (valRingCp p)} {y : Y}
    (hG : _root_.MvPowerSeries.pderiv _ y G = (κ • seriesToCp A + seriesToCp B) * G)
    (g : MvPowerSeries Y (valRingCp p)) : ∃ g' : MvPowerSeries Y (valRingCp p),
    _root_.MvPowerSeries.pderiv _ y (seriesToCp g * G) = κ • (seriesToCp g' * G) ∧
      g'.map (residue (valRingCp p)) =
        g.map (residue (valRingCp p)) * A.map (residue (valRingCp p)) := by
  -- `g' = g A + κ⁻¹ (∂g + g B)`, and `κ⁻¹` lies in the maximal ideal
  let κInv : valRingCp p := ⟨κ⁻¹, (norm_inv κ).trans_le (inv_le_one_of_one_le₀ hκ.le)⟩
  have h_residue : residue (valRingCp p) κInv = 0 := by
    simp [residue_eq_zero_iff, mem_nonunits_iff, isUnit_integer_iff_norm_eq_one, κInv, hκ.ne']
  have h_cancel : C κ * seriesToCp (C κInv) = (1 : MvPowerSeries Y ℂ_[p]) := by
    simp [κInv, ← map_mul, norm_pos_iff.1 (one_pos.trans hκ)]
  refine ⟨g * A + C κInv * (_root_.MvPowerSeries.pderiv _ y g + g * B), ?_, by simp [h_residue]⟩
  simp only [Derivation.leibniz, hG, smul_eq_mul, smul_eq_C_mul, map_add, map_mul, map_pderiv]
  linear_combination
    -(_root_.MvPowerSeries.pderiv _ y (seriesToCp g) + seriesToCp g * seriesToCp B) * G * h_cancel

/-- Let `κ ∈ ℂ_[p]` have norm greater than `1`. If `∂_(t i) G = (κ A_i + B_i) G` with `A_i`, `B_i`
integral, then `(∏_(i ∈ T) ∂_(t i)) G = κ ^ #T g G` with `g` integral and congruent to `∏ A_i`
modulo the maximal ideal. The identity is stated after applying each differential operator `f(∂)`
and evaluating at `0`: `jet ℂ_[p] f G` is `f(∂) G (0)`. -/
lemma exists_jet_mul_prod_X {κ : ℂ_[p]} (hκ : 1 < ‖κ‖) {G : MvPowerSeries Y ℂ_[p]} {ι : Type}
    {t : ι → Y} {A : ι → MvPowerSeries Y (valRingCp p)}
    (hG : ∀ i : ι, ∃ B : MvPowerSeries Y (valRingCp p),
      _root_.MvPowerSeries.pderiv _ (t i) G = (κ • seriesToCp (A i) + seriesToCp B) * G)
    (T : Finset ι) :
    ∃ g : MvPowerSeries Y (valRingCp p),
      g.map (residue (valRingCp p)) = ∏ i ∈ T, (A i).map (residue (valRingCp p)) ∧
      ∀ f : MvPolynomial Y ℂ_[p],
        jet ℂ_[p] (f * ∏ i ∈ T, .X (t i)) G = κ ^ #T * jet ℂ_[p] f (seriesToCp g * G) := by
  induction T using cons_induction with
  | empty => exact ⟨1, by simp, by simp⟩
  | cons i T hi ih =>
    obtain ⟨g, hg_res, hg_jet⟩ := ih
    obtain ⟨B, hB⟩ := hG i
    obtain ⟨g', hg'_deriv, hg'_res⟩ := exists_pderiv_mul_eq_smul hκ hB g
    refine ⟨g', by rw [hg'_res, hg_res, prod_cons, mul_comm], fun f ↦ ?_⟩
    rw [prod_cons, ← mul_assoc, hg_jet, jet_mul_X, hg'_deriv, map_smul, card_cons, pow_succ,
      smul_eq_mul, mul_assoc]

/-- Identifying the two copies of the variables sends `z' ^ ν' * z'' ^ ν''` to `z ^ (ν' + ν'')`. -/
lemma mapDomain_fst_pairExponent (ν' ν'' : X →₀ ℕ) :
    (pairExponent ν' ν'').mapDomain Prod.fst = ν' + ν'' := by
  simp [pairExponent, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp]
  exact congrArg₂ (· + ·) Finsupp.mapDomain_id Finsupp.mapDomain_id

/-- The product of the factorials of the entries of `pairExponent ν' ν''`, the exponent of
`z' ^ ν' * z'' ^ ν''`, is `(∏_x (ν' x)!) * (∏_x (ν'' x)!)`, computed in `ℂ_[p]`. -/
lemma prod_factorial_pairExponent [Fintype X] (ν' ν'' : X →₀ ℕ) :
    ((pairExponent ν' ν'').prod fun (_ : X × Fin 2) (n : ℕ) ↦ (n ! : ℂ_[p])) =
      (∏ x : X, ((ν' x)! : ℂ_[p])) * ∏ x : X, ((ν'' x)! : ℂ_[p]) := by
  have h_apply (ν : X →₀ ℕ) (k k' : Fin 2) (x : X) :
      ν.mapDomain (fun y : X ↦ (y, k)) (x, k') = if k = k' then ν x else 0 := by
    rcases eq_or_ne k k' with rfl | hk
    · simp [Finsupp.mapDomain_apply (Prod.mk_left_injective k)]
    · simp [Finsupp.mapDomain_of_notMem_range, hk]
  simp [Finsupp.prod_fintype, Fintype.prod_prod_type, pairExponent, h_apply, prod_mul_distrib]

end steps

section couplings
open _root_.IsLocalRing

variable {p : ℕ} [Fact p.Prime] {Φ : Type} [Fintype Φ]

open _root_.Classical in
/-- Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`. Let `τ ∈ Φ₀` for a coupling
family (`e τ₁` is odd on `Φ₀`, and no other pair of an odd `a ≤ e τ` and `τ₁ ∈ Φ₀` has
`pr a τ₁ = τ⁺ = pr (e τ) τ`). Put `z_τ₁ = 0` for `τ₁ ∉ Φ₀` and reduce modulo the maximal ideal. Then
`Ξ_τ = ∂Ξ / ∂z_(τ⁺)` agrees with `l (e τ) 0 • z_τ ^ p ^ e τ` in all total degrees up to
`p ^ e τ`. -/
lemma IsCouplingFamily.isLowestTerm_pderiv_couplingSum {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ}
    {e : Φ → ℕ} {l : ℕ → ℕ → valRingCp p} (he : IsCouplingFamily pr Φ₀ e) {τ : Φ} (hτ : τ ∈ Φ₀) :
    IsLowestTerm 1 (rescale (fun x : Φ × Unit ↦ if x.1 ∈ Φ₀ then 1 else 0)
        ((_root_.MvPowerSeries.pderiv _ (pr (e τ) τ, ()) (couplingSum {a : ℕ | Odd a} pr l)).map
          (residue (valRingCp p))))
      (.single (τ, ()) (p ^ e τ)) (residue (valRingCp p) (l (e τ) 0)) := by
  have hp : 1 < p := Fact.out (p := p.Prime).one_lt
  have h_zero : 0 ∉ {a : ℕ | Odd a} := by simp
  intro d hd
  rw [coeff_rescale, coeff_map]
  by_cases hd_eq : d = .single (τ, ()) (p ^ e τ)
  · simp [hd_eq, residue_coeff_pderiv_couplingSum h_zero (he.odd τ hτ) (τ, ()), hτ]
  -- Any other term is `z_τ₁ ^ p ^ a` with `a ≤ e τ` and the same partner, so `τ₁ ∉ Φ₀`.
  rw [coeff_monomial_ne hd_eq]
  by_contra h_ne
  obtain ⟨a, ha_odd, ⟨τ₁, ⟨⟩⟩, h_pair, rfl⟩ : ∃ a : ℕ, Odd a ∧ ∃ x : Φ × Unit,
      (pr a x.1, x.2) = (pr (e τ) τ, ()) ∧ d = .single x (p ^ a) :=
    exists_eq_single_of_residue_coeff_pderiv_ne_zero h_zero (right_ne_zero_of_mul h_ne)
  have h_le : a ≤ e τ := by simpa [Finsupp.weight_single, pow_le_pow_iff_right₀ hp] using hd
  have hτ₁ : τ₁ ∈ Φ₀ := by_contra fun h ↦ by simp [h, (one_pos.trans hp).ne'] at h_ne
  obtain ⟨rfl, rfl⟩ : τ₁ = τ ∧ a = e τ :=
    he.eq_of_partner_eq τ hτ τ₁ hτ₁ a h_le ha_odd (congrArg Prod.fst h_pair)
  exact hd_eq rfl

/-- A series with constant term `1` has lowest term `1 = 1 z ^ 0` for the total degree:
`IsLowestTerm w f m c` says that, in `w`-weight at most that of `m`, the coefficients of `f` are
those of `c z ^ m`, here with all weights `1`, `m = 0` and `c = 1`. -/
lemma isLowestTerm_zero_one {X R : Type} [Fintype X] [CommRing R] {f : MvPowerSeries X R}
    (hf : f.constantCoeff = 1) : IsLowestTerm 1 f 0 1 := by
  intro d hd
  obtain rfl : d = 0 := by
    simpa [Finsupp.degree_eq_weight_one, ← Pi.one_def, ← Finsupp.degree_eq_zero_iff] using hd
  simp [hf]

/-- Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`, where `Γ_a` is the sum of all
`z_τ ^ p ^ a * z_(pr a τ)`, with units `l a 0`, and let `Ξ_τ = ∂Ξ / ∂z_(τ⁺)`, `τ⁺ = pr (e τ) τ`, for
`τ` in a coupling family `Φ₀` (each `z_τ ^ p ^ e τ * z_(τ⁺)` has `e τ` odd and strictly lowest
degree among the `z_τ₁ ^ p ^ a * z_(τ⁺)` with `τ₁ ∈ Φ₀`, `a` odd and `pr a τ₁ = τ⁺`). If
`g ≡ ∏ Ξ_τ ^ j τ` modulo the maximal ideal and `U` has constant term `1`, then the coefficient of
`z ^ ν'` in `g U` is a unit, where `ν' = powerDegree p Φ₀ e j` is the degree of
`∏ z_τ ^ (p ^ e τ * j τ)`. -/
lemma IsCouplingFamily.norm_coeff_powerDegree {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e : Φ → ℕ}
    {l : ℕ → ℕ → valRingCp p} (he : IsCouplingFamily pr Φ₀ e)
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0)) {j : Φ → ℕ}
    {g U : MvPowerSeries (Φ × Unit) (valRingCp p)}
    (hg : g.map (residue (valRingCp p)) = ∏ τ ∈ Φ₀,
      (_root_.MvPowerSeries.pderiv _ (pr (e τ) τ, ()) (couplingSum {a : ℕ | Odd a} pr l)).map
        (residue (valRingCp p)) ^ j τ)
    (hU : U.constantCoeff = 1) :
    ‖coeff (powerDegree p Φ₀ e j) (seriesToCp (g * U))‖ = 1 := by
  classical
  -- After reducing and putting `z_τ₁ = 0` for `τ₁ ∉ Φ₀` (the map `Z`), the lowest term of `g U` is
  -- `lead * z ^ ν'` with `lead ≠ 0`.
  let Z := rescale (R := ResidueField (valRingCp p)) fun x : Φ × Unit ↦ if x.1 ∈ Φ₀ then 1 else 0
  let lead : ResidueField (valRingCp p) := ∏ τ ∈ Φ₀, residue (valRingCp p) (l (e τ) 0) ^ j τ
  have h_lead : lead ≠ 0 := prod_ne_zero_iff.2 fun τ hτ ↦
    pow_ne_zero _ ((residue_ne_zero_iff_isUnit _).2 (hl (e τ) (he.odd τ hτ)))
  have hg_low :
      IsLowestTerm 1 (Z (g.map (residue (valRingCp p)))) (powerDegree p Φ₀ e j) lead := by
    rw [hg, map_prod]
    refine IsLowestTerm.prod fun τ hτ ↦ ?_
    simpa [Z, mul_comm] using (he.isLowestTerm_pderiv_couplingSum (l := l) hτ).pow (j τ)
  have h_coeff :
      coeff (powerDegree p Φ₀ e j) (Z ((g * U).map (residue (valRingCp p)))) = lead := by
    have hU_low : IsLowestTerm 1 (Z (U.map (residue (valRingCp p)))) 0 1 :=
      isLowestTerm_zero_one (by simp [← coeff_zero_eq_constantCoeff_apply, Z, hU])
    rw [map_mul, map_mul, hg_low.mul hU_low _ (by simp), add_zero, mul_one, coeff_monomial_same]
  rw [coeff_rescale, coeff_map] at h_coeff
  rw [coeff_map, Subring.coe_subtype, ← isUnit_integer_iff_norm_eq_one]
  exact (residue_ne_zero_iff_isUnit _).1 (right_ne_zero_of_mul (h_coeff.trans_ne h_lead))

/-- The coefficients of `couplingSubst δ` are integral if the `δ_c` are. -/
lemma norm_couplingSubst_le_one {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]}
    (hδ : ∀ c : Fin (n + 1), ‖δ c‖ ≤ 1) (c : Fin (n + 1)) (k : Fin 2) :
    ‖couplingSubst δ c k‖ ≤ 1 := by
  fin_cases k <;> simp [couplingSubst, hδ, apply_ite (‖·‖), ite_le_one]

/-- Let `δ 0 = 1` and let `G = ∏_c copySubst (couplingSubst δ c) F`, that is,
`G(z', z'') = F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` in two copies `z'`, `z''` of the variables. Only the
first factor involves `z''`, so if `∂_x F = L F`, then the derivative of `G` in `z''_x` is
`L(z' + z'') G`. -/
lemma pderiv_prod_copySubst_couplingSubst {X R : Type} [Fintype X] [CommRing R] {n : ℕ}
    {δ : Fin (n + 1) → R} (hδ : δ 0 = 1) {F L : MvPowerSeries X R} {x : X}
    (hF : _root_.MvPowerSeries.pderiv _ x F = L * F) :
    _root_.MvPowerSeries.pderiv _ (x, 1) (∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F) =
      copySubst 1 L * ∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F := by
  have h_first : couplingSubst δ 0 = 1 := by
    simp [funext_iff, Fin.forall_fin_two, couplingSubst, hδ]
  have h_rest : _root_.MvPowerSeries.pderiv _ (x, 1) (∏ c : Fin n, copySubst (couplingSubst δ c.succ) F) = 0 :=
    prod_induction _ (_root_.MvPowerSeries.pderiv _ (x, 1) · = 0)
      (fun G G' hG hG' ↦ by simp [Derivation.leibniz, hG, hG']) (by simp)
      fun c _ ↦ by simp [pderiv_copySubst, couplingSubst]
  have h_deriv : _root_.MvPowerSeries.pderiv _ (x, (1 : Fin 2)) (copySubst 1 F) = copySubst 1 L * copySubst 1 F := by
    simp [pderiv_copySubst, hF]
  rw [Fin.prod_univ_succ, Derivation.leibniz, h_rest, h_first, h_deriv, smul_zero, zero_add,
    smul_eq_mul, mul_comm, mul_assoc]

/-- Scaling the variables by `ϖ` in each factor of `∏ F(∑ A c k z_k)` (product over `c`) multiplies
the coefficient of `z ^ γ` by `ϖ ^ γ.degree`, the total degree of `γ`. -/
lemma coeff_prod_copySubst_rescale {X K I R : Type} [Fintype X] [Fintype K] [Fintype I]
    [CommRing R] (A : I → K → R) (F : MvPowerSeries X R) (ϖ : R) (γ : X × K →₀ ℕ) :
    coeff γ (∏ c : I, copySubst (A c) (F.rescale fun _ : X ↦ ϖ)) =
      ϖ ^ γ.degree * coeff γ (∏ c : I, copySubst (A c) F) := by
  simp only [← rescale_copySubst, ← map_prod, coeff_rescale]
  rw [Finsupp.prod_fintype _ _ (by simp), prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]

omit [Fintype Φ] in
/-- The monomial `z' ^ ν'` times the product, over `τ ∈ Φ₀`, of `j τ` copies of `z''_(τ⁺)`, where
`τ⁺ = pr (e τ) τ`, is `z' ^ ν' * z'' ^ ν''` with `ν'' = partnerDegree pr Φ₀ e j`. -/
lemma monomial_mul_prod_X_partner {R : Type} [CommRing R] (pr : ℕ → Φ → Φ) (Φ₀ : Finset Φ)
    (e j : Φ → ℕ) (ν' : Φ × Unit →₀ ℕ) :
    MvPolynomial.monomial (ν'.mapDomain fun x : Φ × Unit ↦ (x, 0)) (1 : R) *
        ∏ i ∈ Φ₀.sigma fun τ : Φ ↦ range (j τ), .X ((pr (e i.1) i.1, ()), (1 : Fin 2)) =
      .monomial (pairExponent ν' (partnerDegree pr Φ₀ e j)) 1 := by
  simp [pairExponent, partnerDegree, prod_sigma, MvPolynomial.X_pow_eq_monomial,
    Finsupp.mapDomain_finsetSum, ← MvPolynomial.monomial_sum_one]

/-- Let `κ ∈ ℂ_[p]` have norm greater than `1`, let `F = W exp (κ Ξ)` with `W`, `Ξ` integral, `W` a
unit and `Ξ(0) = 0`, let `δ 0 = 1` and let `G = F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` in two copies `z'`,
`z''` of the variables. Differentiating `G` in the variables `z''_(t i)`, `i ∈ T`, gives
`κ ^ #T g G` with `g` integral and `g(z', 0) ≡ ∏ ∂_(t i) Ξ` modulo the maximal ideal. -/
lemma exists_jet_prod_copySubst_couplingSubst {X ι : Type} [Fintype X] {κ : ℂ_[p]} (hκ : 1 < ‖κ‖)
    {W Ξ : MvPowerSeries X (valRingCp p)} (hW : IsUnit W) (hΞ : Ξ.constantCoeff = 0)
    {F : MvPowerSeries X ℂ_[p]} (hF : F = seriesToCp W * expSubst (κ • seriesToCp Ξ))
    {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]} (hδ : δ 0 = 1) {G : MvPowerSeries (X × Fin 2) ℂ_[p]}
    (hG : G = ∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F) (t : ι → X) (T : Finset ι) :
    ∃ g : MvPowerSeries (X × Fin 2) (valRingCp p),
      (killCompl (Function.Embedding.sectL X 0) g).map (residue (valRingCp p)) =
        ∏ i ∈ T, (_root_.MvPowerSeries.pderiv _ (t i) Ξ).map (residue (valRingCp p)) ∧
      ∀ f : MvPolynomial (X × Fin 2) ℂ_[p],
        jet ℂ_[p] (f * ∏ i ∈ T, .X (t i, 1)) G = κ ^ #T * jet ℂ_[p] f (seriesToCp g * G) := by
  have h_log (i : ι) : ∃ B : MvPowerSeries (X × Fin 2) (valRingCp p), _root_.MvPowerSeries.pderiv _ (t i, 1) G =
      (κ • seriesToCp (copySubst 1 (_root_.MvPowerSeries.pderiv _ (t i) Ξ)) + seriesToCp B) * G := by
    obtain ⟨B, hB⟩ := exists_pderiv_mul_expSubst hW hΞ κ (t i)
    rw [← hF] at hB
    refine ⟨copySubst 1 B, ?_⟩
    simp [hG, pderiv_prod_copySubst_couplingSubst hδ hB, map_copySubst, Pi.one_def]
  obtain ⟨g, hg_res, hg_jet⟩ := exists_jet_mul_prod_X hκ h_log T
  exact ⟨g, by simp [← killCompl_map, hg_res, map_copySubst, killCompl_copySubst, ← Pi.one_def],
    hg_jet⟩

/-- Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`, where `Γ_a` is the sum of all
`z_τ ^ p ^ a * z_(pr a τ)`, and let `ν' = powerDegree p Φ₀ e j`, `ν'' = partnerDegree pr Φ₀ e j` be
the degrees of `∏ z_τ ^ (p ^ e τ * j τ)` and `∏ z_(τ⁺) ^ j τ`, `τ⁺ = pr (e τ) τ`, for a coupling
family (odd `e τ`, each coupling `z_τ ^ p ^ e τ * z_(τ⁺)`, `τ ∈ Φ₀`, of strictly lowest degree among
the `z_τ₁ ^ p ^ a * z_(τ⁺)` with `τ₁ ∈ Φ₀`, `a` odd and `pr a τ₁ = τ⁺`). Let `F = W exp (κ Ξ)` over
`ℂ_[p]`, with `W` integral and a unit, `l a 0` a unit for odd `a`, and `κ ∈ ℂ_[p]` of negative
valuation `v(κ)`. Let `δ 0 = 1` and let `∏_c F(δ_c z) = U` be integral with constant term `1`. Then
the coefficient of `z' ^ ν' * z'' ^ ν''` in the product `G = F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` given
by `couplingSubst δ` has valuation `|j| v(κ) - v(ν''!)`, where `|j| = ∑ j τ` and
`ν''! = ∏ (ν'' x)!`. -/
lemma IsCouplingFamily.norm_coeff_pairExponent {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e : Φ → ℕ}
    {l : ℕ → ℕ → valRingCp p} (he : IsCouplingFamily pr Φ₀ e)
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0)) {κ : ℂ_[p]} (hκ : 1 < ‖κ‖)
    {W U : MvPowerSeries (Φ × Unit) (valRingCp p)} (hW : IsUnit W) (hU : U.constantCoeff = 1)
    {F : MvPowerSeries (Φ × Unit) ℂ_[p]}
    (hF : F = seriesToCp W * expSubst (κ • seriesToCp (couplingSum {a : ℕ | Odd a} pr l)))
    {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]} (hδ : δ 0 = 1)
    (h_prod : ∏ c : Fin (n + 1), F.rescale (fun _ : Φ × Unit ↦ δ c) = seriesToCp U) (j : Φ → ℕ) :
    ‖∏ x : Φ × Unit, ((partnerDegree pr Φ₀ e j x)! : ℂ_[p])‖ *
        ‖coeff (pairExponent (powerDegree p Φ₀ e j) (partnerDegree pr Φ₀ e j))
          (∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F)‖ =
      ‖κ‖ ^ ∑ τ ∈ Φ₀, j τ := by
  classical
  -- Differentiating `G` in `z''` gives `κ ^ |j| g G` with `g ≡ ∏ (∂Ξ / ∂z_(τ⁺)) ^ j τ` at
  -- `z'' = 0`, where `G = U`; the coefficient of `z' ^ ν'` in `g U` is a unit.
  set ν' : Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : Φ × Unit →₀ ℕ := partnerDegree pr Φ₀ e j
  set G : MvPowerSeries ((Φ × Unit) × Fin 2) ℂ_[p] :=
    ∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F with hG
  -- `ν'₀` is the exponent of `z' ^ ν'` in the two copies of the variables.
  set ν'₀ : (Φ × Unit) × Fin 2 →₀ ℕ := ν'.mapDomain fun x : Φ × Unit ↦ (x, 0) with hν'₀
  -- Step 1: the derivatives in `z''`, taken `j τ` times at each `τ⁺`.
  obtain ⟨g, hg_res, hg_jet⟩ := exists_jet_prod_copySubst_couplingSubst hκ hW
    constantCoeff_couplingSum hF hδ hG (fun i : Σ _ : Φ, ℕ ↦ (pr (e i.1) i.1, ()))
    (Φ₀.sigma fun τ : Φ ↦ range (j τ))
  have h_jet : jet ℂ_[p] (.monomial (pairExponent ν' ν'') 1) G =
      κ ^ (∑ τ ∈ Φ₀, j τ) * jet ℂ_[p] (.monomial ν'₀ 1) (seriesToCp g * G) := by
    simp only [← monomial_mul_prod_X_partner pr Φ₀ e j ν', hg_jet, card_sigma, card_range, ν'',
      hν'₀]
  -- Step 2: put `z'' = 0`.
  let ι : Φ × Unit ↪ (Φ × Unit) × Fin 2 := Function.Embedding.sectL (Φ × Unit) 0
  have hG_zero : killCompl ι G = seriesToCp U := by
    simp [G, ι, killCompl_copySubst, couplingSubst, ← h_prod]
  have hg_zero : (killCompl ι g).map (residue (valRingCp p)) = ∏ τ ∈ Φ₀,
      (_root_.MvPowerSeries.pderiv _ (pr (e τ) τ, ()) (couplingSum {a : ℕ | Odd a} pr l)).map
        (residue (valRingCp p)) ^ j τ := by
    simp only [ι, hg_res, prod_sigma, prod_const, card_range]
  have h_unit : ‖coeff ν'₀ (seriesToCp g * G)‖ = 1 := by
    rw [show ν'₀ = ν'.embDomain ι from (Finsupp.embDomain_eq_mapDomain ι ν').symm,
      ← coeff_killCompl, map_mul, hG_zero, killCompl_map, ← map_mul,
      he.norm_coeff_powerDegree hl hg_zero hU]
  -- Step 3: pass from jets to coefficients and divide by `ν'!`.
  have h_fact : (ν'₀.prod fun (_ : (Φ × Unit) × Fin 2) (n : ℕ) ↦ (n ! : ℂ_[p])) =
      ∏ x : Φ × Unit, ((ν' x)! : ℂ_[p]) := by
    simp [hν'₀, Finsupp.prod_mapDomain_index_inj (Prod.mk_left_injective _), Finsupp.prod_fintype]
  rw [jet_monomial, jet_monomial, prod_factorial_pairExponent, h_fact] at h_jet
  have h_div : (∏ x : Φ × Unit, ((ν'' x)! : ℂ_[p])) * coeff (pairExponent ν' ν'') G =
      κ ^ (∑ τ ∈ Φ₀, j τ) * coeff ν'₀ (seriesToCp g * G) :=
    mul_left_cancel₀ (prod_ne_zero_iff.2 fun x _ ↦ cast_ne_zero.2 (factorial_ne_zero (ν' x)))
      (by linear_combination h_jet)
  rw [← norm_mul, h_div, norm_mul, h_unit, mul_one, norm_pow]

end couplings

namespace CMLattice

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) {p : ℕ} [Fact p.Prime]

/-- Let `d` be a prime `≡ 7 mod 8` (the class `PrimeSevenModEight d`). At a prime `p` inert in
`ℚ(√-d)` (that is, `(p / d) = -1`), `ρ_p (p + 1) = 1 / (p - 1)` for
`ρ_p = varpiValuation d p = 1 / (p² - 1)`. -/
lemma varpiValuation_mul_add_one_of_inert (h_inert : chiK d p = -1) :
    varpiValuation d p * (p + 1) = 1 / (p - 1) := by
  have hp : (1 : ℝ) < p := mod_cast Fact.out (p := p.Prime).one_lt
  rw [varpiValuation_of_inert h_inert, show (p : ℝ) ^ 2 - 1 = (p - 1) * (p + 1) by ring]
  field_simp [sub_ne_zero.2 hp.ne']

/-- Let `d` be a prime `≡ 7 mod 8` and let the prime `p` be inert in `ℚ(√-d)`, that is, the Legendre
symbol `chiK d p = (p / d)` is `-1`. If `v(ϖ) = ρ_p = varpiValuation d p = 1 / (p² - 1)`, then
`ϖ ^ (p + 1) / p` has valuation `1 / (p - 1) - 1`. -/
lemma norm_pow_div_of_inert {ϖ : ℂ_[p]} (h_inert : chiK d p = -1)
    (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p)) :
    ‖ϖ ^ (p + 1) / p‖ = p ^ (1 - 1 / (p - 1) : ℝ) := by
  have hp_pos : (0 : ℝ) < p := cast_pos.2 (Fact.out : p.Prime).pos
  have h_exponent : -varpiValuation d p * (p + 1 : ℕ) = -(1 / (p - 1) : ℝ) := by
    rw [neg_mul, cast_add_one, varpiValuation_mul_add_one_of_inert h_inert]
  calc ‖ϖ ^ (p + 1) / p‖ = (p : ℝ) ^ (-varpiValuation d p * (p + 1 : ℕ)) * p := by
        rw [norm_div, norm_pow, hϖ, norm_p_eq_inv, div_inv_eq_mul, Real.rpow_mul_natCast hp_pos.le]
    _ = p ^ (1 - 1 / (p - 1) : ℝ) := by
        rw [h_exponent, ← Real.rpow_add_one hp_pos.ne', neg_add_eq_sub]

/-- Let `d` be a prime `≡ 7 mod 8` and let the prime `p > 2` be inert in `ℚ(√-d)`. If `ϖ ∈ ℂ_[p]`
has valuation `ρ_p = varpiValuation d p = 1 / (p² - 1)`, then `ϖ ^ (p + 1) / p` has negative
valuation, that is, norm greater than `1`. -/
lemma one_lt_norm_pow_div_of_inert {ϖ : ℂ_[p]} (h_inert : chiK d p = -1)
    (hp : 2 < p) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p)) : 1 < ‖ϖ ^ (p + 1) / p‖ := by
  have hp_two : (2 : ℝ) < p := mod_cast hp
  rw [norm_pow_div_of_inert h_inert hϖ]
  refine Real.one_lt_rpow (by linarith) (sub_pos.2 ?_)
  rw [div_lt_one (by linarith)]
  linarith

omit [PrimeSevenModEight d] in
/-- Let `C : CMLattice d` be a CM lattice, let `θ` be the series over `ℂ_[p]` of its normalized
theta function `C.θ`, and suppose that `Θ = C.thetaProd μ m = ∏ θ(μ_i z) ^ m i` has the exponential
factorization `Θ(ϖ z) = W exp (κ Ξ)` with scalars `ϖ`, `κ ∈ ℂ_[p]`, integral series `W`, `Ξ` and
`Ξ(0) = 0`. Then `W` is a unit, since its constant term is `Θ(0) = 1`. -/
lemma isUnit_of_rescale_thetaProd_eq [PadicPlace p] {J X : Type} [Fintype J] [Fintype X]
    {μ : J → X → ℂ_[p]} {m : J → ℕ} {ϖ κ : ℂ_[p]} {W Ξ : MvPowerSeries X (valRingCp p)}
    (hΞ : Ξ.constantCoeff = 0)
    (hW : (C.thetaProd μ m).rescale (fun _ : X ↦ ϖ) = seriesToCp W * expSubst (κ • seriesToCp Ξ)) :
    IsUnit W := by
  have h_const : (W.constantCoeff : ℂ_[p]) = 1 := by
    simpa [constantCoeff_thetaProd, constantCoeff_subst_of_constantCoeff_eq_zero, hΞ] using
      (congrArg (coeff 0) hW).symm
  rw [isUnit_iff_constantCoeff, isUnit_integer_iff_norm_eq_one, h_const, norm_one]

/-- Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, let the linear forms `μ` be integral, let
`Θ = C.thetaProd μ m = ∏ θ(μ_i z) ^ m i`, where `θ` is the series over `ℂ_[p]` of the normalized
theta function `C.θ` (`PadicPlace p` fixes an embedding of `ℂ` in `ℂ_[p]`), and let `v(ϖ) ≥ ρ_p`,
where `ρ_p = varpiValuation d p` is `1 / (p - 1)`, `1 / (p² - 1)`, `1 / (2 p - 2)` for `p` split,
inert, ramified in `ℚ(√-d)`. There are six integral `δ_c` with `δ 0 = 1` such that `∏ Θ(δ_c ϖ z)`
is integral with constant term `1`. -/
lemma exists_prod_rescale_rescale_thetaProd_eq [PadicPlace p] {J X : Type} [Fintype J]
    [Fintype X] {μ : J → X → ℂ_[p]} (m : J → ℕ) {ϖ : ℂ_[p]}
    (hμ : ∀ (i : J) (x : X), ‖μ i x‖ ≤ 1) (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p)) :
    ∃ (δ : Fin 6 → ℂ_[p]) (U : MvPowerSeries X (valRingCp p)),
      δ 0 = 1 ∧ (∀ c : Fin 6, ‖δ c‖ ≤ 1) ∧ U.constantCoeff = 1 ∧
      ∏ c : Fin 6, ((C.thetaProd μ m).rescale fun _ : X ↦ ϖ).rescale (fun _ : X ↦ δ c) =
        seriesToCp U := by
  -- the product lies in `C.multiSeriesRing μ`, whose rescaled series are integral
  obtain ⟨δ, hδ, h_mem, -, h_const⟩ : ∃ δ : Fin 6 → ℤ_[p], δ 0 = 1 ∧
      C.scaledThetaProd μ m δ ∈ C.multiSeriesRing μ ∧
      (∃ V ∈ C.multiSeriesRing μ, C.scaledThetaProd μ m δ * V = 1) ∧
      constantCoeff (C.scaledThetaProd μ m δ) = 1 := C.exists_scaledThetaProd_mem_mul_eq_one μ m
  obtain ⟨U, hU : seriesToCp U = (C.scaledThetaProd μ m δ).rescale fun _ : X ↦ ϖ⟩ :=
    C.rescale_mem_range_seriesToCp_of_mem_multiSeriesRing hμ hϖ h_mem
  have hU_const : (U.constantCoeff : ℂ_[p]) = 1 := by simpa [h_const] using congrArg (coeff 0) hU
  refine ⟨fun c ↦ algebraMap ℚ_[p] ℂ_[p] (δ c), U, by simp [hδ], fun c ↦ ?_,
    Subtype.ext hU_const, ?_⟩
  · simpa using (δ c).norm_le_one
  · simp only [hU, scaledThetaProd, map_prod, rescale_rescale, mul_comm]

/-- Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, and let `θ`, `y` be the series over `ℂ_[p]`
of the normalized theta function `C.θ` and of the function `C.translatedY` of `℘` and `℘'` at
`z + t`. Let `Θ = C.thetaProd μ m = ∏ θ(μ_i z) ^ m i` for integral linear forms `μ_i`. The ring
`C.multiSeriesRing μ` consists of the integral series in the `y(μ_i z)`.

Let `p > 2` be inert, and let `Θ` have the normal form `Θ(ϖ z) = W exp (ϖ ^ (p + 1) / p * ∑ l a b •
Γ_a ^ p ^ b)` with `W` integral, `a` odd in the sum, `Γ_a` the sum of all
`z_τ ^ p ^ a * z_(pr a τ)`, `v(ϖ) = ρ_p = varpiValuation d p` and with `l a 0` a unit for odd `a`.
For a coupling family (odd `e τ`, each coupling `z_τ ^ p ^ e τ * z_(τ⁺)`, `τ ∈ Φ₀`,
`τ⁺ = pr (e τ) τ`, of strictly lowest degree among the `z_τ₁ ^ p ^ a * z_(τ⁺)` with `τ₁ ∈ Φ₀`, `a`
odd and `pr a τ₁ = τ⁺`) let `ν = ν' + ν''` be the degree of `∏ (z_τ ^ p ^ e τ * z_(τ⁺)) ^ j τ`, with
`ν' = powerDegree p Φ₀ e j` and `ν'' = partnerDegree pr Φ₀ e j`. Let `val₆(ν)` be the least
valuation of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over six copies, with
`H_c ∈ C.multiSeriesRing μ`. Then `v(ν''!) + val₆(ν) ≤ |j| / (p - 1) - |j| - ρ_p |ν|` with
`|j| = ∑ j τ` and `ν''! = ∏ (ν'' x)!`. -/
lemma leastValLE_partnerDegree_of_isCouplingFamily [PadicPlace p] {J Φ : Type}
    [Fintype J] [Fintype Φ] {μ : J → Φ × Unit → ℂ_[p]} {m : J → ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]}
    {l : ℕ → ℕ → valRingCp p} {Φ₀ : Finset Φ} {e : Φ → ℕ} (h_inert : chiK d p = -1) (hp : 2 < p)
    (hμ : ∀ (i : J) (x : Φ × Unit), ‖μ i x‖ ≤ 1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0))
    (hΘ : HasNormalForm (partnerExponents d p) pr ϖ l (C.thetaProd μ m))
    (he : IsCouplingFamily pr Φ₀ e) (j : Φ → ℕ) :
    C.LeastValLE μ m 6 (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j)
      ((∑ τ ∈ Φ₀, (j τ : ℝ)) / (p - 1) - ∑ τ ∈ Φ₀, (j τ : ℝ) -
        varpiValuation d p * (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j).degree -
        ∑ x : Φ × Unit, (padicValNat p (partnerDegree pr Φ₀ e j x)! : ℝ)) := by
  classical
  -- Substitute `z_0 = z' + z''` and `z_c = δ_c z'` in `∏ Θ(z_c)` and scale by `ϖ`; the coefficient
  -- of `z' ^ ν' * z'' ^ ν''` is given by `norm_coeff_pairExponent`.
  set ν' : Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : Φ × Unit →₀ ℕ := partnerDegree pr Φ₀ e j
  set ρ : ℝ := varpiValuation d p
  have hp_pos : (0 : ℝ) < p := by positivity
  rw [partnerExponents_of_inert h_inert] at hΘ
  obtain ⟨W, hW : (C.thetaProd μ m).rescale (fun _ : Φ × Unit ↦ ϖ) = seriesToCp W *
      expSubst ((ϖ ^ (p + 1) / p) • seriesToCp (couplingSum {a : ℕ | Odd a} pr l))⟩ := hΘ
  have hW_unit : IsUnit W := C.isUnit_of_rescale_thetaProd_eq constantCoeff_couplingSum hW
  have h_norm : ‖ϖ ^ (p + 1) / p‖ = p ^ (1 - 1 / (p - 1) : ℝ) :=
    norm_pow_div_of_inert h_inert hϖ
  -- The coefficient for the scaled series `Θ(ϖ z)`, with `∏ Θ(δ_c ϖ z) = U` integral.
  obtain ⟨δ, U, hδ_zero, hδ_le, hU_const, h_prod⟩ :
      ∃ (δ : Fin 6 → ℂ_[p]) (U : MvPowerSeries (Φ × Unit) (valRingCp p)),
        δ 0 = 1 ∧ (∀ c : Fin 6, ‖δ c‖ ≤ 1) ∧ U.constantCoeff = 1 ∧
        ∏ c : Fin 6, ((C.thetaProd μ m).rescale fun _ ↦ ϖ).rescale (fun _ ↦ δ c) = seriesToCp U :=
    C.exists_prod_rescale_rescale_thetaProd_eq m hμ hϖ.le
  have h_scaled : ‖∏ x : Φ × Unit, ((ν'' x)! : ℂ_[p])‖ * ‖coeff (pairExponent ν' ν'')
      (∏ c : Fin 6, copySubst (couplingSubst δ c) ((C.thetaProd μ m).rescale fun _ ↦ ϖ))‖ =
        ‖ϖ ^ (p + 1) / p‖ ^ ∑ τ ∈ Φ₀, j τ :=
    he.norm_coeff_pairExponent hl (one_lt_norm_pow_div_of_inert h_inert hp hϖ)
      hW_unit hU_const hW hδ_zero h_prod j
  -- Undoing the scaling by `ϖ` lowers the valuation by `ρ_p |ν|`.
  set G : MvPowerSeries ((Φ × Unit) × Fin 2) ℂ_[p] :=
    ∏ c : Fin 6, copySubst (couplingSubst δ c) (C.thetaProd μ m) with hG
  set valFact : ℝ := ∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ) with h_valFact
  set sumJ : ℝ := ∑ τ ∈ Φ₀, (j τ : ℝ) with h_sumJ
  have h_degree : (pairExponent ν' ν'').degree = (ν' + ν'').degree := by
    rw [← mapDomain_fst_pairExponent, Finsupp.degree_mapDomain]
  have h_fact : ‖∏ x : Φ × Unit, ((ν'' x)! : ℂ_[p])‖ = p ^ (-valFact) := by
    simp [h_valFact, norm_natCast_eq_inv_pow_padicValNat, factorial_ne_zero,
      Real.rpow_neg hp_pos.le, ← cast_sum, prod_pow_eq_pow_sum]
  have h_rpow : p ^ (-valFact + -ρ * (ν' + ν'').degree) * ‖coeff (pairExponent ν' ν'') G‖ =
      p ^ ((1 - 1 / (p - 1)) * sumJ) := by
    rw [coeff_prod_copySubst_rescale, norm_mul, norm_pow, h_degree, h_fact, hϖ, h_norm] at h_scaled
    rw [Real.rpow_add hp_pos, Real.rpow_mul_natCast hp_pos.le, mul_assoc, h_scaled, h_sumJ,
      ← cast_sum, Real.rpow_mul_natCast hp_pos.le]
  -- Solve for the norm of the coefficient.
  rw [mul_comm, ← eq_div_iff (by positivity), ← Real.rpow_sub hp_pos] at h_rpow
  -- The substitution is integral, so this coefficient bounds `val₆(ν)`.
  have h_le : (p : ℝ) ^ (-(sumJ / (p - 1) - sumJ - ρ * (ν' + ν'').degree - valFact)) ≤
      ‖coeff (pairExponent ν' ν'') (∏ c, copySubst (couplingSubst δ c) (1 * C.thetaProd μ m))‖ := by
    simp only [one_mul, ← hG, h_rpow]
    exact le_of_eq (by ring_nf)
  simpa only [mapDomain_fst_pairExponent] using
    leastValLE_of_copySubst (norm_couplingSubst_le_one hδ_le) (fun _ ↦ one_mem _) h_le

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- Couplings. Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, let `θ` be the series over `ℂ_[p]`
of its normalized theta function `C.θ`, let `p > 2` be inert in `ℚ(√-d)`, let the linear forms `μ`
be integral, and let the theta product `Θ = C.thetaProd μ m = ∏ θ(μ_i z) ^ m i` have the normal form
`Θ(ϖ z) = W exp (ϖ ^ (p + 1) / p * ∑ l a b • Γ_a ^ p ^ b)` with `W` integral, `a` odd in the sum,
`Γ_a` the sum of all `z_τ ^ p ^ a * z_(pr a τ)`, `v(ϖ) = ρ_p = varpiValuation d p` and `l a 0` a
unit for odd `a`. For a coupling family (odd `e τ`, each coupling `z_τ ^ p ^ e τ * z_(τ⁺)`,
`τ ∈ Φ₀`, `τ⁺ = pr (e τ) τ`, of strictly lowest degree among those with the partner `τ⁺`) let `ν'`
and `ν''` be the degrees of `∏ z_τ ^ (p ^ e τ * j τ)` and `∏ z_(τ⁺) ^ j τ`, and `ν = ν' + ν''`. Let
`val₆(ν)` be the least valuation of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over
six copies, with `H_c` in the ring `C.multiSeriesRing μ` of integral series in the `y(μ_i z)`, where
`y` is the series of `C.translatedY`. Then `val₆(ν) ≤ -|j|` and
`v(ν'! ν''!) + val₆(ν) ≤ γ_p |ν| - |j|`, where `|j| = ∑ j τ` and
`γ_p = gammaPrime d p = 1 / (p - 1) - ρ_p = p / (p² - 1)`. -/
lemma leastValLE_six_of_isCouplingFamily [PadicPlace p] {J Φ : Type}
    [Fintype J] [Fintype Φ] {μ : J → Φ × Unit → ℂ_[p]} {m : J → ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]}
    {l : ℕ → ℕ → valRingCp p} {Φ₀ : Finset Φ} {e : Φ → ℕ} (h_inert : chiK d p = -1) (hp : 2 < p)
    (hμ : ∀ (i : J) (x : Φ × Unit), ‖μ i x‖ ≤ 1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0))
    (hΘ : HasNormalForm (partnerExponents d p) pr ϖ l (C.thetaProd μ m))
    (he : IsCouplingFamily pr Φ₀ e) (j : Φ → ℕ) :
    C.LeastValLE μ m 6 (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j) (-∑ τ ∈ Φ₀, (j τ : ℝ)) ∧
    C.LeastValLE μ m 6 (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j)
      (gammaPrime d p * (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j).degree -
        ∑ τ ∈ Φ₀, (j τ : ℝ) -
        ∑ x : Φ × Unit, (padicValNat p (powerDegree p Φ₀ e j x)! : ℝ) -
        ∑ x : Φ × Unit, (padicValNat p (partnerDegree pr Φ₀ e j x)! : ℝ)) := by
  set ν' : Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : Φ × Unit →₀ ℕ := partnerDegree pr Φ₀ e j
  set ρ : ℝ := varpiValuation d p
  set sumJ : ℝ := ∑ τ ∈ Φ₀, (j τ : ℝ) with h_sumJ
  have h_val : C.LeastValLE μ m 6 (ν' + ν'') (sumJ / (p - 1) - sumJ - ρ * (ν' + ν'').degree -
      ∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ)) :=
    C.leastValLE_partnerDegree_of_isCouplingFamily h_inert hp hμ hϖ hl hΘ he j
  have h_degree : ((ν' + ν'').degree : ℝ) = ν'.degree + sumJ := by
    simp [ν'', sumJ, degree_partnerDegree]
  refine ⟨h_val.mono ?_, h_val.mono ?_⟩
  · -- `|ν| ≥ (p + 1) |j|` and `ρ_p (p + 1) = 1 / (p - 1)`
    have h_power : p * sumJ ≤ ν'.degree := by
      rw [degree_powerDegree, cast_sum, h_sumJ, mul_sum]
      exact sum_le_sum fun τ hτ ↦
        mod_cast Nat.mul_le_mul_right (j τ) (le_self_pow (he.odd τ hτ).pos.ne' p)
    have h_scale : sumJ / (p - 1) ≤ ρ * (ν' + ν'').degree := by
      rw [h_degree, ← one_div_mul_eq_div, ← varpiValuation_mul_add_one_of_inert h_inert, mul_assoc,
        _root_.add_one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add_left h_power _) (varpiValuation_nonneg d p)
    linarith [show 0 ≤ ∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ) by positivity]
  · -- `v(ν'!) ≤ |ν'| / (p - 1)` and `|ν| = |ν'| + |j|`
    have h_legendre : ∑ x : Φ × Unit, (padicValNat p (ν' x)! : ℝ) ≤ ν'.degree / (p - 1) := by
      rw [Finsupp.degree_eq_sum, cast_sum, Finset.sum_div]
      exact sum_le_sum fun x _ ↦ (padicValNat_factorial_mem_Icc (Nat.lt_pow_self (by lia))).2
    rw [gammaPrime, sub_mul, one_div_mul_eq_div, h_degree, add_div]
    linarith

end CMLattice

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Sharpness.NearPairs
attribute [-instance] _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Near pairs of `b`-places and the losses in the sharpness bound

This file studies places at a prime `p` that does not split in `K = ℚ(√-d)`, their partners, and the
`b`-places among them. A near pair is a `b`-place whose partner at an exponent `e < l₀ / 2` in `I_p`
is a `b`-place; `I_p` is the set of odd numbers, or of all `e ≥ 1` if `p = d`. For non-split `p ≤ k`
the `b`-places are sparse along the powers `(-p) ^ j` with `j < l₀`. For `p = d` there are no near
pairs. Writing `v` for the `p`-adic valuation, the file then bounds the losses in the sharpness
bound: for `p ≤ k` the terms of the sums `R_τ = D.partnerMinSum p τ` not coming from a near pair are
covered by `v(B)` for a product `B` of consecutive integers.

Notions from other files:
* `New.Data P`: the data over the parameters `P = (q₀, d)`, with the size parameters `b`, `x`, `x₁`,
  `k`, the exponent `s` and the group `D.Φ` of infinite places of the field `E`.
* `l₀ = New.l₀ D.towerExp`: the least power of `3` above `27 s`, where `2 ^ s = m ^ 22`.
* `D.bPlaces`, `D.weight`: the set of `b`-places and the weight `κ` of a place, equal to `b` at the
  `b`-places and to `a / x₁` elsewhere, where `a = x b`.
* `D.placeOfInt ν`: the place named by the integer `ν`; the partner of `τ` at the exponent `e` is
  `P.partner D.towerExp p e τ = D.placeOfInt (-p ^ e) * τ`.
* `P.placeClass`: the class of a place modulo a divisor of `q₁ = towerDeg s * q₀`.
* `chiK d`: the character `χ_K = (· / d)`; `p` does not split in `K` if `χ_K(p) ≠ 1`.
* `positivePartnerExponents d p`, `piPrimeValuation d p`, `gammaPrime d p`: the set `I_p`, which is
  empty if `p` splits, and the numbers `v(π_p)` and `γ_p = v(π_p) ∑_{e ∈ I_p} p⁻ᵉ`.

## Main definitions and results

* `New.Data.summable_posPart_sub_weight`: the series in the predicted valuation `S_p` converges.
* `New.Data.notMem_bPlaces_of_two_partners`: sparseness of the `b`-places along the powers of `-p`.
* `New.Data.IsNearPair.exponent_unique`, `New.Data.IsNearPair.eq_and_eq_of_partner_eq`,
  `New.Data.IsNearPair.end_ne_start`: for non-split `p ≤ k` no place occurs twice among the starts
  and ends of near pairs; two pairs that share a place contradict sparseness.
* `New.Data.lossProduct`: a product `B` of `n♯ = ⌈6 b / k⌉` consecutive integers, the last ones up
  to `l` if `n♯ ≤ l`, with `v(n♯!) ≤ v(B)` and `v(l!) ≤ v((l - n♯)₊!) + v(B)`.
* `New.Data.mul_sum_weight_sub_localPrimeSumTotal`: `γ_p |κ| - S_p = v(π_p) ∑ R_τ`, where `|κ|` is
  the sum of the weights.
* `New.Data.partnerMinSum_le`, `New.Data.error_le_padicValNat_lossProduct`: for `p ≤ k` the terms of
  `R_τ` other than that of a near pair are covered by `v(B)`.

## Relation to the literature

Legendre's formula for `v(n!)` is classical.
-/

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.Parameters

/-! ## The losses allowed in the sharpness bound -/

namespace New

/-- The `p`-adic valuation is monotone for divisibility of nonzero natural numbers. -/
lemma padicValNat_mono_of_dvd {p : ℕ} [hp : Fact p.Prime] {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    padicValNat p a ≤ padicValNat p b :=
  (padicValNat_dvd_iff_le hb).1 (pow_padicValNat_dvd.trans hab)

/-- One step of Legendre's formula: for the `p`-adic valuation `v = padicValNat p`,
`v(n!) = ⌊n / p⌋ + v(⌊n / p⌋!)`. -/
lemma padicValNat_factorial_eq_div_add {p : ℕ} [Fact p.Prime] (n : ℕ) :
    padicValNat p n ! = n / p + padicValNat p (n / p)! := by
  rw [← padicValNat_mul_div_factorial, padicValNat_factorial_mul, add_comm]

namespace Data

variable {P : Parameters}

lemma lossProduct_ne_zero (D : Data P) (l : ℕ) : D.lossProduct l ≠ 0 := (ascFactorial_pos _ _).ne'

/-- `v(n♯!) ≤ v(B)` for the `p`-adic valuation `v = padicValNat p`, as the product
`B = D.lossProduct l` of `n♯ = D.lossFactorCount` consecutive integers is a multiple of `n♯!`. -/
lemma padicValNat_factorial_lossFactorCount_le (D : Data P) {p : ℕ} [Fact p.Prime] (l : ℕ) :
    padicValNat p D.lossFactorCount ! ≤ padicValNat p (D.lossProduct l) :=
  padicValNat_mono_of_dvd (factorial_dvd_ascFactorial _ _) (D.lossProduct_ne_zero l)

/-- `v(l!) ≤ v(l⁻!) + v(B)` with `v = padicValNat p`, for `l⁻ = (l - n♯)₊`, `n♯ = D.lossFactorCount`
and the product `B = D.lossProduct l` of the `n♯` integers after `l⁻`, as `l!` divides
`(l⁻ + n♯)! = l⁻! B`. -/
lemma padicValNat_factorial_le_add_lossProduct (D : Data P) {p : ℕ} [Fact p.Prime] (l : ℕ) :
    padicValNat p l ! ≤
      padicValNat p (l - D.lossFactorCount)! + padicValNat p (D.lossProduct l) := by
  rw [← padicValNat.mul (factorial_ne_zero _) (D.lossProduct_ne_zero l), lossProduct,
    factorial_mul_ascFactorial]
  exact padicValNat_mono_of_dvd (factorial_dvd_factorial le_tsub_add) (factorial_ne_zero _)

/-- `x ^ 42 ≤ n♯ = ⌈6 b / k⌉` for the numbers `x`, `b` and `k` of the data `D`, as `b` is far larger
than `x` and `k`. -/
lemma x_pow_le_lossFactorCount (D : Data P) : D.x ^ 42 ≤ D.lossFactorCount :=
  (D.le_of_hasLogBound : D.x ^ 42 ≤ (⌈6 * D.b / D.k⌉₊ : ℝ))

end Data

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Sharpness.Cases
attribute [-instance] _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.CMLattice end GRHReadable.New.CMLattice
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The valuation bound `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)` for every prime

Let `w` be a tight frame of length `M` with a linear form of unit coefficients, and let `val₆` and
`val₁₂` be the least valuations on six and twelve copies along `w`. This file proves the bound
`v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)` for every prime `p` and every degree `l` near the weights,
that is, with `κ(τ) ≤ l_τ ≤ κ(τ) + x ^ 42` at all places `τ`. Here `v` is the `p`-adic valuation,
`l! = ∏ l_τ!`, and `x = D.x` is the length of the prime sum.

## Main definitions and results

* `New.Parameters.resolutionForms`: the linear forms of a resolution, read in `ℂ_p`.
* `New.Data.isResolution_resolutionVectors`: a tight frame of length `M`, divided by an integer of
  `K` of norm `M`, is a resolution of the identity.
* `New.Data.leastValLE_six_zero_of_inert`: at an inert prime, `val₆(ν) ≤ 0` in all degrees.
* `New.Data.exists_hasNormalForm_resolutionForms`: at an inert prime the theta product along the
  frame has a normal form with unit leading coefficients.
* `New.Data.leastValLE_twelve`: `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)` for every prime `p`.

Notions from other files:
* `IsTightFrame w c M`: the `w_i` lie in the lattice `𝔞₀` of `E` and satisfy
  `∑ c_i σ(w_i) conj (τ(w_i)) = M δ_(σ τ)` for all places `σ`, `τ` of the CM type.
* `C.LeastValLE μ c n ν r`: `val_n(ν) ≤ r`, where `val_n(ν)` is the least valuation of a coefficient
  of degree `ν` in a product of `n` copies of `Θ = ∏ θ(μ_i z) ^ c_i` times integral series.
* `chiK P.d p`: the character of `K = ℚ(√-d)`; it is `1`, `-1`, `0` for split, inert, ramified `p`.
* `gammaPrime P.d p`, `partnerExponents P.d p`: the rate `γ_p`, and the set `I_p°` of exponents (the
  odd numbers if `p` is inert, all numbers if `p = d`); `I_p` consists of its positive elements.
* `D.weight τ`, `P.partner D.towerExp p e τ`: the weight `κ(τ)` and the partner `-p ^ e * τ` of a
  place `τ`.
* `l₀ = New.l₀ D.towerExp`: the range of exponents in which the `b`-places are sparse.
* `D.localPrimeSumTotal p`, `D.lossProduct l_τ`: the predicted valuation
  `S_p = ∑ D.localPrimeSum p κ(τ) τ`, and the product `B_τ` of the `n♯ = D.lossFactorCount` integers
  after `(l_τ - n♯)₊`.
* `P.cmCurve`: the curve `ℂ / Ω₀ 𝓞_K`, whose theta series is `θ`.
-/

/-!
## Least valuations along a tight frame at non-split primes

A prime that does not split in `K` does not divide `q₁ M`, where `q₁ = D.q₁`.
-/

section SharpnessFrame

open _root_.MvPowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.ComplexConjugate _root_.NumberField

namespace New
variable {p : ℕ} [Fact p.Prime]

/-- If `N y` is an algebraic integer for a natural number `N` prime to `p`, then `y` is integral at
all places above `p`. -/
lemma isIntegralAbove_of_isIntegral_mul {E : Type} [Field E] [CMType E] {N : ℕ} {y : E}
    (hN : ¬p ∣ N) (hy : IsIntegral ℤ (N * y)) : IsIntegralAbove p y := by
  intro v hv
  have hN_val : v.valuation E (N : E) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 E) E), v.valuation_eq_one_iff_notMem]
    exact mt (v.natCast_mem_iff_dvd hv).1 hN
  have h_val : v.valuation E (N * y) ≤ 1 := v.valuation_le_one (⟨N * y, hy⟩ : 𝓞 E)
  rwa [map_mul, hN_val, one_mul] at h_val

variable [PadicPlace p] {J : Type} [Fintype J]

/-- Multiplying the linear forms `μ_j` by `s` turns the product `Θ(z) = ∏ θ(μ_j z) ^ m j` of copies
of the theta series of `C` into `Θ(s z)`. -/
lemma CMLattice.thetaProd_smul {d : ℕ} (C : CMLattice d) {X : Type} [Fintype X]
    (μ : J → X → ℂ_[p]) (m : J → ℕ) (s : ℂ_[p]) :
    C.thetaProd (s • μ) m = (C.thetaProd μ m).rescale fun _ : X ↦ s := by
  simp only [thetaProd, map_prod, map_pow, rescale_subst_linearSeries,
    subst_rescale_eq_subst_smul _ (.of_constantCoeff_zero (constantCoeff_linearSeries _))]
  simp [linearSeries, smul_sum, smul_smul]

namespace Data

variable {P : Parameters}

lemma piMBar_mul_conj (D : Data P) : D.piMBar * conj (D.piMBar : ℂ) = D.M := by
  simpa [M] using congrArg (fun z : 𝓞 P.K ↦ (z : ℂ)) D.piMBar_mul_star

lemma coe_piMBar_ne_zero (D : Data P) : (D.piMBar : ℂ) ≠ 0 :=
  left_ne_zero_of_mul (D.piMBar_mul_conj.trans_ne (cast_ne_zero.2 (NeZero.ne D.M)))

omit [Fintype J] in
lemma phi_resolutionVectors (D : Data P) {w : J → D.E} (τ : D.Φ) (i : J) :
    New.Φ τ (D.resolutionVectors w i ()) = New.Φ τ (w i) / D.piMBar := by
  rw [resolutionVectors, map_div₀, P.phi_algebraMap]

/-- Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E`, a cyclotomic
extension of the imaginary quadratic field `K = ℚ(√-d)` (`d = P.d`), and the places `τ ∈ D.Φ` of
its CM type. Let `w` be a tight frame of length `M = D.M` with multiplicities `c`: the `w_i` lie in
the lattice `𝔞₀` of `E`, and `∑ c_i σ(w_i) conj (τ(w_i)) = M δ_(σ τ)` for all `σ, τ ∈ D.Φ`. Then
the vectors `u_i = w_i / π̄_M`, where the integer `π̄_M = D.piMBar` of `K` has norm `M`, are a
resolution of the identity: `z = ∑ c_i (u_i† z) u_i` for all complex vectors `z` indexed by the
places, where `u_i† z = ∑ conj (τ u_i) z_τ` is a sum over the places `τ`. -/
lemma isResolution_resolutionVectors (D : Data P) {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) : IsResolution (D.resolutionVectors w) c := by
  rintro ⟨σ, ⟨⟩⟩ ⟨τ, ⟨⟩⟩
  have h_gram : ∑ i : J, c i * (New.Φ σ (w i) * conj (New.Φ τ (w i))) =
      if σ = τ then (D.M : ℂ) else 0 := hw.sum_mul_conj σ τ
  calc ∑ i : J, c i * (New.Φ σ (D.resolutionVectors w i ()) * dagger (D.resolutionVectors w i)
         (τ, ()))
      = (∑ i : J, c i * (New.Φ σ (w i) * conj (New.Φ τ (w i)))) / D.M := by
        simp only [sum_div, dagger, phi_resolutionVectors, map_div₀, _root_.div_mul_div_comm,
          piMBar_mul_conj, mul_div_assoc]
    _ = if (σ, ()) = (τ, ()) then 1 else 0 := by simp [h_gram, ite_div, NeZero.ne D.M]

omit [Fintype J] in
/-- The forms of `w` are the scale `𝔰 = D.taylorScale` times the forms `z ↦ u† z` of the vectors
`u_i = w_i / π̄_M`. -/
lemma resolutionForms_eq_smul (D : Data P) {w : J → D.E} :
    P.resolutionForms D.towerExp w = (D.taylorScale : ℂ_[p]) • daggerForms
      (D.resolutionVectors w) := by
  ext i ⟨τ, ⟨⟩⟩
  simp only [Parameters.resolutionForms, taylorScale, daggerForms, dagger, Pi.smul_apply,
    smul_eq_mul,
    phi_resolutionVectors, ← map_mul ιₚ, map_div₀ (starRingEnd ℂ)]
  rw [mul_assoc, mul_div_cancel₀ _ ((map_ne_zero _).2 D.coe_piMBar_ne_zero)]

/-- A prime `p` that does not split in `K` (`χ_K(p) ≠ 1`) does not divide `q₁ M`, where `q₁ = D.q₁`
is the order of the root of unity that generates `E` over `K` and the level `M = D.M` is the
product of the two primes `D.levelPrime i`. -/
lemma not_dvd_q₁_mul_M (D : Data P) (h_nonsplit : chiK P.d p ≠ 1) : ¬p ∣ D.q₁ * D.M := by
  have hp : p.Prime := Fact.out
  have h_level (i : Fin 2) : ¬p ∣ D.levelPrime i := fun h_dvd ↦ by
    obtain rfl : p = D.levelPrime i := (prime_dvd_prime_iff_eq hp (D.levelPrime_prime i)).1 h_dvd
    exact h_nonsplit (Parameters.chiK_eq_one_of_modEq_one (D.levelPrime_modEq_one i))
  exact hp.not_dvd_mul (fun h_dvd ↦ h_nonsplit (P.chiK_eq_one_of_dvd hp h_dvd))
    (hp.not_dvd_mul (h_level 0) (h_level 1))

/-- Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` over the
imaginary quadratic field `K = ℚ(√-d)` (`d = P.d`). Let `w` be a tight frame of length `M = D.M`
with multiplicities `c`: the `w_i` lie in the lattice `𝔞₀` of `E`, and
`∑ c_i σ(w_i) conj (τ(w_i)) = M δ_(σ τ)` for all places `σ`, `τ` of the CM type. Let `p` be a prime
that does not split in `K` (`χ_K(p) ≠ 1`). Then `u_i = w_i / π̄_M`, where `π̄_M = D.piMBar` has norm
`M`, is integral at every finite place `v` of `E` above `p`, that is, its `v`-adic absolute value is
at most `1`. -/
lemma isIntegralAbove_resolutionVectors (D : Data P) {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) (h_nonsplit : chiK P.d p ≠ 1) (i : J) (x : Unit) :
    IsIntegralAbove p (D.resolutionVectors w i x) := by
  cases x
  -- `q₁ M u = (q₁ w) π_M`, and `q₁ w` is an integer because `q₁ 𝔞₀ ⊆ 𝓞 E`
  refine isIntegralAbove_of_isIntegral_mul (D.not_dvd_q₁_mul_M h_nonsplit) ?_
  have h_int : IsIntegral ℤ (D.q₁ * w i) := by
    refine algebraMap_mem_Ô.1 ?_
    have h_mem_Ô : (D.q₁ : 𝔸f D.E) * P.α D.towerExp * finiteImage w i ∈ Ô D.E :=
      mul_mem P.q₁_mul_alpha_mem (hw.finiteImage_mem i)
    -- `finiteImage w i = α⁻¹ w_i`, so the idele `α` of `𝔞₀` cancels
    simpa [mul_assoc, finiteImage, WeilData.α] using h_mem_Ô
  have h_eq : (D.q₁ * D.M : ℕ) * D.resolutionVectors w i () =
      D.q₁ * w i * algebraMap P.K (P.E D.towerExp) (star D.piMBar : 𝓞 P.K) := by
    apply (New.Φ (1 : D.Φ)).injective
    simp only [map_mul, map_natCast, cast_mul D.q₁, phi_resolutionVectors, P.phi_algebraMap,
      show ((star D.piMBar : 𝓞 P.K) : ℂ) = conj (D.piMBar : ℂ) by simp, ← piMBar_mul_conj]
    field [D.coe_piMBar_ne_zero]
  rw [h_eq]
  exact h_int.mul (RingOfIntegers.isIntegral_coe (star D.piMBar)).algebraMap

/-- Let `D` be admissible data for the parameters `P`: the CM field `E = D.E` is generated over
`K = ℚ(√-d)` by a root of unity of order `q₁ = D.q₁`, and the level `M = D.M` is the product of the
two primes `D.levelPrime i`. For every prime `p` that does not divide `q₁ M` the scale
`𝔰 = D.taylorScale` is a `p`-adic unit. The scale is the complex number `periodFactor * π_M`, read
in `ℂ_p` by the homomorphism `ιₚ : ℂ → ℂ_p` of `PadicPlace p`. -/
lemma norm_taylorScale_eq_one_of_not_dvd (D : Data P) (h_not_dvd : ¬p ∣ D.q₁ * D.M) :
    ‖(D.taylorScale : ℂ_[p])‖ = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hN₁, hM⟩ : ¬p ∣ D.q₁ ∧ ¬p ∣ D.M := not_or.1 (mt hp.dvd_mul.2 h_not_dvd)
  -- `π_M` and `π̄_M` are integers whose product `M` is a unit
  have h_prod : ‖ιₚ (D.piMBar : ℂ)‖ * ‖ιₚ (conj (D.piMBar : ℂ))‖ = 1 := by
    rw [← norm_mul, ← map_mul, piMBar_mul_conj, map_natCast]
    exact (hp.coprime_iff_not_dvd.2 hM).norm_natCast_eq_one _
  have h_le : ‖ιₚ (D.piMBar : ℂ)‖ ≤ 1 := norm_ringOfIntegers_le (ιₚ.comp P.K.subtype) D.piMBar
  have h_conj : ‖ιₚ (conj (D.piMBar : ℂ))‖ = 1 :=
    (norm_ringOfIntegers_le (ιₚ.comp ((starRingEnd ℂ).comp P.K.subtype)) D.piMBar).antisymm
      (h_prod.ge.trans (mul_le_of_le_one_left (norm_nonneg _) h_le))
  rw [taylorScale, map_mul, norm_mul, P.norm_iota_periodFactor_eq_one _ hN₁, h_conj, one_mul]

/-- The scale `𝔰 = D.taylorScale` is a `p`-adic unit for every prime `p` that does not split in `K`
(`χ_K(p) ≠ 1`). -/
lemma norm_taylorScale (D : Data P) (h_nonsplit : chiK P.d p ≠ 1) :
    ‖(D.taylorScale : ℂ_[p])‖ = 1 :=
  D.norm_taylorScale_eq_one_of_not_dvd (D.not_dvd_q₁_mul_M h_nonsplit)

/-- Let `D` be admissible data for the parameters `P`, `p` a prime that is inert in `K = ℚ(√-d)`,
and `w` a tight frame of length `M = D.M` with multiplicities `c`. Then `val₆(ν) ≤ 0` for every
degree `ν`, a multi-index over the places `τ ∈ D.Φ`. -/
lemma leastValLE_six_zero_of_inert (D : Data P) {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) (h_inert : chiK P.d p = -1) (ν : D.Φ × Unit →₀ ℕ) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6 ν 0 := by
  have h_nonsplit : chiK P.d p ≠ 1 := by norm_num [h_inert]
  -- `∑ c_i τ(u_i) 𝔰 u_i† z = 𝔰 z_τ`, with integral coefficients `c_i τ(u_i)`
  let a (x : D.Φ × Unit) (i : J) : valRingCp p :=
    c i * ⟨ιₚ (New.Φ x.1 (D.resolutionVectors w i x.2)),
    (D.isIntegralAbove_resolutionVectors hw h_nonsplit i x.2).norm_le_one (ιₚ.comp (New.Φ x.1))⟩
  refine P.cmCurve.leastValLE_zero_of_span c (D.norm_taylorScale h_nonsplit) (a := a)
    (fun x y ↦ ?_) ν
  calc ∑ i, (a x i : ℂ_[p]) * P.resolutionForms D.towerExp w i y
      = D.taylorScale * ιₚ (∑ i, c i *
          (New.Φ x.1 (D.resolutionVectors w i x.2) * dagger (D.resolutionVectors w i) y)) := by
        simp [a, resolutionForms_eq_smul, daggerForms, mul_sum, mul_assoc, mul_left_comm]
    _ = if x = y then D.taylorScale else 0 := by
        simp [D.isResolution_resolutionVectors hw x y, apply_ite ιₚ]

/-- Let `D` be admissible data for the parameters `P` and `p` a prime that is inert in `K = ℚ(√-d)`.
For a tight frame `w` of length `M = D.M` with multiplicities `c`, the theta product
`Θ = ∏ θ(μ_i z) ^ c_i` of the curve `P.cmCurve` along the linear forms
`μ = P.resolutionForms D.towerExp w` has a normal form `Θ(ϖ z) = W exp (c_ϖ ∑ λ_(e j) Γ_e ^ p ^ j)`:
the series `W` in the variables `z_τ` and the numbers `λ_(e j) = lam e j` are integral,
`c_ϖ = ϖ ^ (p + 1) / p`, and `Γ_e` is the coupling `∑ z_τ ^ p ^ e * z_(-p ^ e * τ)` of the places
`τ` with their partners, for `e` in `partnerExponents P.d p`, the set of odd numbers. Moreover `ϖ`
has valuation `ρ_p = varpiValuation P.d p = 1 / (p² - 1)`, and `λ_(e 0)` is a unit for odd `e`. -/
lemma exists_hasNormalForm_resolutionForms (D : Data P) {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) (h_inert : chiK P.d p = -1) :
    ∃ (ϖ : ℂ_[p]) (lam : ℕ → ℕ → valRingCp p),
      ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
      (∀ e : ℕ, Odd e → IsUnit (lam e 0)) ∧
      HasNormalForm (partnerExponents P.d p) (P.partner D.towerExp p) ϖ lam
        (P.cmCurve.thetaProd (P.resolutionForms D.towerExp w) c) := by
  have h_nonsplit : chiK P.d p ≠ 1 := by norm_num [h_inert]
  obtain ⟨ϖ, lam, hϖ, h_lam_unit, h_form⟩ := P.exists_hasNormalForm D.towerExp h_nonsplit
  have hΘ : HasNormalForm (partnerExponents P.d p) (P.partner D.towerExp p) ϖ lam
      (P.cmCurve.thetaProd (daggerForms (D.resolutionVectors w)) c) := by
    simpa only [mul_one] using h_form (D.resolutionVectors w) c
      (D.isResolution_resolutionVectors hw)
      (D.isIntegralAbove_resolutionVectors hw h_nonsplit) 1 (one_mem _)
  -- the scale `𝔰` is a unit, so it keeps the `λ_(e 0)` units
  let 𝔰 : valRingCp p := ⟨D.taylorScale, (D.norm_taylorScale h_nonsplit).le⟩
  have h𝔰 : IsUnit 𝔰 := isUnit_integer_iff_norm_eq_one.2 (D.norm_taylorScale h_nonsplit)
  refine ⟨ϖ, fun e j ↦ 𝔰 ^ ((p ^ e + 1) * p ^ j) * lam e j, hϖ,
    fun e he ↦ (h𝔰.pow _).mul (h_lam_unit h_inert e he), ?_⟩
  rw [resolutionForms_eq_smul, CMLattice.thetaProd_smul]
  exact hΘ.rescale 𝔰

/-- If `w`, taken `c i` times, is a tight frame with frame bound `M = D.M` (`IsTightFrame w c D.M`),
then every coefficient of the forms `P.resolutionForms D.towerExp w` has `p`-adic norm at most `1`,
for every prime `p`. -/
lemma norm_resolutionForms_le_one (D : Data P) {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) (i : J) (x : D.Φ × Unit) :
    ‖(P.resolutionForms D.towerExp w i x : ℂ_[p])‖ ≤ 1 :=
  Parameters.norm_periodFactor_mul_conj_le_one (hw.finiteImage_mem i) x.1

end Data

end New

end SharpnessFrame

/-!
## The valuation bound on twelve copies

For non-split `p`, six copies carry couplings and six supply the remaining degrees. The three cases
are split `p`, inert `p > k` (all places are coupled with exponent `1`) and non-split `p ≤ k` (the
couplings follow the near pairs `D.IsNearPair`). They cover all primes, as the ramified prime `d` is
at most `k = D.k`.
-/

section SharpnessCases

open _root_.MvPowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.CMLattice

namespace New.Data

variable {P : Parameters}

/-- If the degree `l` is near the weights, that is, `κ(τ) ≤ l_τ ≤ κ(τ) + x ^ 42` at all places `τ`,
then each `l_τ` is at most `2 b`, where `b = D.b` is the weight at the `b`-places. -/
lemma le_two_mul_b (D : Data P) {l : D.Φ × Unit →₀ ℕ} (hl : D.IsNearWeights l)
    (place : D.Φ × Unit) : l place ≤ 2 * D.b :=
  (hl.le_weight_add place.1).trans (D.weight_add_x_pow_le_two_mul_b place.1)

/-- Let `p` be a prime with `D.k < p`, and let the degree `l` be near the weights. Then at each
place `τ` the number `⌊(l_τ - n♯)₊ / p⌋` is at most `n♯ = D.lossFactorCount = ⌈6 * D.b / D.k⌉`. -/
lemma div_le_lossFactorCount (D : Data P) {p : ℕ} [Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    (hl : D.IsNearWeights l) (hk : D.k < p) (place : D.Φ × Unit) :
    (l place - D.lossFactorCount) / p ≤ D.lossFactorCount := by
  have hk_pos : (0 : ℝ) < D.k := mod_cast D.k_pos
  rw [← cast_le (α := ℝ)]
  calc (((l place - D.lossFactorCount) / p : ℕ) : ℝ) ≤ l place / p := by
        grw [cast_div_le, Nat.sub_le]
    _ ≤ 2 * D.b / D.k := by grw [D.le_two_mul_b hl, ← hk]
    _ ≤ 6 * D.b / D.k := by grw [show (2 : ℝ) ≤ 6 by norm_num]
    _ ≤ D.lossFactorCount := le_ceil _

/-- At a prime `p` that is inert in `ℚ(√-d)`, `d = P.d` (`χ_K(p) = -1`), the local prime sum
`D.localPrimeSum p κ(τ) τ = ∑ (κ(τ) / p ^ e - κ(-p ^ e * τ))₊` over odd `e` at a place `τ ∈ D.Φ` of
the CM type is at least its term for `e = 1`. -/
lemma posPart_le_localPrimeSum (D : Data P) {p : ℕ} [Fact p.Prime] (h_inert : chiK P.d p = -1)
    (τ : D.Φ) :
    (D.weight τ / p - D.weight (P.partner D.towerExp p 1 τ) : ℝ)⁺ ≤
      D.localPrimeSum p (D.weight τ) τ := by
  have h_ne : p ≠ P.d := ne_of_chiK_ne_zero (by simp [h_inert])
  let t (e : ℕ) : ℝ := if e ∈ positivePartnerExponents P.d p then
    (D.weight τ / p ^ e - D.weight (D.placeOfInt (-p ^ e) * τ))⁺ else 0
  calc _ = t 1 := by simp [t, partner, one_mem_positivePartnerExponents, h_inert]
    _ ≤ ∑' e : ℕ, t e :=
      (D.summable_posPart_sub_weight p (D.weight τ) τ).le_tsum 1 fun e _ ↦ by positivity
    _ = D.localPrimeSum p (D.weight τ) τ := by
      rw [localPrimeSum, piPrimeValuation_of_ne h_ne, one_mul]

/-- Let `p > D.k` be a prime that is inert in `ℚ(√-d)` and let the degrees `l_τ` lie between the
weights `κ(τ) = D.weight τ` and `κ(τ) + D.x ^ 42`. Put `i_τ = ⌊(l_τ - n♯)₊ / p⌋` with
`n♯ = D.lossFactorCount = ⌈6 b / k⌉`, and `j_τ = min i_τ l_(-p τ)` with the partner `-p τ` of `τ`.
Then `v(l_τ!) - j_τ` exceeds the local prime sum `D.localPrimeSum p κ(τ) τ = ∑ (κ(τ) / p ^ e - κ(-p
^ e τ))₊` (over odd `e`) by at most `2 v(B_τ)`. -/
lemma padicValNat_factorial_sub_min_le (D : Data P) {p : ℕ} [Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    (hl : D.IsNearWeights l) (h_inert : chiK P.d p = -1) (hk : D.k < p) (τ : D.Φ) :
    (padicValNat p (l (τ, ()))! : ℝ) -
        (min ((l (τ, ()) - D.lossFactorCount) / p) (l (P.partner D.towerExp p 1 τ, ())) : ℕ) ≤
      D.localPrimeSum p (D.weight τ) τ + 2 * padicValNat p (D.lossProduct (l (τ, ()))) := by
  set i : ℕ := (l (τ, ()) - D.lossFactorCount) / p with hi
  set B : ℕ := D.lossProduct (l (τ, ()))
  have h_fact : padicValNat p i ! ≤ padicValNat p B :=
    (padicValNat_mono_of_dvd (factorial_dvd_factorial (D.div_le_lossFactorCount hl hk _))
      (factorial_ne_zero _)).trans (D.padicValNat_factorial_lossFactorCount_le _)
  have h_val : padicValNat p (l (τ, ()))! ≤ i + 2 * padicValNat p B :=
    calc _ ≤ padicValNat p (l (τ, ()) - D.lossFactorCount)! + padicValNat p B :=
          D.padicValNat_factorial_le_add_lossProduct _
      _ = i + padicValNat p i ! + padicValNat p B := by rw [padicValNat_factorial_eq_div_add]
      _ ≤ i + 2 * padicValNat p B := by lia
  have h_sub_le_weight : ((l (τ, ()) - D.lossFactorCount : ℕ) : ℝ) ≤ D.weight τ := by
    rw [cast_le, tsub_le_iff_right, ← cast_le (α := ℝ), cast_add]
    linarith [hl.le_weight_add τ, D.x_pow_le_lossFactorCount]
  have h_quot : (i : ℝ) ≤ D.weight τ / p := by grw [hi, cast_div_le, h_sub_le_weight]
  have h_min : (i : ℝ) - (min i (l (P.partner D.towerExp p 1 τ, ())) : ℕ) ≤
      (D.weight τ / p - D.weight (P.partner D.towerExp p 1 τ) : ℝ)⁺ := by
    rw [cast_min, ← max_sub_sub_left, sub_self]
    exact max_le (posPart_nonneg _) ((sub_le_sub h_quot (hl.weight_le _)).trans (le_posPart _))
  rw [← cast_le (α := ℝ), cast_add, cast_mul, cast_ofNat] at h_val
  linarith [D.posPart_le_localPrimeSum h_inert τ]

/-- The map `τ ↦ -p ^ e * τ` from a place to its partner is a bijection. -/
lemma partner_bijective (D : Data P) (p e : ℕ) : Function.Bijective (P.partner D.towerExp p e) :=
  Group.mulLeft_bijective (P.placeOfInt D.towerExp (-p ^ e))

/-- Let `p` be a prime greater than `k = D.k`, and `l` a degree between the weights
`κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`, `x = D.x`. The couplings `z_τ ^ p * z_(-p τ)` at all places
`τ` are used `j τ = min ⌊(l_τ - n♯)₊ / p⌋ l_(-p τ)` times each. Together they have total degree at
most `l`. -/
lemma powerDegree_add_partnerDegree_le_of_k_lt (D : Data P) {p : ℕ} [Fact p.Prime]
    {l : D.Φ × Unit →₀ ℕ} (hl : D.IsNearWeights l) (hk : D.k < p) {j : D.Φ → ℕ}
    (hj : ∀ τ : D.Φ, j τ = min ((l (τ, ()) - D.lossFactorCount) / p)
      (l (P.partner D.towerExp p 1 τ, ()))) :
    powerDegree p univ 1 j + partnerDegree (P.partner D.towerExp p) univ 1 j ≤ l := by
  classical
  -- At `t = -p τ` the two degrees add up to `p j_t + j_τ ≤ (l_t - n♯)₊ + min n♯ l_t = l_t`.
  rintro ⟨t, ⟨⟩⟩
  obtain ⟨τ, rfl⟩ := (D.partner_bijective p 1).surjective t
  have h_power : p * j (P.partner D.towerExp p 1 τ) ≤
      l (P.partner D.towerExp p 1 τ, ()) - D.lossFactorCount := by grw [hj, min_le_left, mul_div_le]
  have h_partner : j τ ≤ min D.lossFactorCount (l (P.partner D.towerExp p 1 τ, ())) := by
    grw [hj, D.div_le_lossFactorCount hl hk (τ, ())]
  have h_end : partnerDegree (P.partner D.towerExp p) univ 1 j (P.partner D.towerExp p 1 τ, ()) =
      j τ := by
    simp [partnerDegree_apply, (D.partner_bijective p 1).injective.eq_iff, filter_eq']
  rw [Finsupp.add_apply, powerDegree_apply_of_mem (mem_univ _), h_end, Pi.one_apply, pow_one]
  lia

/-- Let `D` be admissible data for the parameters `P` and `p` a prime above `k = D.k = r + 1 - m`
that is inert in `ℚ(√-d)`, `d = P.d`. Let `w` be a tight frame of length `M = D.M` with
multiplicities `c`, and `l` a degree between the weights `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`.
Then `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)`. -/
lemma leastValLE_twelve_of_lt_oai (D : Data P) {p : ℕ} [hp : Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    (hl : D.IsNearWeights l) [PadicPlace p] {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) (h_inert : chiK P.d p = -1) (hk : D.k < p) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (D.localPrimeSumTotal p + 2 * ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) -
        ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
  have h13 : 13 ≤ p := P.thirteen_le_of_chiK_ne_one hp.out (by norm_num [h_inert])
  let j (τ : D.Φ) : ℕ := min ((l (τ, ()) - D.lossFactorCount) / p)
    (l (P.partner D.towerExp p 1 τ, ()))
  -- All places are coupled with `e_τ = 1`; this is allowed as `τ ↦ -p τ` is a bijection.
  have h_family : IsCouplingFamily (P.partner D.towerExp p) univ 1 := by
    refine ⟨fun _ _ ↦ odd_one, fun τ _ τ₁ _ e' he' h_odd h_end ↦ ?_⟩
    obtain rfl : e' = 1 := le_antisymm he' h_odd.pos
    exact ⟨(D.partner_bijective p 1).injective h_end, rfl⟩
  obtain ⟨η, h_decomp⟩ :=
    exists_add_of_le (D.powerDegree_add_partnerDegree_le_of_k_lt (j := j) hl hk fun _ ↦ rfl)
  obtain ⟨ϖ, lam, hϖ, h_lam_unit, h_normal⟩ :=
    D.exists_hasNormalForm_resolutionForms (p := p) hw h_inert
  have h_couple : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6
      (powerDegree p univ 1 j + partnerDegree (P.partner D.towerExp p) univ 1 j)
        (-∑ τ : D.Φ, (j τ : ℝ)) :=
    (P.cmCurve.leastValLE_six_of_isCouplingFamily h_inert (by lia)
      (D.norm_resolutionForms_le_one hw) hϖ h_lam_unit h_normal h_family j).1
  -- The last six copies supply the remaining degree `η` at valuation at most `0`.
  have h_twelve : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (-∑ τ : D.Φ, (j τ : ℝ)) := by
    simpa only [h_decomp, add_zero] using
      h_couple.add (D.leastValLE_six_zero_of_inert hw h_inert η)
  refine h_twelve.mono ?_
  have h_sum : ∑ τ : D.Φ, (padicValNat p (l (τ, ()))! : ℝ) - ∑ τ : D.Φ, (j τ : ℝ) ≤
      D.localPrimeSumTotal p + 2 * ∑ τ : D.Φ, (padicValNat p (D.lossProduct (l (τ, ()))) : ℝ) := by
    rw [localPrimeSumTotal, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_le_sum fun τ _ ↦ D.padicValNat_factorial_sub_min_le hl h_inert hk τ
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  linarith

end New.Data

end SharpnessCases
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Data.leastValLE_twelve_of_lt_oai := @GRHReadable.New.Data.leastValLE_twelve_of_lt_oai
