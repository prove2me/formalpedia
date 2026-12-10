-- Prove2me | solution 1 for GRHReadable.New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:06:57.8626+00:00
-- url     : https://prove2.me/submissions/025a1412-aa46-4bd1-821e-e175bd728225

import Mathlib
import Definitions.hex_b8.hex_29.Def_GRHReadableT175
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176

section
-- module Solutions.GRHReadable.Lib.General.Analysis.PackingAndSobolev
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Packing bounds for separated points and Sobolev trace inequalities
The first results count and sum over points `f i` of a finite-dimensional real normed space `V` at
mutual distance at least `m > 0`. Here `d = finrank ℝ V`. The remaining results bound the value of a
function at a point by `L²` norms of the function and of its derivatives, first on an interval and
then at the corner of a cube.

## Main definitions and results

* `New.encard_le_of_separated`: at most `(1 + 2R/m)^d` such points lie in the ball `‖x‖ ≤ R`,
  where `R ≥ 0`, by comparing volumes.
* `New.tsum_le_of_separated`: if `u i ≥ 1`, `‖f i‖ ≤ R * u i`, `R ≥ 0`, `d < A` and
  `A ≤ c (A - d)`, then `∑ u i ^ (-A) ≤ (1 + 2R/m)^d * c`, by the layer bound
  `New.DiscreteSeries.integral_rpow_neg_le_of_measure_le`.
* `New.tsum_inv_pow_le_of_separated`: if the points satisfy `‖f i‖ ≥ m` and `n ≥ d + 2`, then
  `∑ ‖f i‖⁻¹ ^ n ≤ (5/m)^n`.
* `New.sobolev_trace`: if `‖g'‖ ≤ b` pointwise on `[0, ε]`, where `0 < ε ≤ 1`, then
  `‖g 0‖² ≤ ∫₀^ε (2/ε) (‖g‖² + b²)`.
* `New.sobolev_trace_cube`: its iteration over the coordinates of a cube `[0, ε] ^ D` and a
  parameter space, for functions `f i` indexed by the words `i` in a finite alphabet, where the
  norms of the partial derivatives of `f i` are bounded by `Λ ∑ l, ‖f (l :: i)‖`, the sum over the
  letters `l`.
-/

/-! ## Packing bounds and sums over separated points -/

section Packing

open _root_.Module _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Metric

namespace New

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : I → V} {m R A c : ℝ}

/-- Let points `f i` of a real normed space of finite dimension `d` have norms and mutual
distances at least `m > 0`. For a natural number `n ≥ d + 2`, `∑ ‖f i‖⁻¹ ^ n` converges and is
at most `(5/m) ^ n`. -/
lemma tsum_inv_pow_le_of_separated (hm : 0 < m) (hf : Pairwise fun i j : I ↦ m ≤ ‖f i - f j‖)
    (hf_ge : ∀ i : I, m ≤ ‖f i‖) {n : ℕ} (hn : finrank ℝ V + 2 ≤ n) :
    Summable (fun i : I ↦ ‖f i‖⁻¹ ^ n) ∧ ∑' i : I, ‖f i‖⁻¹ ^ n ≤ (5 / m) ^ n := by
  -- Take `u i = ‖f i‖ / m`, `R = m`, `A = n` and `c = 1 + n / 2` in `tsum_le_of_separated`.
  have hc : (n : ℝ) ≤ (1 + n * 2⁻¹) * (n - finrank ℝ V) := by
    nlinarith [show (finrank ℝ V : ℝ) + 2 ≤ n from mod_cast hn]
  obtain ⟨h_summable, h_le⟩ := tsum_le_of_separated (u := fun i ↦ m⁻¹ * ‖f i‖) hm hm.le hf
    (fun i ↦ (one_le_inv_mul₀ hm).2 (hf_ge i)) (fun i ↦ by simp [field]) (mod_cast by lia) hc
  have h_scale (i : I) : (m⁻¹ * ‖f i‖) ^ (-(n : ℝ)) = m ^ n * ‖f i‖⁻¹ ^ n := by
    simp [mul_pow, mul_comm]
  -- Pull `m ^ n` out of the sum; the factor `1 + 2 * m / m` is `1 + 2`.
  simp only [h_scale, tsum_mul_left, mul_div_cancel_right₀ _ hm.ne'] at h_summable h_le
  refine ⟨(summable_mul_left_iff (pow_ne_zero n hm.ne')).1 h_summable, ?_⟩
  rw [div_pow, le_div_iff₀' (by positivity)]
  -- Bernoulli's inequality gives `1 + n / 2 ≤ (3 / 2) ^ n`, and `3 * (3 / 2) ≤ 5`.
  calc m ^ n * ∑' i : I, ‖f i‖⁻¹ ^ n ≤ (1 + 2) ^ finrank ℝ V * (1 + n * 2⁻¹ : ℝ) := h_le
    _ ≤ (1 + 2) ^ n * (1 + 2⁻¹) ^ n := by
      grw [one_add_mul_le_pow (by norm_num) n, show finrank ℝ V ≤ n by lia]
      norm_num
    _ ≤ 5 ^ n := by grw [← mul_pow, show ((1 + 2) * (1 + 2⁻¹) : ℝ) ≤ 5 by norm_num]

end New

end Packing

/-! ## Sobolev trace inequality on an interval and at the corner of a cube -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Reduction.DefiniteClassSums
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsLevelPrincipalLevelOfFactNeRingOfIntegersOfNat _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.HasFiniteType end GRHReadable.New.HasFiniteType
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Mahler's criterion for hermitian spaces and class sums for definite spaces

For a hermitian space `V : New.Space E n s`, the rational unitary group embeds in the adelic unitary
group `New.G E s` with image `V.Γ`, and in its finite part with image `V.Γf`. Mahler's criterion
follows from short bases, whose Gram matrices take finitely many values. It gives compactness modulo
the rational points when all signs agree. For the signs `1`, it also gives finiteness of classes.
For such a space, the integral over `Γ \ G` of a suitable invariant function is then a class
sum. Here `K₀` is `New.stdLevel`, and `New.classSum` sums over the double cosets `Γf \ G_f / K` with
weights `1 / #(Γf ∩ g K g⁻¹)`.

## Main definitions and results

* `New.Space.mahler_criterion`: Mahler's criterion; the `g` of bounded height lie in `V.Γ * C` for
  one compact set `C`.
* `New.Space.isCocompact_of_definite`: if all signs agree, the adelic group is compact modulo
  `V.Γ`. `New.Space.isCocompact_Gamma` is the case of the signs `1`.
* `New.Space.isCocompact_finitePart`: for the signs `1`, the finite part of the group is
  compact modulo `V.Γf`.
* `New.Space.hasFiniteType_of_isLevel`: for the signs `1`, finitely many classes with finite
  stabilisers.
* `New.Space.integral_quotMeasure_eq_classSum`: take a space with signs `1` and a continuous, left
  `Γ`-invariant function on `G`. Suppose that its average over the infinite places is fixed under
  right translation by an open `K ≤ K₀`. Then its integral over `Γ \ G` is `[K₀ : K]⁻¹` times the
  class sum of this average. `New.Space.classIntegral_eq_integral` is the case of functions of the
  finite part.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s), with s the signs, at the infinite places and 1 at the finite places.
* `New.Space.move`: the space `V.move g` is the space with the same J and the point x g; its lattice
  `baseLattice` is the lattice at `g`, and the norm of `archCoords u` is the length of u at `g`.
* `New.Space.height`: the height ht(g) = 1/λ, with λ the first minimum cut off at 1
  (`New.Space.firstMinimum`) of the moved space `V.move g`.
* `New.IsLevel`: an open subgroup of `K₀`, with index `New.stdLevelIndex` in `K₀`.

## Relation to the literature

Known; see `Lib.Adelic.Reduction.FiniteVolume` and `Lib.Adelic.QuotientMeasure.Basic` for sources.
-/

/-!
## Mahler compactness, and finiteness of classes in the definite case

`V` is a matrix `J` over `E` with an adelic point `x`. `New.G E s` is the unitary group of the
standard form. `V.ratEmbed γ = x⁻¹ γ x` embeds `U(J)(E)` in it with image `V.Γ` (finite parts:
`V.Γf`), and `V.toRatCoords g = x g x⁻¹`.
-/

/-!
## Unimodularity and the integral over [G] as a class sum

The Haar measures of `New.Gf` (finite points) and `New.G` (all adelic points) are right invariant.
-/

namespace New

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Set _root_.Set _root_.DoubleCoset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.New.HasFiniteType

section FinitePart

variable {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]

lemma measureReal_pos_of_isLevel (K : Subgroup (Gf E n)) [hK : IsLevel K] :
    0 < volume.real (K : Set (Gf E n)) :=
  ENNReal.toReal_pos (hK.isOpen.measure_ne_zero _ ⟨1, K.one_mem⟩) hK.isCompact.measure_ne_top

end FinitePart

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.Cuspidality
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Reduction end GRHReadable.New.Reduction
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cuspidality bounds, unipotent reduction, rapid decay and finite dimension of forms

This file studies forms of type `e` (`New.Space.IsForm`) on the adelic unitary group of a hermitian
space `V`, for a cusp kernel `e` (`New.IsCuspKernel`). At a point with a short lattice vector,
short vectors span a cusp: a rational isotropic subspace whose radical is covered by its rational
points times a small real ball and a level. A bounded continuous function that is fixed by `e` and
invariant under the rational points of a unipotent radical, of finite covolume, has mean zero along
the radical (`New.Space.integral_unipotentRadical_eq_zero`, in
`Lib.Adelic.AutomorphicForms.UnipotentRadical`). The rational points are cocompact in the radical
of a rational isotropic subspace, so forms are cuspidal. Forms then decay faster than every power
of the height, and those of a fixed level span a finite-dimensional space.

## Main definitions and results

* `New.Space.exists_cuspFrame`: let `N ≠ 0` be a natural number in the different of `E`, `M ≠ 0` and
  `0 < δ ≤ 1`. If the first minimum is less than `(δ / (M κ²))ⁿ`, with `κ = New.cuspConst E n N`,
  short lattice vectors span a rational isotropic subspace `A ≠ 0` and its orthogonal
  (`New.Space.CuspFrame`), and `N_A` lies in `(Γ ∩ N_A) Z_δ J(M)` (`New.Space.RadicalCovered`),
  where `Z_δ` is the real ball of radius `δ` about `1` and `J(M)` is the principal level `M`.
* `New.Space.IsCuspidal`, `New.Space.IsForm.isCuspidal`: cuspidal functions; forms are cuspidal.
* `New.Space.IsCuspidal.norm_le_of_firstMinimum_lt`: at such a point `g`, a cuspidal function of
  level `M` is at most its oscillation under real right translations of size `δ`.
* `New.Space.exists_norm_mul_height_pow_le`, `New.Space.IsForm.mem_rapidFunctions`: forms decay
  faster than every power of the height, uniformly at a fixed level.
* `New.Space.finite_levelSpace`: the forms of a fixed level span a finite-dimensional space.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places (in the coordinates x⁻¹ X this
  form is the adelic matrix `stdForm E s`); `V.Γ` is its group of rational points in the adelic
  group G = G_∞ × G_f, and `V.move g` has the point xg.
* `New.realConv`, `New.Space.IsForm`: R(k)F(g) = ∫ k(x) F(gx) dx over G_∞ (`New.GInf`, one copy of
  U(diag s) for each infinite place of E), for k on G_∞ and F on G. For integrable e, a form of
  type e is a bounded automorphic function fixed by R(e). Here e is a cusp kernel
  (`New.IsCuspKernel`): a minimal idempotent for convolution on G_∞ that decays polynomially and
  is reproduced by a compactly supported function.
* `New.Space.height`: the height ht(g) = 1/λ, with λ the first minimum cut off at 1
  (`New.Space.firstMinimum`) of the moved space `V.move g`.
* `New.unipotentRadical` (in `Lib.Adelic.AutomorphicForms.UnipotentRadical`): the adelic unipotent
  radical of the stabiliser of the span of the columns of an isotropic matrix.
* `New.Reduction.radicalElem` (in `Lib.Adelic.AutomorphicForms.UnipotentRadical`): the matrix
  `1 + 2 (T - Tᴴ - Tᴴ J T) J`; for hermitian `J` and `T = w aᴴ` with `aᴴ J a = aᴴ J w = 0`, it
  preserves `J`, fixes `a` and acts trivially on `a^⊥ / a`.

## Relation to the literature

Known results: cusp forms decay rapidly, and those of a fixed type and level make up a space of
finite dimension. Here a form is a bounded function reproduced by an integrable minimal idempotent,
with no differential equation. Cuspidality is used as a bound by the oscillation along unipotent
orbits, with an explicit depth, and the cusp is spanned by the shortest vectors of a sorted
Minkowski basis.

Sources: A. Borel, Automorphic forms on reductive groups (Park City lectures), IAS/Park City Math.
Ser. 12 (2007) 7-39, sections 7.6-7.9 and 8.3-8.4; I. Satake, Caractérisation de l'espace des
Spitzenformen, Sém. H. Cartan 10 (1957/58), exp. 9 bis; R. Godement, Série de Poincaré et
Spitzenformen, ibid., exp. 10; R. Godement, The spectral
decomposition of cusp forms, Proc. Sympos. Pure Math. 9 (1966) 225-234; S. Miller and W. Schmid, On
the rapid decay of cuspidal automorphic forms, Adv. Math. 231 (2012), arXiv 1106.2149; G. Muić,
Smooth cuspidal automorphic forms and integrable discrete series, arXiv 1610.05483 (cuspidality
through N. Wallach, On the constant term of a square integrable automorphic form, 1984).
-/

/-! ## The cusp of a point with a short vector; cuspidal functions -/

namespace New

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Submodule _root_.GRHReadable.New.G

open _root_.GRHReadable.New.Reduction (IsIntBounded radicalElem exists_radicalElem_mul_eq)

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {F : G E s → ℂ} {B : ℕ} {e : GInf E s → ℂ}

/-- Some matrix `b` over `E` makes the columns of `1 - 2 b Xᴴ J` orthogonal to those of `X` for `J`:
take `2 b` to be a generalised inverse of `Xᴴ J`. -/
lemma exists_orthogonal_one_sub (J X : Matrix n n E) :
    ∃ b : Matrix n n E, Xᴴ * (J * (1 - 2 * b * (Xᴴ * J))) = 0 := by
  obtain ⟨σ, hσ⟩ := exists_generalized_inverse (Xᴴ * J).toLin'
  have h_inv : Xᴴ * J * (σ.toMatrix' * (Xᴴ * J)) = Xᴴ * J := ext_iff_mulVec.2 fun v ↦ by
    simpa only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, toLin'_apply] using hσ v
  have h_half : 2 * ((2⁻¹ : E) • σ.toMatrix') = σ.toMatrix' := by norm_num [two_mul, ← add_smul]
  exact ⟨(2⁻¹ : E) • σ.toMatrix', by rw [h_half, ← mul_assoc, mul_sub, mul_one, h_inv, sub_self]⟩

/-- Let `A` be a rational isotropic subspace of the hermitian space `W`, spanned by the columns of
`X`. The group `Γ ∩ N_A` of rational points is cocompact in the adelic unipotent radical `N_A`.

A case of the compactness of `N(F) \ N(𝔸)` for a unipotent group `N` over a number field `F`. -/
theorem Space.isCocompact_radical (W : Space E n s) {X : Matrix n n E} (hX : Xᴴ * (W.J * X) = 0) :
    (W.Γ.subgroupOf (W.radical X)).IsCocompact := by
  -- A point of the radical has two adelic matrices as parameters. A rational point of the radical
  -- moves both into a compact set `C`, because `E` is cocompact in its adeles. The parameters
  -- refer to `X` and to `Y = 1 - 2 b Xᴴ J`, whose columns span `A^⊥` when `2 b` is a generalised
  -- inverse of `Xᴴ J`.
  obtain ⟨b, hb⟩ := exists_orthogonal_one_sub W.J X
  let Y : Matrix n n E := 1 - 2 * b * (Xᴴ * W.J)
  have h_one : Y * 1 + algebraMap E (Matrix n n E) (2 * (1 : ℕ)) * b * (Xᴴ * W.J) = 1 := by
    rw [Nat.cast_one, mul_one, mul_one, map_ofNat, sub_add_cancel]
  let a : Matrix n n (𝔸 E) := W.adelicCoords X
  let y : Matrix n n (𝔸 E) := W.adelicCoords Y
  have a_iso : aᴴ * (stdForm E s * a) = 0 := Space.adelicCoords_gram_eq_zero hX
  have y_orth : aᴴ * (stdForm E s * y) = 0 := Space.adelicCoords_gram_eq_zero hb
  obtain ⟨C, hC, h_cover⟩ : ∃ C : Set (Matrix n n (𝔸 E)), IsCompact C ∧
      ∀ c : Matrix n n (𝔸 E), ∃ γ ∈ ratMatrices E n n, γ + c ∈ C :=
    IsCovolOneLattice.exists_compact_cover (ratMatrices E n n)
  have h_near (c : Matrix n n (𝔸 E)) : ∃ r : Matrix n n E, c - r.map toAdele ∈ C := by
    obtain ⟨_, ⟨r, rfl⟩, hr⟩ := h_cover c
    exact ⟨-r, by simpa [Matrix.map_neg, add_comm] using hr⟩
  choose r hr using h_near
  -- The compact set is cut out by the image of `C × C` under the parametrisation `φ`.
  have h_orth (c d : Matrix n n (𝔸 E)) : aᴴ * (stdForm E s * (y * c - a * d)) = 0 := by
    simp [mul_sub, ← mul_assoc (stdForm E s), ← mul_assoc aᴴ _ c, ← mul_assoc aᴴ _ d, y_orth, a_iso]
  let φ (p : Matrix n n (𝔸 E) × Matrix n n (𝔸 E)) : G E s :=
    ofMatrix (radicalElem (stdForm E s) ((y * p.fst - a * p.snd) * aᴴ))
      (Reduction.gram_radicalElem conjTranspose_stdForm a_iso (h_orth p.fst p.snd))
  have hφ : Continuous φ := by
    simp only [G.continuous_iff, φ, adeleMatrix_ofMatrix, radicalElem]
    fun_prop
  refine ⟨Subtype.val ⁻¹' (φ '' C ×ˢ C), ((hC.prod hC).image hφ).preimage_val, fun u ↦ ?_⟩
  obtain ⟨c, d, γ, ⟨hγ_rat, hγ_rad⟩, hγu⟩ :=
    W.exists_mem_Gamma_adeleMatrix_mul_eq_radicalElem hX hb h_one r u.property
  have h_prod : φ (c - (r c).map toAdele, d - (r d).map toAdele) = γ * u :=
    ext_adeleMatrix (by rw [hγu, one_smul, adeleMatrix_ofMatrix])
  exact ⟨⟨γ, hγ_rad⟩, hγ_rat, _, ⟨hr c, hr d⟩, h_prod⟩

/-- A function that is left invariant under the rational points of `V`, read in the frame at `g`, is
left invariant under the rational points of `V.move g`. -/
lemma Space.fixesLeft_move (hF : V.Γ.FixesLeft F) (g : G E s) :
    (V.move g).Γ.FixesLeft fun x : G E s ↦ F (g * x) := by
  rintro _ ⟨ν, rfl⟩ x
  simpa only [V.ratEmbed_move g ν, mul_assoc, mul_inv_cancel_left] using hF _ ⟨ν, rfl⟩ (g * x)

/-- Let `e` be a cusp kernel of order `B` on `G_∞`: a minimal idempotent with ‖x‖^(B+1) e(x)
integrable, ‖x‖^B e(x) bounded, and α ∗ e = e for some continuous compactly supported α. Let `F` be
a form of type `e` for `V`, that is, a bounded automorphic function fixed by right convolution with
`e`. Then `F` is cuspidal: its constant terms along the unipotent radicals of nonzero rational
isotropic subspaces vanish. -/
theorem Space.IsForm.isCuspidal (hF : V.IsForm e F) (he : IsCuspKernel B e) : V.IsCuspidal F := by
  refine ⟨hF.continuous, hF.rat_mul, fun g X hX_ne hX ↦ ?_⟩
  have : Nonempty n := (Function.ne_iff.1 hX_ne).nonempty
  obtain ⟨T, hT⟩ := hF.bounded
  have h_inv : ((V.move g).Γ ⊓ (V.move g).radical X).FixesLeft fun x : G E s ↦ F (g * x) :=
    fun γ hγ ↦ Space.fixesLeft_move hF.rat_mul g γ hγ.1
  have h_fin : IsFiniteMeasure
      (((V.move g).Γ.subgroupOf ((V.move g).radical X)).quotMeasure .haar) :=
    isFiniteMeasure_quotMeasure_of_cocompact .haar ((V.move g).isCocompact_radical hX)
  -- The constant term is the mean along the radical at the real point `1`.
  simpa only [Prod.mk_one_one, mul_one] using (V.move g).integral_unipotentRadical_eq_zero he
    (Space.adelicCoords_gram_eq_zero (W := V.move g) hX) (Space.adelicCoords_evalInf_ne_zero hX_ne)
    h_fin hF.continuous hT (hF.realConv_eq he.integrable) h_inv 1

/-- High in a cusp, a cuspidal function is bounded by its oscillation. Let `F` be a cuspidal
function of level `New.principalLevel n M` with `M ≠ 0`. Let `N ≠ 0` be a natural number in the
different of `E`, and let `0 < δ ≤ 1`. Suppose the first minimum of the lattice at `g` is less than
`(δ / (M κ²))ⁿ`, where `κ = New.cuspConst E n N`. If `‖F (g x) - F g‖ ≤ C` for every real `x` with
`dist x 1 ≤ δ`, then `‖F g‖ ≤ C`. -/
theorem Space.IsCuspidal.norm_le_of_firstMinimum_lt (hF : V.IsCuspidal F) {N : ℕ} [NeZero N]
    (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0)
    (h_level : HasLevel F (principalLevel n M)) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {g : G E s} {C : ℝ}
    (h_short : (V.move g).firstMinimum < (δ / (M * cuspConst E n N ^ 2)) ^ Fintype.card n)
    (hC : ∀ x : GInf E s, dist x 1 ≤ δ → ‖F (g * (x, 1)) - F g‖ ≤ C) : ‖F g‖ ≤ C := by
  -- `F g` is the mean of `F g - F (u g)` over the compact quotient of the radical of the cusp.
  obtain ⟨A, h_cover⟩ := (V.move g).exists_cuspFrame hN_diff hM hδ_pos hδ_le h_short
  have hJ : IsLevel (principalLevel n (M : 𝓞 E)) :=
    ⟨principalLevel_le_stdLevel, isOpen_principalLevel (Nat.cast_ne_zero.2 hM)⟩
  refine (V.move g).norm_le_of_integral_eq_zero ((isCompact_closedBall 1 δ).prod hJ.isCompact)
    h_cover (f := fun x ↦ F (g * x)) (hF.continuous.comp (continuous_const_mul g))
    (fun γ hγ ↦ fixesLeft_move hF.rat_mul g γ hγ.1)
    (hF.integral_eq_zero g A.isotropicCols A.ne_zero A.isotropic) ?_
  rintro ⟨z, k⟩ ⟨hz, hk⟩
  have h_split : g * (z, k) = g * (z, 1) * (1, k) := by simp [mul_assoc]
  rw [h_split, h_level k hk, dist_eq_norm]
  exact hC z hz

/-- High in a cusp, a form is bounded by its oscillation. Let `F` be a form of type `e`, with `e` a
cusp kernel, and of principal level `M ≠ 0`. Let `N ≠ 0` lie in the different of `E`, and let
`0 < δ ≤ 1`. If the first minimum of the lattice at `g` is less than `(δ / (M κ²))ⁿ`, where
`κ = New.cuspConst E n N`, then `‖F g‖` is at most the oscillation `C` of `F` at `g` under real
right translations of size `δ`. -/
theorem Space.IsForm.norm_le_of_firstMinimum_lt (hF : V.IsForm e F) (he : IsCuspKernel B e) {N : ℕ}
    [NeZero N] (hN_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {M : ℕ} (hM : M ≠ 0)
    (h_level : HasLevel F (principalLevel n M)) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {g : G E s} {C : ℝ}
    (h_short : (V.move g).firstMinimum < (δ / (M * cuspConst E n N ^ 2)) ^ Fintype.card n)
    (hC : ∀ x : GInf E s, dist x 1 ≤ δ → ‖F (g * (x, 1)) - F g‖ ≤ C) : ‖F g‖ ≤ C :=
  (hF.isCuspidal he).norm_le_of_firstMinimum_lt hN_diff hM h_level hδ_pos hδ_le h_short hC

end New

/-! ## Rapid decay, finite dimension at each level, and projection to type `e` -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.OrbitalUnfolding
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.finite_levelSpace_smoothFormRep _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kernels of levels as forms, and unfolding of orbital integrals

This file shows that the conjugate of the kernel of a level `K` is a form of type `e`. It expands
the kernel of `e ⊗ (a ⋆ 1_K)` in an orthonormal basis of forms. It writes `vol K` times the trace
on forms as the integral over `[G] = Γ \ G` of the kernel on the diagonal. It introduces classes
of pairs (finite frame, rational matrix) and orbital integrals, and it unfolds the term of an
irreducible characteristic polynomial into orbital integrals. It ends with triple kernels, the
rotation of triples and the trace property of this rotation.

## Main definitions and results

* `New.Space.exists_kernel_form`, `New.Space.partialKernel_convIndicator_eq_sum`: the conjugate of
  the kernel of a level `K` is a form, and the kernel of `e ⊗ (a ⋆ 1_K)`, for `a` in the group
  algebra of `G_f`, expands in an orthonormal basis.
* `New.Space.volume_mul_trace_eq`: the volume of the level times the trace on forms is the integral
  over `Γ \ G` of the kernel on the diagonal.
* `New.frameClass`, `New.Space.orbitalIntegral_unfold`: classes of pairs (finite frame, rational
  matrix) index the conjugacy classes of all spaces at once, and for irreducible `R` the term of `R`
  unfolds into orbital integrals.

Notions from other files:
* `New.Space E n s`: a hermitian form `J` over `E` with an adelic frame `x` in which it is `diag s`
  at infinity and `1` at the finite places. `V.ratEmbed` embeds `U(J)(E)` in `G = G_∞ × G_f` with
  image `Γ = V.Γ`, and `V.quotMeasure` integrates over `[G] = Γ \ G`.
* `New.IsCuspKernel B e`: `e` is a minimal convolution idempotent on `G_∞` with moment of order
  `B + 1` and decay of order `B`.
* `V.polyTerm k φ S γ x`: the value of `k ⊗ φ` at `x⁻¹ γ x` if the characteristic polynomial of `γ`
  lies in `S`, and `0` otherwise.
* `V.formRep e`: the action of `G_f` on the forms of type `e`, which are the bounded automorphic
  functions on `G` fixed by `e`; a level `K` is an open subgroup of the standard compact subgroup.

## Relation to the literature

Known; see `Lib.Adelic.TraceFormula.TraceComparison` for sources.
-/

noncomputable section

/-! ## The kernel of a level is a form -/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype

/-- Let `e` be a cusp kernel of order `B > 8 n ^ 2` on the real group of a space `V` and `K` a
level, that is, an open subgroup of the standard compact subgroup of `G_f`. For fixed `x` there is a
form of type `e` (a bounded automorphic function fixed by `e`) of level `K` whose conjugate is the
kernel `g ↦ ∑_γ (e ⊗ 1_K)(x γ g)`, the sum over the rational points. -/
theorem New.Space.exists_kernel_form {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Nonempty n] {s : n → ℤˣ} (V : Space E n s) {e : GInf E s → ℂ} {B : ℕ} (hB : 8 * card n ^ 2 < B)
    (he : IsCuspKernel B e) (x : G E s) (K : Subgroup (Gf E n)) [hK : IsLevel K] :
    ∃ k : levelSpace (V.formRep e) K, ∀ g : G E s, starRingEnd ℂ (k.val g) =
      ∑' γ : V.Γ, e (x * γ * g).1 * Set.indicator K 1 (x * γ * g).2 := by
  classical
  -- The conjugate is `F g = ∑_γ (e ⊗ 1_K)(g⁻¹ γ x⁻¹)`. The moduli of its terms have a bounded sum,
  -- each term is fixed by `e`, and `F` is left invariant under `V.Γ` and of level `K`.
  let φ : TestFunction (Gf E n) := TestFunction.indicator hK.isOpen hK.isCompact
  let F (g : G E s) : ℂ := V.partialKernel e φ .univ g x⁻¹
  obtain ⟨C, hC, h_bound⟩ := V.exists_tsum_enorm_kernelTerm_le_height hB φ he.decay
  have h_height : 0 < V.height x⁻¹ := V.height_pos x⁻¹
  have he_meas : Measurable e := he.continuous.measurable
  have hF_bdd : IsBoundedMeasurable F :=
    ⟨Measurable.stronglyMeasurable (by fun_prop [partialKernel]), _, fun g ↦
      norm_tsum_le_of_tsum_enorm_le (by positivity) (h_bound .univ g x⁻¹)⟩
  have hF_fix : realConv e F = F :=
    V.realConv_partialKernel φ he.toIsIdempotentKernel fun g ↦ h_bound .univ g x⁻¹
  have hF_rat : V.Γ.FixesLeft F := by
    rintro _ ⟨ν, rfl⟩ g
    exact V.partialKernel_ratEmbed_mul φ (fun _ ↦ .rfl) g x⁻¹
  have hF_level : HasLevel F K := V.hasLevel_partialKernel
    (fun u hu y ↦ by simp [φ, TestFunction.indicator, Set.indicator,
      K.mul_mem_cancel_left (inv_mem hu)]) .univ x⁻¹
  obtain ⟨k, hk⟩ : ∃ k : levelSpace (V.formRep e) K, k.val.val = realConv e F :=
    exists_form_eq_realConv ⟨K, hK.isOpen⟩ hF_bdd hF_rat hF_level he.toIsIdempotentKernel
  refine ⟨k, fun g ↦ ?_⟩
  -- Conjugate term by term and replace `γ` by `γ⁻¹`, using `e y⁻¹ = conj (e y)`.
  have hφ_inv (y : Gf E n) : starRingEnd ℂ (φ.1 y⁻¹) = Set.indicator K 1 y := by
    simp [φ, TestFunction.indicator, Set.indicator, apply_ite (starRingEnd ℂ)]
  have h_term (γ : U V.J) :
      starRingEnd ℂ (V.kernelTerm e φ (Set.univ.indicator 1) g γ⁻¹ x⁻¹) =
        e (x * V.ratEmbed γ * g).1 * Set.indicator K 1 (x * V.ratEmbed γ * g).2 := by
    rw [kernelTerm, show g⁻¹ * V.ratEmbed γ⁻¹ * x⁻¹ = (x * V.ratEmbed γ * g)⁻¹ by simp [mul_assoc],
      Prod.fst_inv, Prod.snd_inv, he.apply_inv, map_mul, map_mul, hφ_inv, Complex.conj_conj,
      Set.indicator_univ, Pi.one_apply, map_one, one_mul]
  let i : U V.J ≃ V.Γ := (MonoidHom.ofInjective V.ratEmbed_injective).toEquiv
  calc starRingEnd ℂ (k.val g) = starRingEnd ℂ (F g) := by rw [← hF_fix, ← hk]
    _ = starRingEnd ℂ (∑' γ : U V.J, V.kernelTerm e φ (Set.univ.indicator 1) g γ⁻¹ x⁻¹) :=
        congrArg _ ((Equiv.inv (U V.J)).tsum_eq fun γ ↦ V.kernelTerm e φ _ g γ x⁻¹).symm
    _ = ∑' γ : V.Γ, e (x * γ * g).1 * Set.indicator K 1 (x * γ * g).2 := by
        rw [Complex.conj_tsum, ← i.tsum_eq]
        exact tsum_congr h_term

/-! ## Orbital integrals and the comparison of traces -/

open _root_.NumberField _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Module _root_.Matrix.Module _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Complex _root_.MulAction _root_.GRHReadable.New.Variety _root_.GRHReadable.Finset _root_.Finset _root_.Equiv _root_.Real _root_.ConjAct _root_.ENNReal
open scoped _root_.Matrix.Norms.L2Operator _root_.InnerProductSpace _root_.ComplexOrder

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.DeepLevelPoincarePeriod
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Steep parameters of Y₀ and Ỹ^0_0; periods of Poincaré series of deep level

At every infinite place, the parameter of `Y₀` and minus the parameter of `Ỹ^0_0 = Y₀ ⊕ E ẽ` are
steep in the sense of `New.DiscreteSeries.IsSteep`. Separately, at deep level the period over `V`
of a Poincaré series on `V ⊕ ⟨1⟩` is approximated by the term of the identity coset.

## Main definitions and results

* `New.Data.exists_isSteep`: for one numbering of the indices, the parameter of `Y₀` (`z = false`)
  and minus that of `Ỹ^0_0` (`z = true`) satisfy `New.DiscreteSeries.IsSteep` at every infinite
  place `τ`. That is, the highest weight `New.HCParam.lowestKType` of the lowest `K`-type vanishes
  on a block of indices of sign `+`. On the other indices the signs alternate and it decreases
  strictly within `[-3B, -B]`, `B = D.liftWeight 0 τ`. `New.Data.gridSigns` gives the signs and
  `New.Data.gridParam` twice these parameters.
* `New.Exchange.poincareKernel`: the function whose translates a Poincaré series sums. Its real
  factor here is `New.Exchange.translatedCoeff`, a translated product of matrix coefficients.
* `New.Space.IsLastColumn`: a rational vector of `V ⊕ ⟨1⟩` is the last column of a group element
  `γ`, that is, the vector `γ ẽ` for the last basis vector `ẽ`. Last columns index the cosets, and
  `New.Space.IsLastColumn.le_norm_archCoords_sub` separates them.
* `New.Exchange.norm_poincare_period_sub_le`: at deep level the period equals the term of the
  identity coset up to a small error.

Notions from other files:
* `New.Data.Φ`: the set of infinite places of the field `E` of the data `D`. Also, `D.ϱ` is the
  number of hyperbolic planes of `Y₀`, `D.InitIndex 0` the set of basis indices of `X₀` other than
  the last and `D.GridIndex z 0 0` the index set of `Y₀` or `Ỹ^0_0`.
* `Φ w` in the bounds `R ≤ ‖Φ w a‖`: the complex embedding of `E` at the infinite place `w`.
* `V.move x`, `vecAtPoint`, `archCoords`: the space `V` at the point `x` of the adelic group, the
  adelic coordinates of a rational vector there, and their infinite part as a Euclidean vector.
* `New.Data.liftWeight`: the number `κ_j(σ) = κ(σ) + (j + 1/2) Δ` at the infinite place `σ`, where
  `κ` is `D.weight`, `Δ = D.gap` the gap and `D.halfGap` half the gap.
* `New.GInf E s`: the product of one copy `New.USign s` of the complex unitary group `U(diag s)`
  for each infinite place of `E`. For an integer vector `l : New.HCParam s`, read as twice a
  Harish-Chandra parameter, `l.dsCoeff` is the Flensted-Jensen matrix coefficient on `U(diag s)`,
  and `l.HasLargeGap A` says that `l` has gap at least `500 n ^ 3 + A`, for `n` the rank.
* `New.signedSpace E s`: the standard space with matrix `diag(s)`; it needs a primitive root of
  unity of order `5040` in `E` (`New.HasPrimitiveRoot5040`).
* `New.Space.Γ`, `New.Space.quotMeasure`: the rational points of a hermitian space `V` inside the
  adelic unitary group `G E s`, and the measure on a fundamental domain for them.
* `New.principalLevel`: the finite adelic integral points congruent to `1` modulo an element `a`
  of the ring of integers of `E`.
-/

/-! ## Steepness of the discrete series parameters at infinite places -/

/-!
## Periods of Poincaré series of deep level

The cosets are indexed by their last columns. The last columns of those that meet the level
condition are well separated, so a packing bound controls the sum of the terms other than that of
the identity.
-/

section DeepLevelPeriod

open _root_.GRHReadable.New _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.G _root_.EuclideanSpace _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Measure _root_.MeasureTheory.Measure _root_.Subtype _root_.Set.Subtype _root_.MeasureTheory.Measure.Subtype _root_.GRHReadable.New.U _root_.Matrix.Norms.L2Operator _root_.ComplexConjugate

/-- Unfolding: the translates by the rational points `V.Γ` of an integrable function on the adelic
group are integrable for the quotient measure, and their integrals sum to its integral. -/
lemma New.Space.hasSum_integral_translates {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (V : Space E n s) {𝕜 : Type*} [RCLike 𝕜]
    {f : G E s → 𝕜} (hf : Integrable f) :
    (∀ δ : V.Γ, Integrable (fun h : G E s ↦ f (δ * h)) V.quotMeasure) ∧
    HasSum (fun δ : V.Γ ↦ ∫ h : G E s, f (δ * h) ∂V.quotMeasure) (∫ g : G E s, f g) := by
  -- `(δ, h) ↦ δ * h` carries `count × quotMeasure` to Haar measure
  obtain ⟨h_int, h_eq⟩ :
      Integrable (fun p : V.Γ × G E s ↦ f (p.1 * p.2)) (Measure.count.prod V.quotMeasure) ∧
      ∫ δ : V.Γ, ∫ h : G E s, f (δ * h) ∂V.quotMeasure ∂Measure.count = ∫ g : G E s, f g :=
    (measurePreserving_orbitMeasure.comp (measurePreserving_swap (ν := V.quotMeasure))).fubini hf
  exact ⟨by simpa using h_int.prod_right_ae,
    by simpa [← h_eq] using! hasSum_integral_measure h_int.integral_prod_left⟩

section RealSlices

/-- Decay of a translated matrix coefficient on `U(diag s)`: if `l` has a large gap for `2 A`, then
the norm of `l.dsCoeff` at `α⁻¹ x ω` is at most `(2 (‖α‖ ‖ω‖)²) ^ A * (2 / ‖x‖) ^ A * ‖x‖⁻¹ ^ A`
in the operator norm. -/
lemma New.Exchange.norm_dsCoeff_translate_le {n : Type} {s : n → ℤˣ} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : ℕ} {l : HCParam s} (h_gap : l.HasLargeGap (2 * A)) (α x ω : USign s) :
    ‖l.dsCoeff (α⁻¹ * x * ω : USign s)‖ ≤
      (2 * (‖(α : Matrix n n ℂ)‖ * ‖(ω : Matrix n n ℂ)‖) ^ 2) ^ A *
        (2 / ‖(x : Matrix n n ℂ)‖) ^ A * ‖(x : Matrix n n ℂ)‖⁻¹ ^ A := by
  -- `x = α (α⁻¹ x ω) ω⁻¹` bounds the norm of `α⁻¹ x ω` below, and the coefficient decays in it.
  have h_norm : ‖x.val.val‖ ≤ ‖α.val.val‖ * ‖(α⁻¹ * x * ω).val.val‖ * ‖ω.val.val‖ := by
    grw [← U.norm_inv ω, ← norm_mul₃_le]
    simp [mul_assoc]
  have h_div : 2 / ‖(α⁻¹ * x * ω).val.val‖ ≤ 2 * (‖α.val.val‖ * ‖ω.val.val‖) / ‖x.val.val‖ := by
    rw [div_le_div_iff₀ (Units.norm_pos _) (Units.norm_pos _)]
    linarith
  calc ‖l.dsCoeff (α⁻¹ * x * ω : USign s)‖
    _ ≤ (2 / ‖(α⁻¹ * x * ω).val.val‖) ^ (2 * A) :=
      DiscreteSeries.norm_dsCoeff_le_pow h_gap le_add_self (α⁻¹ * x * ω)
    _ ≤ (2 * (‖α.val.val‖ * ‖ω.val.val‖) / ‖x.val.val‖) ^ (2 * A) :=
      pow_le_pow_left₀ (by positivity) h_div _
    _ = (2 * (‖α.val.val‖ * ‖ω.val.val‖) ^ 2 * (2 / ‖x.val.val‖) * ‖x.val.val‖⁻¹) ^ A := by
      rw [pow_mul]
      congr 1
      ring
    _ = (2 * (‖α.val.val‖ * ‖ω.val.val‖) ^ 2) ^ A * (2 / ‖x.val.val‖) ^ A * ‖x.val.val‖⁻¹ ^ A := by
      rw [mul_pow _ ‖x.val.val‖⁻¹, mul_pow _ (2 / ‖x.val.val‖)]

/-- Let `E` be a CM field. Let each parameter `l w` have a large gap for `2 A` (gap at least
`500 N ^ 3 + 2 A` for `N = card n + 1`), and let `A > 8 N²`. Let `inl s 1` be the block embedding
`r ↦ diag(r, 1)`. Let `t > 0` bound below the products over the infinite places `w` of the operator
norms of `g w * inl s 1 (r w)`. The function `translatedCoeff l α ω` is the product over the places
of the conjugates of the discrete series matrix coefficients of parameters `l w`, taken at
`(α w)⁻¹ * g w * ω w`. Its slice `r ↦ translatedCoeff l α ω (g * inl s 1 ∘ r)` is integrable on the
real group `GInf E s` (one copy of `U(diag s)` for each place). The integral of its norm is at most
`sliceConst A α ω * t⁻¹ ^ A`. -/
lemma New.Exchange.integrable_translatedCoeff_and_integral_norm_le {E : Type*} {n : Type}
    {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n] {A : ℕ}
    {l : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hA_sq : 8 * (card n + 1) ^ 2 < A)
    (h_gap : ∀ w : NumberField.InfinitePlace E, (l w).HasLargeGap (2 * A))
    (ω α g : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) {t : ℝ} (ht : 0 < t)
    (ht_le : ∀ r : GInf E s,
      t ≤ ∏ w : NumberField.InfinitePlace E,
        ‖((g w * inl s 1 (r w) : USign (s ⊕ᵥ 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) :
    Integrable (fun r : GInf E s ↦ translatedCoeff l α ω (g * inl s 1 ∘ r)) ∧
    ∫ r : GInf E s, ‖translatedCoeff l α ω (g * inl s 1 ∘ r)‖ ≤ sliceConst A α ω * t⁻¹ ^ A := by
  let ψ (r : GInf E s) : ℂ := ∏ w : NumberField.InfinitePlace E,
    conj ((l w).dsCoeff ((α w)⁻¹ * (g w * inl s 1 (r w)) * ω w : USign (s ⊕ᵥ 1)))
  let B (w : NumberField.InfinitePlace E) : ℝ := (2 * (‖(α w).val.val‖ * ‖(ω w).val.val‖) ^ 2) ^ A
  change Integrable ψ ∧ ∫ r : GInf E s, ‖ψ r‖ ≤ (∏ w : NumberField.InfinitePlace E,
    B w * (16 ^ A * volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1})) * t⁻¹ ^ A
  let D (w : NumberField.InfinitePlace E) (r : USign s) : ℝ :=
    (2 / ‖(inl s 1 r * (g w)⁻¹).val.val‖) ^ A
  have decay (w : NumberField.InfinitePlace E) :
      Integrable (D w) ∧
      ∫ r : USign s, D w r ≤
        16 ^ A * volume.real {r : USign s | ‖(inl s (1 : Unit → ℤˣ) r).val.val - 1‖ ≤ 1} :=
    DiscreteSeries.integral_decay_le volume DiscreteSeries.isProperMap_inl (by simpa) (g w)⁻¹
  -- the coefficient decays with exponent `2 A`: one half gives `t⁻¹ ^ A`, the other half `D`
  have pointwise (r : GInf E s) :
      ‖ψ r‖ ≤ (∏ w : NumberField.InfinitePlace E, B w * D w (r w)⁻¹) * t⁻¹ ^ A := by
    grw [ht_le r, ← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
      norm_prod]
    gcongr with w
    have norm_eq : ‖(inl s 1 (r w)⁻¹ * (g w)⁻¹).val.val‖ = ‖(g w * inl s 1 (r w)).val.val‖ := by
      rw [map_inv, ← _root_.mul_inv_rev, U.norm_inv]
    rw [Complex.norm_conj]
    simp only [B, D, norm_eq]
    exact norm_dsCoeff_translate_le (h_gap w) (α w) (g w * inl s 1 (r w)) (ω w)
  have major_int : Integrable fun r : GInf E s ↦
      (∏ w : NumberField.InfinitePlace E, B w * D w (r w)⁻¹) * t⁻¹ ^ A :=
    (Integrable.fintype_prod fun w ↦ (decay w).1.comp_inv.const_mul (B w)).mul_const _
  refine ⟨major_int.mono' (by fun_prop : Continuous ψ).aestronglyMeasurable
    (ae_of_all _ pointwise), ?_⟩
  grw [integral_mono_of_nonneg (.of_forall (by simp)) major_int (ae_of_all _ pointwise)]
  rw [integral_mul_const, integral_fintype_prod_volume_eq_prod fun w r ↦ B w * D w r⁻¹]
  simp_rw [integral_const_mul, integral_inv_eq_self]
  gcongr with w
  simpa [← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add] using (decay w).2

end RealSlices

/-- The block matrix `h ⊕ 1` has principal level `a` if and only if `h` has. -/
lemma New.G.inlLine_snd_mem_principalLevel_iff {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (h : G E s) :
    (inlLine E s h).2 ∈ principalLevel (n ⊕ Unit) a ↔ h.2 ∈ principalLevel n a := by
  have zero_dvd (c : 𝔸f E) : ∃ y ∈ Ô E, 0 = c * y := ⟨0, by simp⟩
  simp [principalLevel, mem_stdLevel, ← adeleMatrix_snd, inlLine, zero_dvd, Subgroup.copy,
    Matrix.one_apply]

/-- If `E` has a primitive root of unity of order `5040`, every rational point `γ` of `V ⊕ ⟨1⟩`
has a last column: a rational vector whose coordinates are those of the image under `γ` of the
last basis vector. -/
lemma New.Space.exists_isLastColumn {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] (V : Space E n s)
    (γ : (V.sum (signedSpace (n := Unit) E 1)).Γ) : ∃ y : n ⊕ Unit → E, V.IsLastColumn γ y := by
  obtain ⟨_, g, rfl⟩ := γ
  refine ⟨g.val.val *ᵥ (0 ⊕ᵥ 1), fun k u ↦ ?_⟩
  -- `0 ⊕ 1` has as coordinates the last basis vector, which `k ⊕ 1` fixes
  have column_eq : (inlLine E s k).adeleMatrix *ᵥ Pi.single (.inr ()) 1 =
      (V.sum (signedSpace (n := Unit) E 1)).vecAtPoint (0 ⊕ᵥ 1) := by
    rw [sum_vecAtPoint]
    simp [funext_iff, inlLine, Space.vecAtPoint, signedSpace]
  rw [vecAtPoint_move, ← ratEmbed_mulVec_vecAtPoint, ← column_eq, mulVec_mulVec, mulVec_mulVec]
  simp [mul_assoc]

/-- If `γ` and `γ'` have the same last column `y` (`V.IsLastColumn`), then `γ⁻¹ * γ'` lies in the
image of `inlLine E s`. -/
lemma New.Space.IsLastColumn.inv_mul_mem_range {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] {V : Space E n s}
    {γ γ' : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : n ⊕ Unit → E} (hγ : V.IsLastColumn γ y)
    (hγ' : V.IsLastColumn γ' y) : γ⁻¹ * γ' ∈ (inlLine E s).range := by
  -- both send the last basis vector to the coordinates of `y`
  have fixes : (γ⁻¹ * γ').adeleMatrix *ᵥ Pi.single (.inr ()) 1 = Pi.single (.inr ()) 1 := by
    have h_col : (γ⁻¹ * γ' * inlLine E s 1).adeleMatrix *ᵥ Pi.single (.inr ()) 1 =
        (γ⁻¹ * γ * inlLine E s 1).adeleMatrix *ᵥ Pi.single (.inr ()) 1 :=
      (hγ' 1 γ).symm.trans (hγ 1 γ)
    simpa [-mulVec_single] using h_col
  obtain ⟨g, hg⟩ : ∃ g, U.sum stdForm_sum (g, 1) = G.toUnitary (γ⁻¹ * γ') := by
    refine (mem_range_sum_left stdForm_sum (by simp)).2 ?_
    simpa [adeleMatrix, ← ext_iff, funext_iff, Unique.forall_iff] using fixes
  refine ⟨G.toUnitary.symm g, G.toUnitary.injective ?_⟩
  rw [← hg]
  -- both elements have the block matrix `diag(g, 1)`
  have h_blocks : (G.toUnitary (inlLine E s (G.toUnitary.symm g))).val.val =
      fromBlocks (G.toUnitary.symm g).adeleMatrix 0 0 1 :=
    (adeleMatrix_sum _).trans (by simp)
  exact Subtype.ext (Units.ext h_blocks)

/-- Separation of last columns, for `E` with a primitive root of unity of order `5040`. Let
`y ≠ y'` be the last columns of `γ` and `γ'`, and let `(x ⊕ 1)⁻¹ γ (k ⊕ 1)` and
`(x ⊕ 1)⁻¹ γ' (k' ⊕ 1)` have finite part of level `a ≠ 0`. If `|a| ≥ R ≥ 0` at all infinite
places, the distance of `y` and `y'` at the point `x ⊕ 1` is at least `R` times the first minimum
of `V` at `x`: the least length of a nonzero lattice vector there, cut off at `1`. -/
lemma New.Space.IsLastColumn.le_norm_archCoords_sub {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E]
    {V : Space E n s} {γ γ' : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y y' : n ⊕ Unit → E}
    (hγ : V.IsLastColumn γ y) (hγ' : V.IsLastColumn γ' y') (h_ne : y ≠ y')
    {a : NumberField.RingOfIntegers E} (ha : a ≠ 0) {x k k' : G E s}
    (hk : ((inlLine E s x)⁻¹ * γ * inlLine E s k).2 ∈ principalLevel (n ⊕ Unit) a)
    (hk' : ((inlLine E s x)⁻¹ * γ' * inlLine E s k').2 ∈ principalLevel (n ⊕ Unit) a) {R : ℝ}
    (hR_nonneg : 0 ≤ R) (hR_le : ∀ w : NumberField.InfinitePlace E, R ≤ ‖Φ w (a : E)‖) :
    R * (V.move x).firstMinimum ≤
      ‖((V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)).archCoords (y - y')‖ := by
  set Zx := (V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)
  obtain ⟨w, hw⟩ : ∃ w : n ⊕ Unit → E, a.val • w = y - y' :=
    MulAction.surjective₀ (a.ext.mt ha) (y - y')
  have w_ne : w ≠ 0 := fun h_zero ↦ h_ne (sub_eq_zero.1 (by simp [← hw, h_zero]))
  -- both columns are congruent to the last basis vector mod `a`, so `w` is a lattice vector
  have w_mem : w ∈ Zx.baseLattice := by
    intro i
    obtain ⟨t, t_mem, ht⟩ := hk.2 i (.inr ())
    obtain ⟨t', t'_mem, ht'⟩ := hk'.2 i (.inr ())
    convert sub_mem t_mem t'_mem
    apply (isUnit_algebraMap_finAdele ha).mul_left_cancel
    have h_entry : (Zx.vecAtPoint (a.val • w) i).2 = (Zx.vecAtPoint (y - y') i).2 := by rw [hw]
    -- the left side is `a * (vecAtPoint w i)`, the right one the difference of the two entries
    have h_left : (Zx.vecAtPoint (a.val • w) i).2 =
        algebraMap (NumberField.RingOfIntegers E) (𝔸f E) a * (Zx.vecAtPoint w i).2 := by
      simp [↓map_smulₛₗ, IsScalarTower.algebraMap_apply (NumberField.RingOfIntegers E) E (𝔸f E)]
    have h_right : (Zx.vecAtPoint (y - y') i).2 =
        algebraMap (NumberField.RingOfIntegers E) (𝔸f E) a * (t - t') := by
      simp [Zx, hγ k, hγ' k', mul_sub, ← ht, ← ht', -adeleMatrix_mul]
    exact h_left.symm.trans (h_entry.trans h_right)
  -- the definite summand `⟨1⟩` has no short vector, so it does not lower the first minimum
  have firstMinimum_le_sum : (V.move x).firstMinimum ≤ Zx.firstMinimum := by
    refine .trans (le_inf le_rfl ?_) Rows.inf_le_firstMinimum_sum
    exact firstMinimum_le_one.trans (one_le_firstMinimum fun _ _ ↦ rfl)
  -- a nonzero lattice vector has norm at least `firstMinimum`; `a` stretches it by at least `R`
  calc
    R * (V.move x).firstMinimum ≤ R * ‖Zx.archCoords w‖ := by
      grw [firstMinimum_le_sum, firstMinimum_le w_mem w_ne]
    _ ≤ ‖Zx.archCoords (a.val • w)‖ := by
      rw [← norm_smul_of_nonneg hR_nonneg, norm_eq, norm_eq]
      gcongr with p
      -- the coordinates at the place `p.1` are stretched by `|a|`, which is at least `R`
      simpa [archCoords, -algebraMap_smul, abs_of_nonneg hR_nonneg] using
        mul_le_mul_of_nonneg_right (hR_le p.1) (norm_nonneg _)
    _ = ‖Zx.archCoords (y - y')‖ := by rw [hw]

/-- If `y` is the last column of `1` in `V ⊕ ⟨1⟩` (`hy : V.IsLastColumn 1 y`), then in the space
moved to the point `x ⊕ 1` the length of `y` (the norm of `archCoords y`) is at most the number of
infinite places of `E`. -/
lemma New.Space.IsLastColumn.norm_archCoords_one_le {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E]
    {V : Space E n s} {y : n ⊕ Unit → E}
    (hy : V.IsLastColumn 1 y) (x : G E s) :
    ‖((V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)).archCoords y‖ ≤
      Core.numInfPlaces E := by
  have sqrt_le : √(Core.numInfPlaces E : ℝ) ≤ Core.numInfPlaces E := by
    simp [Real.sqrt_le_self_iff, NeZero.one_le]
  simpa [hy x, archCoords, -adeleMatrix_mul, sum_prod_type, norm_eq] using sqrt_le

/-- At the point `x ⊕ 1`, the last column of `γ` has length at most the number of infinite places
times the product of the local operator norms of `(x ⊕ 1)⁻¹ γ (k ⊕ 1)`, for every `k`. -/
lemma New.Space.IsLastColumn.norm_archCoords_le {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] {V : Space E n s}
    {γ : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : n ⊕ Unit → E} (hy : V.IsLastColumn γ y) (x k : G E s) :
    ‖((V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)).archCoords y‖ ≤
      (∏ w : NumberField.InfinitePlace E,
        ‖(((inlLine E s x)⁻¹ * γ * inlLine E s k).1 w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) *
        Core.numInfPlaces E := by
  set Zx := (V.sum (signedSpace (n := Unit) E 1)).move (inlLine E s x)
  set g := (inlLine E s x)⁻¹ * γ * inlLine E s k
  obtain ⟨y₀, hy₀⟩ := V.exists_isLastColumn 1
  -- `g` maps the last column of `1` to that of `γ`
  have vec_eq : Zx.vecAtPoint y = (1 : ℕ) • g.adeleMatrix *ᵥ Zx.vecAtPoint y₀ := by
    rw [hy k, hy₀ x, mulVec_mulVec]
    simp [g]
  have norm_le : ‖Zx.archCoords y‖ ≤
      (1 : ℕ) * (∏ w : NumberField.InfinitePlace E, ‖(g.1 w).val.val‖) * ‖Zx.archCoords y₀‖ :=
    (mem_and_norm_le_of_vecAtPoint y Zx y₀ g.adeleMatrix 1 (le_prod_opNorm g.1).2 vec_eq).2
  grw [norm_le, hy₀.norm_archCoords_one_le x, Nat.cast_one, one_mul]

/-- Let `E` have a primitive root of unity of order `5040`. A sum over the rational points of
`V ⊕ ⟨1⟩` is a sum over the cosets of the rational points of `V`, embedded by
`inlLine E s : h ↦ h ⊕ 1`. Here `C` is a set of representatives, and `W ⊆ C` contains every `σ`
for which `p` is nonzero somewhere on `σ (G E s ⊕ 1)`, in adelic points. -/
lemma New.Space.tsum_eq_tsum_cosets {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] [HasPrimitiveRoot5040 E] (V : Space E n s)
    {C : Set (V.sum (signedSpace (n := Unit) E 1)).Γ}
    (hC : Subgroup.IsComplement C
      ((inlLine E s).range.subgroupOf (V.sum (signedSpace (n := Unit) E 1)).Γ))
    {W : Set C} {p : G E (s ⊕ᵥ (1 : Unit → ℤˣ)) → ℂ}
    (h_supp : ∀ (σ : C) (h : G E s), p (σ * inlLine E s h) ≠ 0 → σ ∈ W) :
    ∑' γ : (V.sum (signedSpace (n := Unit) E 1)).Γ, p γ =
      ∑' q : W × V.Γ, p (q.1 * inlLine E s q.2) := by
  set Z := V.sum (signedSpace (n := Unit) E 1)
  let emb (δ : V.Γ) : (inlLine E s).range.subgroupOf Z.Γ :=
    ⟨⟨inlLine E s δ, by simp [Z, inlLine, sum_mem_Gamma]⟩, δ, rfl⟩
  have emb_inj : emb.Injective := fun δ δ' h_eq ↦ by
    simpa [emb, inlLine, isClosedEmbedding_sum.injective.eq_iff] using h_eq
  let mul (q : W × V.Γ) : Z.Γ := q.1 * emb q.2
  have mul_inj : mul.Injective := fun q q' (h_eq : mul q = mul q') ↦
    Subtype.val_injective.prodMap emb_inj (hC.1 h_eq)
  have support_le : Function.support (fun γ : Z.Γ ↦ p γ) ⊆ range mul := by
    -- every rational point is `σ * inlLine E s h` for some `σ` in `C`; as `h` is then rational
    -- and `p` vanishes unless `σ ∈ W`, the point is a value of `mul`
    refine hC.2.forall.2 ?_
    rintro ⟨σ, ⟨_, h_rat⟩, h, ⟨⟩⟩ h_ne
    have h_mem_Γ : h ∈ V.Γ := ((sum_mem_Gamma ..).1 h_rat).1
    have σ_mem : σ ∈ W := h_supp σ h h_ne
    exact ⟨(⟨σ, σ_mem⟩, ⟨h, h_mem_Γ⟩), rfl⟩
  exact (mul_inj.tsum_eq support_le).symm

/-- Unfolding of a countable family `P` of integrable functions whose `L¹` norms are summable: the
integrals of the `P i` over the group sum to the integral over the quotient of the sum of all
translates of all `P i` by `V.Γ`. -/
lemma New.Space.hasSum_integral_of_summable_integral_norm {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] (V : Space E n s) {ι : Type*} [Countable ι]
    {P : ι → G E s → ℂ} (hP_int : ∀ i : ι, Integrable (P i))
    (hP_sum : Summable fun i : ι ↦ ∫ h : G E s, ‖P i h‖) :
    HasSum (fun i : ι ↦ ∫ h : G E s, P i h)
      (∫ h : G E s, ∑' q : ι × V.Γ, P q.1 (q.2 * h) ∂V.quotMeasure) := by
  have unfold_norm (i : ι) : HasSum (fun δ : V.Γ ↦ ∫ h, ‖P i (δ * h)‖ ∂V.quotMeasure)
      (∫ h, ‖P i h‖) := (V.hasSum_integral_translates (hP_int i).norm).2
  have summable_norm : Summable fun q : ι × V.Γ ↦ ∫ h, ‖P q.1 (q.2 * h)‖ ∂V.quotMeasure := by
    refine (summable_prod_of_nonneg fun _ ↦ by positivity).2 ⟨fun i ↦ (unfold_norm i).summable, ?_⟩
    simpa only [fun i ↦ (unfold_norm i).tsum_eq] using hP_sum
  have translate_int (q : ι × V.Γ) : Integrable (fun h ↦ P q.1 (q.2 * h)) V.quotMeasure :=
    (V.hasSum_integral_translates (hP_int q.1)).1 q.2
  -- interchange the sum over all pairs `(i, δ)` with the integral
  have pair_sum : HasSum (fun q : ι × V.Γ ↦ ∫ h, P q.1 (q.2 * h) ∂V.quotMeasure)
      (∫ h, ∑' q : ι × V.Γ, P q.1 (q.2 * h) ∂V.quotMeasure) :=
    MeasureTheory.hasSum_integral_of_summable_integral_norm translate_int summable_norm
  -- for each `i`, the terms `(i, δ)` sum to the integral of `P i` over the group
  have fiber_sum (i : ι) : HasSum (fun δ : V.Γ ↦ ∫ h, P i (δ * h) ∂V.quotMeasure) (∫ h, P i h) :=
    (V.hasSum_integral_translates (hP_int i)).2
  exact pair_sum.prod_fiberwise fiber_sum

/-- The product of an integrable function on the real group and the indicator function of the level
`a ≠ 0` is integrable on the adelic group. -/
lemma New.Exchange.integrable_mul_indicator {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (ha : a ≠ 0)
    {ψ : GInf E s → ℂ} (hψ : Integrable ψ) :
    Integrable fun h : G E s ↦ ψ h.1 * indicator (principalLevel n a) 1 h.2 := by
  have level_int : Integrable (indicator (principalLevel n a : Set (Gf E n)) (1 : Gf E n → ℂ)) :=
    ((integrableOn_const (by simp)).mono_set principalLevel_le_stdLevel).integrable_indicator
      (isOpen_principalLevel ha).measurableSet
  exact hψ.mul_prod level_int

/-- The `L¹` norm of `ψ` times the indicator function of the level `a ≠ 0` is the `L¹` norm of
`ψ` on the real group times the volume of the level. -/
lemma New.Exchange.integral_norm_mul_indicator {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (ha : a ≠ 0) (ψ : GInf E s → ℂ) :
    ∫ h : G E s, ‖ψ h.1 * indicator (principalLevel n a) 1 h.2‖ =
      (∫ r : GInf E s, ‖ψ r‖) * volume.real (principalLevel n a : Set (Gf E n)) := by
  simp_rw [norm_mul, volume_eq_prod, norm_indicator_eq_indicator_norm]
  rw [integral_prod_mul fun r ↦ ‖ψ r‖]
  simp [(isOpen_principalLevel ha).measurableSet]

/-- For `F` of level `a`, the integral of `ψ` times the indicator function of the level against the
translate of `F` by `x` is the volume of the level times `realConv ψ F x`, the integral of
`r ↦ ψ r * F (x * (r, 1))` over the real group (right convolution). -/
lemma New.Exchange.integral_mul_indicator_mul_eq_smul_realConv {E n : Type} {s : n → ℤˣ} [Field E]
    [CMType E] [Fintype n] [DecidableEq n] {F : G E s → ℂ}
    {a : NumberField.RingOfIntegers E} (ha : a ≠ 0) (hF_level : HasLevel F (principalLevel n a))
    (ψ : GInf E s → ℂ) (x : G E s) :
    ∫ h : G E s, ψ h.1 * indicator (principalLevel n a) 1 h.2 * F (x * h) =
      volume.real (principalLevel n a : Set (Gf E n)) • realConv ψ F x := by
  have split (h : G E s) : ψ h.1 * indicator (principalLevel n a) 1 h.2 * F (x * h) =
      ψ h.1 * F (x * (h.1, 1)) * indicator (principalLevel n a) (fun _ ↦ 1) h.2 := by
    by_cases h_mem : h.2 ∈ principalLevel n a
    · simp [h_mem, ← hF_level _ h_mem (x * (h.1, 1)), mul_assoc]
    · simp [h_mem]
  simp_rw [split, volume_eq_prod]
  rw [integral_prod_mul fun r ↦ ψ r * F (x * (r, 1)),
    integral_indicator_const _ (isOpen_principalLevel ha).measurableSet, mul_smul_one]
  rfl

/-- Let `E` be a CM field and let the finite part of `g` have principal level `a`. Then the kernel
of level `a` at `g (h ⊕ 1)` is the value of `φ` at the real part of `g (h ⊕ 1)` times the indicator
function of the level `a` at the finite part of `h`. -/
lemma New.Exchange.poincareKernel_mul_inlLine {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] (φ : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ)) → ℂ)
    {a : NumberField.RingOfIntegers E} {g : G E (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hg : g.2 ∈ principalLevel (n ⊕ Unit) a) (h : G E s) :
    poincareKernel φ (principalLevel (n ⊕ Unit) a) (g * inlLine E s h) =
      φ (g.1 * inl s 1 ∘ h.1) * indicator (principalLevel n a) 1 h.2 := by
  have real_eq : (g * inlLine E s h).1 = g.1 * inl s 1 ∘ h.1 := rfl
  have mem_iff :
      g.2 * (inlLine E s h).2 ∈ principalLevel (n ⊕ Unit) a ↔ h.2 ∈ principalLevel n a :=
    (mul_mem_cancel_left hg).trans (inlLine_snd_mem_principalLevel_iff h)
  by_cases h_mem : h.2 ∈ principalLevel n a <;> simp [poincareKernel, real_eq, h_mem, mem_iff]

/-- Decay of one term of a Poincaré series over a CM field `E`. The kernel `poincareKernel φ K g` is
`φ` at the real part of `g` times the indicator function of `K` at its finite part. Here
`φ = translatedCoeff l α ω` is the product over the infinite places `w` of the conjugated discrete
series coefficients of parameters `l w` at `(α w)⁻¹ * g w * ω w`, and `K` is the principal level
`a`. Let each `l w` have a large gap for `2 A`, with `A > 8 (card n + 1)²`, and let `g (k ⊕ 1)` have
finite part of level `a ≠ 0`. Let `t > 0` bound below the products over the infinite places of the
operator norms of `g (h ⊕ 1)`. Then the kernel at `g (h ⊕ 1)` is integrable in `h`. Its `L¹` norm is
at most the volume of the principal level `a` in `Gf E n` times `sliceConst A α ω * t⁻¹ ^ A`. -/
lemma New.Exchange.integral_norm_poincareKernel_le {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {a : NumberField.RingOfIntegers E} (ha : a ≠ 0)
    {A : ℕ} {l : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hA_sq : 8 * (card n + 1) ^ 2 < A)
    (h_gap : ∀ w : NumberField.InfinitePlace E, (l w).HasLargeGap (2 * A))
    (ω α : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) {g : G E (s ⊕ᵥ (1 : Unit → ℤˣ))} {k : G E s}
    (hk : (g * inlLine E s k).2 ∈ principalLevel (n ⊕ Unit) a) {t : ℝ} (ht : 0 < t)
    (ht_le : ∀ h : G E s, t ≤ ∏ w : NumberField.InfinitePlace E,
      ‖((g * inlLine E s h).1 w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) :
    Integrable (fun h : G E s ↦
      poincareKernel (translatedCoeff l α ω) (principalLevel (n ⊕ Unit) a) (g * inlLine E s h)) ∧
    ∫ h : G E s,
        ‖poincareKernel (translatedCoeff l α ω) (principalLevel (n ⊕ Unit) a) (g * inlLine E s h)‖ ≤
      volume.real (principalLevel n a : Set (Gf E n)) * sliceConst A α ω * t⁻¹ ^ A := by
  -- Translated by `k`, the kernel is the slice `ψ` times the indicator function of the level.
  let kernel (h : G E s) : ℂ :=
    poincareKernel (translatedCoeff l α ω) (principalLevel (n ⊕ Unit) a) (g * inlLine E s h)
  let ψ (r : GInf E s) : ℂ := translatedCoeff l α ω ((g * inlLine E s k).1 * inl s 1 ∘ r)
  have kernel_eq (h : G E s) : kernel (k * h) = ψ h.1 * indicator (principalLevel n a) 1 h.2 := by
    simp only [kernel, map_mul, ← mul_assoc]
    exact poincareKernel_mul_inlLine _ hk h
  have slice_ge (r : GInf E s) : t ≤ ∏ w : NumberField.InfinitePlace E,
      ‖((g * inlLine E s k).1 w * inl s 1 (r w)).val.val‖ := by
    have h_le := ht_le (k * (r, 1))
    rwa [map_mul, ← mul_assoc] at h_le
  obtain ⟨ψ_int, ψ_le⟩ : Integrable ψ ∧ ∫ r : GInf E s, ‖ψ r‖ ≤ sliceConst A α ω * t⁻¹ ^ A :=
    integrable_translatedCoeff_and_integral_norm_le hA_sq h_gap ω α _ ht slice_ge
  have shifted_int : Integrable fun h : G E s ↦ kernel (k * h) := by
    simpa only [kernel_eq] using integrable_mul_indicator ha ψ_int
  refine ⟨by simpa using shifted_int.comp_mul_left k⁻¹, ?_⟩
  calc ∫ h : G E s, ‖kernel h‖
    _ = ∫ h : G E s, ‖kernel (k * h)‖ := (integral_mul_left_eq_self (‖kernel ·‖) k).symm
    _ = (∫ r : GInf E s, ‖ψ r‖) * volume.real (principalLevel n a : Set (Gf E n)) := by
      simp_rw [kernel_eq]
      exact integral_norm_mul_indicator ha ψ
    _ ≤ volume.real (principalLevel n a : Set (Gf E n)) * sliceConst A α ω * t⁻¹ ^ A := by
      grw [ψ_le, mul_comm, mul_assoc]

/-- The packing bound. Let the points `col i` of a real normed space of finite dimension at most
`A - 2` have mutual distances at least `d²`, and let `‖col base‖ ≤ d` with `d ≥ 10`. Then the sum
of `(d / ‖col i‖) ^ A` over `i ≠ base` converges and is at most `10 / d`. -/
lemma New.Exchange.tsum_div_norm_pow_le_of_separated {ι X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {col : ι → X} {base : ι} {d : ℝ} {A : ℕ}
    (hd_ten_le : 10 ≤ d) (h_sep : Pairwise fun i j : ι ↦ d ^ 2 ≤ ‖col i - col j‖)
    (h_base : ‖col base‖ ≤ d) (hA : Module.finrank ℝ X + 2 ≤ A) :
    Summable (fun i : Elem {base}ᶜ ↦ (d / ‖col i‖) ^ A) ∧
    ∑' i : Elem {base}ᶜ, (d / ‖col i‖) ^ A ≤ 10 / d := by
  have d_pos : 0 < d := by linarith
  -- away from `base`, norms and mutual distances are at least `d ^ 2 / 2`
  have norm_ge (i : Elem {base}ᶜ) : d ^ 2 / 2 ≤ ‖col i‖ := by
    nlinarith only [h_sep i.property, norm_sub_le (col i) (col base), h_base, hd_ten_le]
  have dist_ge : Pairwise fun i j : Elem {base}ᶜ ↦ d ^ 2 / 2 ≤ ‖col i - col j‖ :=
    fun i j h_ne ↦ (half_le_self (sq_nonneg d)).trans (h_sep (mt Subtype.ext h_ne))
  obtain ⟨summable, tsum_le⟩ : Summable (fun i : Elem {base}ᶜ ↦ ‖col i‖⁻¹ ^ A) ∧
      ∑' i : Elem {base}ᶜ, ‖col i‖⁻¹ ^ A ≤ (5 / (d ^ 2 / 2)) ^ A :=
    tsum_inv_pow_le_of_separated (by positivity) dist_ge norm_ge hA
  simp_rw [div_eq_mul_inv d, mul_pow]
  refine ⟨summable.mul_left _, ?_⟩
  calc ∑' i : Elem {base}ᶜ, d ^ A * ‖col i‖⁻¹ ^ A
    _ ≤ (d * (5 / (d ^ 2 / 2))) ^ A := by grw [tsum_mul_left, tsum_le, mul_pow]
    _ = (10 / d) ^ A := by
      congr 1
      field
    _ ≤ 10 / d := pow_le_of_le_one (by positivity) ((div_le_one d_pos).2 hd_ten_le) (by omega)

/-- The period of a Poincaré series of deep level is its main term, up to a small error. Let `E`
have a primitive root of unity of order `5040` and let `F` be automorphic on `V` of level `a ≠ 0`
and bounded by `S`. Let the parameters `l w` for `V ⊕ ⟨1⟩` have a large gap for `2 A`, and let
`φ = translatedCoeff l α ω`, the product over the infinite places `w` of their conjugated discrete
series coefficients at `(α w)⁻¹ * g w * ω w`. Let `|a| ≥ R ≥ 0` at all infinite places and
`d² ≤ R λ`, where `λ = (V.move x).firstMinimum` is the least length of a nonzero lattice vector at
the point `x`, cut off at `1`. Let `d ≥ 10` be at least the number `f` of infinite places,
`A ≥ 2 f (N + 1) + 2` and `A > 8 (N + 1)²` for `N = card n`. Then the function `ψ : r ↦ φ (r ⊕ 1)`
on the real group of `V` is integrable. The period against `F` of the series with centre `x ⊕ 1`
differs from the volume of `principalLevel n a` times `realConv ψ F x` by at most that volume times
`sliceConst A α ω * S * (10 / d)`. -/
lemma New.Exchange.norm_poincare_period_sub_le {E n : Type} {s : n → ℤˣ} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {V : Space E n s} [HasPrimitiveRoot5040 E]
    {F : G E s → ℂ} {S : ℝ} {a : NumberField.RingOfIntegers E} {R : ℝ} {A : ℕ} {d : ℝ}
    (hF : V.IsAutomorphic F) (hS : ∀ g : G E s, ‖F g‖ ≤ S) (ha : a ≠ 0)
    {l : NumberField.InfinitePlace E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hF_level : HasLevel F (principalLevel n a))
    (hR_le : ∀ w : NumberField.InfinitePlace E, R ≤ ‖Φ w (a : E)‖)
    (hA : 2 * Core.numInfPlaces E * (card n + 1) + 2 ≤ A) (hA_sq : 8 * (card n + 1) ^ 2 < A)
    (h_gap : ∀ w : NumberField.InfinitePlace E, (l w).HasLargeGap (2 * A)) (hR_nonneg : 0 ≤ R)
    (x : G E s) (h_sep : d ^ 2 ≤ R * (V.move x).firstMinimum) (hd : Core.numInfPlaces E ≤ d)
    (hd_ten_le : 10 ≤ d) (ω α : GInf E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    Integrable (fun r : GInf E s ↦ translatedCoeff l α ω (inl s 1 ∘ r)) ∧
    ‖∫ h : G E s, ∑' γ : (V.sum (signedSpace (n := Unit) E 1)).Γ,
          poincareKernel (translatedCoeff l α ω) (principalLevel (n ⊕ Unit) a)
            ((inlLine E s x)⁻¹ * γ * inlLine E s h) * F h ∂V.quotMeasure -
        volume.real (principalLevel n a : Set (Gf E n)) •
          realConv (fun r : GInf E s ↦ translatedCoeff l α ω (inl s 1 ∘ r)) F x‖ ≤
      volume.real (principalLevel n a : Set (Gf E n)) * sliceConst A α ω * S * (10 / d) := by
  -- Unfold the period over the cosets `γ` of `V.Γ` in `Z.Γ`; only those that can meet the level
  -- condition contribute. The coset of `1` is the main term. The others are indexed by their last
  -- columns `col γ`, which are `d ^ 2`-separated, and the term of `γ` decays like `‖col γ‖⁻¹ ^ A`.
  set Z : Space E (n ⊕ Unit) (s ⊕ᵥ 1) := V.sum (signedSpace (n := Unit) E 1)
  set vol : ℝ := volume.real (principalLevel n a : Set (Gf E n))
  let transl (γ : Z.Γ) (h : G E s) : G E (s ⊕ᵥ 1) := (inlLine E s x)⁻¹ * γ.val * inlLine E s h
  let kernel (g : G E (s ⊕ᵥ 1)) : ℂ :=
    poincareKernel (translatedCoeff l α ω) (principalLevel (n ⊕ Unit) a) g
  let term (γ : Z.Γ) (h : G E s) : ℂ := kernel (transl γ h) * F h
  have slice_int (g : GInf E (s ⊕ᵥ 1)) :
      Integrable fun r : GInf E s ↦ translatedCoeff l α ω (g * inl s 1 ∘ r) :=
    (integrable_translatedCoeff_and_integral_norm_le hA_sq h_gap ω α g one_pos
      fun r ↦ (le_prod_opNorm fun w ↦ g w * inl s 1 (r w)).1).1
  refine ⟨by simpa only [one_mul] using slice_int 1, ?_⟩
  have d_pos : 0 < d := by linarith
  have S_nonneg : 0 ≤ S := (norm_nonneg _).trans (hS x)
  -- `reps` represents the cosets, `supp` those meeting the level condition, `base` is that of `1`
  obtain ⟨reps, hC, one_mem⟩ := ((inlLine E s).range.subgroupOf Z.Γ).exists_isComplement_left 1
  have : Countable reps := reps.to_countable.to_subtype
  let supp : Set reps := {γ : reps | ∃ k : G E s, (transl γ k).2 ∈ principalLevel (n ⊕ Unit) a}
  obtain ⟨k, hk⟩ :
      ∃ k : supp → G E s, ∀ γ : supp, (transl γ (k γ)).2 ∈ principalLevel (n ⊕ Unit) a :=
    Classical.skolem.1 fun γ : supp ↦ γ.property
  let base : supp := ⟨⟨1, one_mem⟩, x, by simp [transl]⟩
  -- `col γ`: the last column of `γ` in the Euclidean coordinates at `x ⊕ 1`
  obtain ⟨y, hy⟩ : ∃ y : Z.Γ → n ⊕ Unit → E, ∀ γ : Z.Γ, V.IsLastColumn γ (y γ) :=
    Classical.skolem.1 V.exists_isLastColumn
  let col (γ : supp) : EuclideanSpace ℂ (NumberField.InfinitePlace E × (n ⊕ Unit)) :=
    (Z.move (inlLine E s x)).archCoords (y γ)
  have separated : Pairwise fun γ γ' : supp ↦ d ^ 2 ≤ ‖col γ - col γ'‖ := by
    intro γ γ' h_ne
    -- if the columns agreed, `γ⁻¹ * γ'` would lie in the image of `inlLine E s`, so `γ = γ'`
    have y_ne : y γ ≠ y γ' := by
      intro y_eq
      have hγ' : V.IsLastColumn γ' (y γ) := by simpa only [y_eq] using hy γ'
      exact h_ne (Subtype.ext (hC.leftQuotientEquiv.symm.injective
        (QuotientGroup.eq.2 ((hy γ).inv_mul_mem_range hγ'))))
    rw [← map_sub]
    exact h_sep.trans
      ((hy γ).le_norm_archCoords_sub (hy γ') y_ne ha (hk γ) (hk γ') hR_nonneg hR_le)
  have norm_base_le : ‖col base‖ ≤ d := ((hy 1).norm_archCoords_one_le x).trans hd
  obtain ⟨summable, tsum_le⟩ : Summable (fun γ : Elem {base}ᶜ ↦ (d / ‖col γ‖) ^ A) ∧
      ∑' γ : Elem {base}ᶜ, (d / ‖col γ‖) ^ A ≤ 10 / d :=
    tsum_div_norm_pow_le_of_separated hd_ten_le separated norm_base_le
      (by simpa [← mul_assoc, finrank_real_of_complex])
  have kernel_int (γ : supp) : Integrable fun h : G E s ↦ kernel (transl γ h) :=
    (integral_norm_poincareKernel_le ha hA_sq h_gap ω α (hk γ) one_pos fun h ↦
      (le_prod_opNorm (transl γ h).1).1).1
  have term_int (γ : supp) : Integrable (term γ) :=
    (kernel_int γ).mul_bdd hF.1.aestronglyMeasurable (.of_forall hS)
  -- the decay: the product of the local operator norms of `transl γ h` is at least `‖col γ‖ / d`
  have term_le (γ : Elem {base}ᶜ) :
      ∫ h, ‖term γ h‖ ≤ vol * sliceConst A α ω * S * (d / ‖col γ‖) ^ A := by
    have col_pos : 0 < ‖col γ‖ := by
      nlinarith only [separated γ.property, norm_sub_le (col γ) (col base), norm_base_le, hd_ten_le]
    have norm_transl_ge (h : G E s) :
        ‖col γ‖ / d ≤ ∏ w, ‖((transl γ h).1 w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ := by
      have column_le : ‖col γ‖ ≤
          (∏ w, ‖((transl γ h).1 w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) * Core.numInfPlaces E :=
        (hy γ).norm_archCoords_le x h
      grw [div_le_iff₀ d_pos, column_le, hd]
    have kernel_le : ∫ h, ‖kernel (transl γ h)‖ ≤ vol * sliceConst A α ω * (‖col γ‖ / d)⁻¹ ^ A :=
      (integral_norm_poincareKernel_le ha hA_sq h_gap ω α (hk γ) (div_pos col_pos d_pos)
        norm_transl_ge).2
    calc
      ∫ h, ‖term γ h‖ ≤ ∫ h, ‖kernel (transl γ h)‖ * S :=
        integral_mono (term_int γ).norm ((kernel_int γ).norm.mul_const S) fun h ↦ by
          grw [norm_mul, hS]
      _ ≤ vol * sliceConst A α ω * S * (d / ‖col γ‖) ^ A := by
        grw [integral_mul_const, kernel_le, inv_div, mul_right_comm]
  -- the sum over `Z.Γ` is a sum over cosets in `supp` and elements of `V.Γ`
  have tsum_eq (h : G E s) : ∑' γ : Z.Γ, term γ h = ∑' q : supp × V.Γ, term q.1 (q.2 * h) := by
    let p (g : G E (s ⊕ᵥ 1)) : ℂ := kernel ((inlLine E s x)⁻¹ * g * inlLine E s h) * F h
    have p_supp (σ : reps) (δ : G E s) (h_ne : p (σ * inlLine E s δ) ≠ 0) : σ ∈ supp := by
      have level : ((inlLine E s x)⁻¹ * (σ * inlLine E s δ) * inlLine E s h).2 ∈
          principalLevel (n ⊕ Unit) a :=
        mem_of_indicator_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h_ne))
      exact ⟨δ * h, by simpa [transl, mul_assoc] using level⟩
    have cosets : ∑' γ : Z.Γ, p γ = ∑' q : supp × V.Γ, p (q.1 * inlLine E s q.2) :=
      V.tsum_eq_tsum_cosets hC p_supp
    simpa [hF.2, p, term, transl, mul_assoc] using cosets
  -- unfolding over `V.Γ` turns the period into the sum of the integrals of `term γ` over the group
  have summable_norm : Summable fun γ : supp ↦ ∫ h, ‖term γ h‖ :=
    .compl_add (s := {base}) (.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      term_le (summable.mul_left _)) .of_finite
  have period : HasSum (fun γ : supp ↦ ∫ h, term γ h)
      (∫ h, ∑' γ : Z.Γ, term γ h ∂V.quotMeasure) := by
    simp_rw [tsum_eq]
    exact V.hasSum_integral_of_summable_integral_norm term_int summable_norm
  -- at `base`, translate by `x`: as `F` has level `a`, the integral is `vol` times the convolution
  have main_term : ∫ h, term base h =
      vol • realConv (fun r : GInf E s ↦ translatedCoeff l α ω (inl s 1 ∘ r)) F x := by
    have kernel_base (h : G E s) : kernel (transl base (x * h)) =
        translatedCoeff l α ω (inl s 1 ∘ h.1) * indicator (principalLevel n a) 1 h.2 := by
      simpa [kernel, transl, base] using
        poincareKernel_mul_inlLine (translatedCoeff l α ω) (g := 1) (Subgroup.one_mem _) h
    rw [← integral_mul_left_eq_self _ x, ← integral_mul_indicator_mul_eq_smul_realConv ha hF_level]
    simp only [term, kernel_base]
  have rest : HasSum (fun γ : Elem {base}ᶜ ↦ ∫ h, term γ h)
      (∫ h, ∑' γ : Z.Γ, term γ h ∂V.quotMeasure - ∫ h, term base h) :=
    (hasSum_singleton ..).hasSum_iff_compl.1 period
  have const_nonneg : 0 ≤ sliceConst A α ω := Finset.prod_nonneg fun w _ ↦ by positivity
  rw [← main_term]
  calc
    _ ≤ vol * sliceConst A α ω * S * ∑' γ : Elem {base}ᶜ, (d / ‖col γ‖) ^ A :=
      rest.norm_le_of_bounded (summable.hasSum.mul_left _)
        fun γ ↦ (norm_integral_le_integral_norm _).trans (term_le γ)
    _ ≤ vol * sliceConst A α ω * S * (10 / d) := by grw [tsum_le]

end DeepLevelPeriod
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.PathData
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Moduli, spaces, moves, path data and periods on the two grids

This file sets up the two grids of hermitian spaces attached to admissible data `D` and an `m`-fold
twist `ϑ`. A node is a triple `(z, a, b)`: the space `Y^a_b` for `z = false` and `Ỹ^b_a` for
`z = true`. The element `ϖ = π_M = New.Data.piM`, of norm `M`, generates the product of the chosen
places, and Q is the product of the places of `ϑ`. This file defines the moduli of the grids, the
spaces, characters, levels and moves at the nodes and edges, then functions on tuples of matrices
and the periods formed with them.

## Main definitions and results

* `New.Data.gridModulus`: the modulus `𝔪 = 𝔟 Q` with `𝔟 = ϖ ^ D.natB`. For the twist `1` it is `𝔟`
  (`New.Data.gridModulus_one_ideal`).
* `New.Data.liftMove`, `New.Data.transposedMove`: the theta lift `(a, b) → (a + 1, b)` and the
  transposed lift `(a, b + 1) → (a, b)` with a single matrix as finite datum.
* `New.Data.IsPathDatum`: functions of a matrix per edge of a path that are equivariant at the inner
  nodes and under the level `𝔟` at `Ỹ^m_0`, vanish unless the vertical edges (those whose character
  carries the twist) carry split injective matrices, and take sums of few roots of unity as values.
* `New.Data.gridPeriod`, `New.Data.IsProportional`: the period of path data, and the relation
  `Ψ ∝ Ξ`.

Notions from other files:
* `New.Modulus`: a nonzero ideal of O_E prime to its complex conjugate.
* `New.Data.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `New.Data.GridIndex`, `New.Data.gridSigns`, `New.Data.gridParam`: the index set of a basis, the
  signs of the hermitian form and twice the parameter of the type at a node with an offset o; the
  grids have o = 0.
* `New.Exchange.IsEdgeFamily`: a family of characters over two pairs of conjugate cuspidal types
  which, with a polynomial, form an edge for the real Weil representation.
-/

noncomputable section

namespace New.Data

/-!
## The moduli and levels of the grids

* `New.Data.triangleModulus`: the modulus of the transposed lifts between the nodes `(0, b)`, whose
  datum is the indicator of an inclusion matrix: `𝔪₀ = ϖ Q` in grid `Y` and `𝔟 = ϖ ^ D.natB` in
  grid `Ỹ`. It divides the grid modulus (`New.Data.gridModulus_ideal_le_triangleModulus_ideal`).
-/

section GridModuli

open _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist)

lemma piM_dvd_gridLevelGen : D.piM ∣ D.gridLevelGen := by simp [NeZero.ne]

end GridModuli

/-!
## Spaces, characters, levels and moves of the two grids

The node `(false, a, b)` is `Y^a_b`, the node `(true, a, b)` is `Ỹ^b_a`, and `Y^0_j` is the space
`Y_j`. Throughout, `ϖ` generates the product of the chosen places, `𝔟 = ϖ ^ D.natB`, and Q is the
product of the places of the twist ϑ.
-/

end New.Data

/-!
## Path data and periods on the two grids

Tuples of matrices modulo `𝔪` on the edges of a path, path data, the maps on forms along a path,
and periods with the relation `Ψ ∝ Ξ`. The groups of integral points act through their quotients,
the invertible matrices modulo `𝔪`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.DeepLevelVanishing
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.DiscreteSeries end GRHReadable.New.DiscreteSeries
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vanishing of forms on Y₀ orthogonal to the deep level on Ỹ^0_0

A form `y` of level `J_M = D.chosenLevel` on a hermitian space `V` is zero if it is orthogonal to
the restrictions of all forms of the deep level `J(𝔟)` on `V ⊕ ⟨1⟩`, translated by a suitable real
point `ω`. This requires size conditions on the level and a lower bound for the pairing of the
matrix coefficients for the parameter `l` of `V` and the parameter `l'` of `V ⊕ ⟨1⟩`.

Every bound `S` of `‖y‖` is halved. The smoothing of `y` is its convolution with the translated
coefficient for `l'`; the point `ω` with the lower bound for the pairing comes from steepness, in
the proof of `New.Data.exists_eq_zero_of_orthogonal_gridLevelForms`.

1. Decay: `New.Exchange.integral_typeKernelMajorant_le`.
2. The cusp: `New.Exchange.norm_le_half_of_firstMinimum_lt`.
3. A Poincaré series is a form, so its period is zero:
   `New.Exchange.poincare_period_translatedCoeff_eq_zero`.
4. Unfolding shows that the smoothing of `y` is small: `New.Exchange.norm_poincare_period_sub_le`
   and `New.Exchange.norm_realConv_translatedCoeff_le`.
5. Undoing the smoothing: `New.Exchange.norm_le_half_of_le_firstMinimum`.

## Main definitions and results

* `New.Exchange.HasDeepLevelSizes`: the size conditions. The real number `m` in them is at least a
  power of `β` that absorbs all constants in the estimates.
* `New.Exchange.eq_zero_of_petersson_translate_eq_zero`: the criterion at a given real point;
  `New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero` chooses the point place by
  place.
* `New.Data.exists_eq_zero_of_orthogonal_gridLevelForms`: the forms of level `J(𝔟)` on `Ỹ^0_0`,
  restricted to `U(Y₀)` after translation by one real point, detect every nonzero form of level
  `J_M` on `Y₀`.

Notions from other files:
* `New.typeKernel`: `typeKernel l s` is the product over the infinite places `w` of the formal
  degree times the conjugate matrix coefficient `(l w).dsCoeff` of the parameter `l w`.
* `New.Space.IsForm`: `V.IsForm e F` says that `F` is automorphic, bounded, and fixed by the right
  convolution `New.realConv` with `e` over the real points (if `e` is integrable).
* `New.Space.firstMinimum`: the least norm of a nonzero vector of the lattice of a space, cut off at
  `1`; `V.move x` is the space `V` with its adelic frame multiplied by `x`.
* `New.Data.principalForms`, `New.Data.gridLevelForms`: the forms fixed by `D.chosenLevel`, and the
  forms on `Ỹ^i_0` fixed by the deep level, that is, the principal level of
  `D.gridLevelGen = D.piM ^ D.natB`, where `D.piM * star D.piM = D.M` is `M`.
* `New.Data.spaceY`: the hermitian space `Y_j` with its adelic frame, chosen as in
  `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`.
* `(l w).HasLargeGap B`: the entries of `l w = 2λ` are distinct, of the parity of `card n - 1`, and
  entries of `λ` with different signs are at least `500 n³ + B` apart; `dsCoeff` is the matrix
  coefficient of the parameter and `dsKernel` its conjugate times the formal degree.

## Relation to the literature

Nonvanishing periods via Poincaré series of deep level and restriction results of Burger–Sarnak type
are known in the literature. Related work: Prasad–Schulze-Pillot, Generalised form of a conjecture
of Jacquet, 2008; Harris, Testing rationality of coherent cohomology of Shimura varieties, 2014;
Muić, Fourier coefficients of automorphic forms and integrable discrete series, 2015.
-/

/-!
## A vanishing criterion through restrictions of deep level forms

The parameter `l` of the forms on `V` has large gaps for `4 A`, and the parameter `l'` of the forms
on `V ⊕ ⟨1⟩` has large gaps for `2 A`, with `8 (card n + 1)² < A`.
-/

section DeepLevelTest

open _root_.GRHReadable.New _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.ComplexConjugate _root_.GRHReadable.New.Space _root_.GRHReadable.New.DiscreteSeries _root_.GRHReadable.New.U

variable {P : Parameters} {D : Data P} (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
  {s : n → ℤˣ} {V : Space D.E n s} (A : ℕ) {L N : ℕ}

/-- A Lipschitz bound under left translation for the product over the infinite places `w` of the
conjugate matrix coefficients `(l w).dsCoeff`. The parameters `l w` are integer vectors with entries
bounded by `L` and large gaps: entries of `l w / 2` with different signs differ by at least
`500 n³ + 4 A`. If `β` bounds `2000 (card n + L + 1)⁶` and the number `D.f` of infinite places and
`u` is a real point within `δ` of `1`, the values at `u⁻¹ * z` and `z` differ by at most `β² δ`. -/
lemma New.Exchange.norm_prod_conj_dsCoeff_inv_mul_sub_le {β δ : ℝ}
    {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    (hβ : 2000 * (card n + L + 1) ^ 6 ≤ β) (hfβ : D.f ≤ β) {u : GInf D.E s} (hu : dist u 1 ≤ δ)
    (z : GInf D.E s) :
    ‖∏ w : NumberField.InfinitePlace D.E, conj ((l w).dsCoeff ((u⁻¹ * z) w)) -
      ∏ w : NumberField.InfinitePlace D.E, conj ((l w).dsCoeff (z w))‖ ≤ β * (β * δ) := by
  -- There are at most `β` factors, each of norm at most `1` and with Lipschitz constant `β`.
  have β_nonneg : 0 ≤ β := hβ.trans' (by positivity)
  have δ_nonneg : 0 ≤ δ := dist_nonneg.trans hu
  let c (g : GInf D.E s) (w : NumberField.InfinitePlace D.E) : ℂ := conj ((l w).dsCoeff (g w))
  have factor_le (w : NumberField.InfinitePlace D.E) : ‖c (u⁻¹ * z) w - c z w‖ ≤ β * δ := by
    have const_le : (100 * (card n + L + 1) ^ 5 : ℝ) ≤ β := hβ.trans' (mod_cast by lia)
    -- `conj (dsCoeff g) = dsCoeff g⁻¹`, and `dsCoeff` is Lipschitz under right translation.
    calc ‖c (u⁻¹ * z) w - c z w‖
      _ = ‖(l w).dsCoeff ((z w)⁻¹ * u w : USign s) - (l w).dsCoeff ((z w)⁻¹ : USign s)‖ := by
        simp_rw [c, ← dsCoeff_inv (h_gap w), Pi.mul_apply, Pi.inv_apply, _root_.mul_inv_rev,
          inv_inv]
      _ ≤ 100 * (card n + L + 1) ^ 5 * ‖(u w : Matrix n n ℂ) - 1‖ :=
        norm_dsCoeff_sub_le (hg := h_gap w) (hl w) _ _
      _ ≤ β * δ := by
        gcongr
        exact (dist_eq_norm _ _).symm.trans_le ((dist_le_pi_dist u 1 w).trans hu)
  have sub_le : ‖c (u⁻¹ * z) - c z‖ ≤ β * δ := (pi_norm_le_iff_of_nonempty _).2 factor_le
  have norm_le_one (g : GInf D.E s) : ‖c g‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonempty _).2 fun w ↦ by simp [c, norm_dsCoeff_le_one (h_gap w)]
  -- `prodMap` is the product map `c ↦ ∏ w, c w`, multilinear of norm `1`.
  let prodMap : ContinuousMultilinearMap ℂ (fun _ : NumberField.InfinitePlace D.E ↦ ℂ) ℂ :=
    .mkPiAlgebra ℂ (NumberField.InfinitePlace D.E) ℂ
  calc ‖prodMap (c (u⁻¹ * z)) - prodMap (c z)‖
    _ ≤ ‖prodMap‖ * D.f * max ‖c (u⁻¹ * z)‖ ‖c z‖ ^ (D.f - 1) * ‖c (u⁻¹ * z) - c z‖ :=
      prodMap.norm_image_sub_le _ _
    _ ≤ ‖prodMap‖ * β * 1 ^ (D.f - 1) * (β * δ) := by
      grw [norm_le_one, norm_le_one, max_self, hfβ, sub_le]
    _ = β * (β * δ) := by simp [prodMap]

variable {n A} {β m : ℝ}

section Sizes
omit [Nonempty n]

section

omit [DecidableEq n]

lemma New.Exchange.HasDeepLevelSizes.sixteen_le
    (h_size : Exchange.HasDeepLevelSizes D n A L N β m) : 16 ≤ β :=
  h_size.rank_pow_le.trans' (mod_cast by lia)

/-- The size conditions for the deep level force the constant `β` to be at most the radius `m`,
which is at least a power of `β`. -/
lemma New.Exchange.HasDeepLevelSizes.beta_le_m (h_size : Exchange.HasDeepLevelSizes D n A L N β m) :
    β ≤ m := by
  have one_le : 1 ≤ β := by linarith [h_size.sixteen_le]
  have hA : N < A := h_size.exponent_lt
  exact (le_self_pow₀ one_le (by lia)).trans h_size.pow_le

/-- The comparison of constants behind `integral_typeKernelMajorant_le`. Of the size conditions for
the deep level it uses `8 (card n + 1)² < A`, `N < A`, `2000 (card n + L + 1)⁶ ≤ β` and
`β ^ (20 A (D.f + 1)) ≤ m`. The left side is the `D.f`-th power of the bound for the local
integrals; it is small against `m`. -/
lemma New.Exchange.HasDeepLevelSizes.pow_places_le_div
    (h_size : Exchange.HasDeepLevelSizes D n A L N β m) :
    (8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ (2 * A)) ^ D.f ≤
      m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f := by
  have hA : 8 * (card n + 1) ^ 2 < A := h_size.rank_sq_lt
  have hN : N < A := h_size.exponent_lt
  have hβ₁₆ : 16 ≤ β := h_size.sixteen_le
  have exponent_le : 1 + 2 * card n ^ 2 + 2 * A + (N + 2 * (3 * A)) ≤ 20 * A := by nlinarith
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ ≤ (β * β ^ (2 * card n ^ 2) * β ^ (2 * A)) ^ D.f * (β ^ N * (β * β) ^ (3 * A)) ^ D.f *
        (β * β) := by
      gcongr
      exacts [by linarith, h_size.rank_pow_le, by linarith, by linarith]
    _ = β ^ ((1 + 2 * card n ^ 2 + 2 * A + (N + 2 * (3 * A))) * D.f + 2) := by ring
    _ ≤ β ^ (20 * A * (D.f + 1)) :=
      pow_le_pow_right₀ (by linarith) (by nlinarith [Nat.mul_le_mul_right D.f exponent_le])
    _ ≤ m := h_size.pow_le

end

/-- Under the size conditions `HasDeepLevelSizes`, `D.M * κ²` is at most `β ≤ m`. Here
`κ = cuspConst D.E n D.cyclotomicConductor` is the constant of the cusp estimate
`IsForm.norm_le_of_firstMinimum_lt`. So where `V.firstMinimum` is at least the threshold
`(m⁻² / (D.M κ²)) ^ card n` of that estimate, `m² ≤ m ^ (3 card n + 2) * V.firstMinimum`. -/
lemma New.Exchange.HasDeepLevelSizes.sq_le_pow_mul_firstMinimum
    (h_size : Exchange.HasDeepLevelSizes D n A L N β m)
    (h_large : (m⁻¹ ^ 2 / (D.M * cuspConst D.E n D.cyclotomicConductor ^ 2)) ^ card n ≤
      V.firstMinimum) :
    m ^ 2 ≤ m ^ (3 * card n + 2) * V.firstMinimum := by
  have m_ge : 16 ≤ m := h_size.sixteen_le.trans h_size.beta_le_m
  have const_le : D.M * cuspConst D.E n D.cyclotomicConductor ^ 2 ≤ m :=
    h_size.cuspConst_sq_le.trans h_size.beta_le_m
  have const_pos : 0 < D.M * cuspConst D.E n D.cyclotomicConductor ^ 2 := by
    grw [← one_le_cuspConst]
    simp [NeZero.pos]
  calc m ^ 2
    _ = m ^ (3 * card n + 2) * (m⁻¹ ^ 2 / m) ^ card n := by
      rw [show m⁻¹ ^ 2 / m = (m ^ 3)⁻¹ by field, inv_pow, ← pow_mul, pow_add]
      field
    _ ≤ m ^ (3 * card n + 2) * V.firstMinimum := by grw [← h_large, const_le]

end Sizes

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let the parameters `l w` have large gaps for `4 A` and entries bounded by `L`. Then
`typeKernelMajorant l A`, the product over the infinite places `w` of the formal degree of `l w`
times `(2 / ‖u w‖) ^ (2 A)`, is integrable over the real points `u`. Under the size conditions for
the deep level, where `β` dominates the constants, `β ^ N` is the loss in the local pairings and
`m` is at least a large power of `β`, its integral is at most
`m / (16 β) / (β ^ N (2 β) ^ (3 A)) ^ D.f`, with `D.f` the number of infinite places. -/
lemma New.Exchange.integral_typeKernelMajorant_le {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L) :
    Integrable (typeKernelMajorant l A) ∧
    ∫ u : GInf D.E s, typeKernelMajorant l A u ≤
      m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f := by
  have hA : 8 * (card n + 1) ^ 2 < A := h_size.rank_sq_lt
  let factor (w : NumberField.InfinitePlace D.E) (g : USign s) : ℝ :=
    (l w).formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ (2 * A)
  let C : ℝ := 8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ (2 * A)
  have tail (w : NumberField.InfinitePlace D.E) :
      Integrable (factor w) ∧ ∫ g : USign s, factor w g ≤ C :=
    integral_tail_le (hg := h_gap w) (hl w) (2 * A) (by lia)
  refine ⟨.fintype_prod fun w ↦ (tail w).left, ?_⟩
  calc ∫ u : GInf D.E s, ∏ w, factor w (u w)
    _ = ∏ w, ∫ g : USign s, factor w g := integral_fintype_prod_volume_eq_prod factor
    _ ≤ C ^ D.f := (prod_le_prod₀ (fun w _ ↦ by positivity [formalDegree_pos (h_gap w)])
      fun w _ ↦ (tail w).right).trans_eq (by rw [prod_const, card_univ])
    _ ≤ m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f := h_size.pow_places_le_div

/-- The kernel `typeKernel l s` varies slowly. Let the parameters `l w` have large gaps for `4 A`
and entries bounded by `L`, and assume the size conditions `HasDeepLevelSizes D n A L N β m`: `β`
dominates the constants and `m` is at least a large power of `β`. For a real point `u` within
`m⁻¹ ^ 2` of `1`, the values of the kernel at `u⁻¹ * z` and `z` differ by at most `β / m` times the
sum of the values at these points of `typeKernelMajorant l A`, the function
`u ↦ ∏ w, deg(l w) (2 / ‖u w‖) ^ (2 A)` with `deg` the formal degree. -/
lemma New.Exchange.norm_typeKernel_inv_mul_sub_le {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    {u : GInf D.E s} (hu : dist u 1 ≤ m⁻¹ ^ 2) (z : GInf D.E s) :
    ‖typeKernel l s (u⁻¹ * z) - typeKernel l s z‖ ≤
      (typeKernelMajorant l A (u⁻¹ * z) + typeKernelMajorant l A z) * (β / m) := by
  have hβ₁₆ : 16 ≤ β := h_size.sixteen_le
  have m_ge : 16 ≤ m := hβ₁₆.trans h_size.beta_le_m
  let deg : ℝ := ∏ w, (l w).formalDegree
  let ψ (g : GInf D.E s) : ℂ := ∏ w, conj ((l w).dsCoeff (g w))
  let decay (g : GInf D.E s) : ℝ := ∏ w, (2 / ‖(g w : Matrix n n ℂ)‖) ^ (2 * A)
  have deg_pos : 0 < deg := prod_pos fun w _ ↦ formalDegree_pos (h_gap w)
  have kernel_eq (g : GInf D.E s) : typeKernel l s g = deg * ψ g := by
    simp [typeKernel, dsKernel, deg, ψ, prod_mul_distrib]
  have majorant_eq (g : GInf D.E s) : typeKernelMajorant l A g = deg * decay g := prod_mul_distrib
  have ψ_le (g : GInf D.E s) : ‖ψ g‖ ≤ decay g ^ 2 :=
    calc ‖ψ g‖
      _ = ∏ w, ‖(l w).dsCoeff (g w)‖ := by simp only [ψ, norm_prod, RCLike.norm_conj]
      _ ≤ ∏ w, (2 / ‖(g w : Matrix n n ℂ)‖) ^ (4 * A) := by
        gcongr with w
        exact norm_dsCoeff_le_pow (h_gap w) le_add_self (g w)
      _ = decay g ^ 2 := by simp only [decay, ← prod_pow, ← pow_mul]; ring_nf
  have lipschitz : ‖ψ (u⁻¹ * z) - ψ z‖ ≤ β * (β * m⁻¹ ^ 2) :=
    norm_prod_conj_dsCoeff_inv_mul_sub_le n A h_gap hl h_size.rank_pow_le h_size.places_le hu z
  have ψ_sub_le : ‖ψ (u⁻¹ * z) - ψ z‖ ≤ (decay (u⁻¹ * z) + decay z) * (β / m) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    calc ‖ψ (u⁻¹ * z) - ψ z‖ ^ 2
      _ ≤ β * (β * m⁻¹ ^ 2) * (decay (u⁻¹ * z) ^ 2 + decay z ^ 2) := by
        rw [sq ‖_‖]
        nth_grw 1 [lipschitz, norm_sub_le, ψ_le, ψ_le]
      _ ≤ β * (β * m⁻¹ ^ 2) * (decay (u⁻¹ * z) + decay z) ^ 2 := by
        gcongr
        exact pow_add_pow_le (by positivity) (by positivity) two_ne_zero
      _ = ((decay (u⁻¹ * z) + decay z) * (β / m)) ^ 2 := by ring
  calc ‖typeKernel l s (u⁻¹ * z) - typeKernel l s z‖
    _ = deg * ‖ψ (u⁻¹ * z) - ψ z‖ := by
      rw [kernel_eq, kernel_eq, ← mul_sub, norm_mul, Complex.norm_of_nonneg deg_pos.le]
    _ ≤ deg * ((decay (u⁻¹ * z) + decay z) * (β / m)) := by gcongr
    _ = _ := by rw [majorant_eq, majorant_eq, ← mul_add, mul_assoc]

/-- High in a cusp a form is at most half of its bound. Assume the size conditions
`HasDeepLevelSizes D n A L N β m`, and let the parameters `l w` have large gaps for `4 A` and
entries bounded by `L`. Let `y` be a form on `V` of type `l`, right invariant under the principal
congruence subgroup of level `D.M` (`HasLevel`) and bounded by `S`. Where the first minimum of the
lattice of `V.move x` is below the threshold of the cusp estimate, whose constant is
`cuspConst D.E n D.cyclotomicConductor`, we have `‖y x‖ ≤ S / 2`. -/
lemma New.Exchange.norm_le_half_of_firstMinimum_lt {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    {y : G D.E s → ℂ} (hy : V.IsForm (typeKernel l s) y)
    (hy_level : HasLevel y (principalLevel n D.M))
    {S : ℝ} (hS : ∀ g : G D.E s, ‖y g‖ ≤ S) {x : G D.E s}
    (h_small : (V.move x).firstMinimum <
      (m⁻¹ ^ 2 / (D.M * cuspConst D.E n D.cyclotomicConductor ^ 2)) ^ card n) :
    ‖y x‖ ≤ S / 2 := by
  -- By cuspidality (`IsForm.norm_le_of_firstMinimum_lt`) it is enough to bound
  -- `‖y (x * (u, 1)) - y x‖` by `S / 2` for real points `u` within `m⁻¹ ^ 2` of `1`.
  have hβ₁₆ : 16 ≤ β := h_size.sixteen_le
  have m_ge : 16 ≤ m := hβ₁₆.trans h_size.beta_le_m
  have S_nonneg : 0 ≤ S := (norm_nonneg (y x)).trans (hS x)
  have cusp : IsCuspKernel (4 * A) (typeKernel l s) := isCuspKernel_typeKernel h_gap
  let major : GInf D.E s → ℝ := typeKernelMajorant l A
  obtain ⟨major_int, integral_major⟩ := integral_typeKernelMajorant_le h_size h_gap hl
  have integral_le : ∫ u, major u ≤ m / (16 * β) :=
    integral_major.trans (div_le_self (by positivity) (by bound))
  refine hy.norm_le_of_firstMinimum_lt cusp P.conductor_mem_differentIdeal NeZero.out hy_level
    (δ := m⁻¹ ^ 2) (by positivity) (by bound) h_small fun u hu ↦ ?_
  have integrand_le (z : GInf D.E s) :
      ‖typeKernel l s (u⁻¹ * z) * y (x * (u, 1) * (u⁻¹ * z, 1)) -
        typeKernel l s z * y (x * (z, 1))‖ ≤ (major (u⁻¹ * z) + major z) * (β / m) * S := by
    rw [show x * (u, 1) * (u⁻¹ * z, 1) = x * (z, 1) by simp [mul_assoc], ← sub_mul]
    exact norm_mul_le_of_le (norm_typeKernel_inv_mul_sub_le h_size h_gap hl hu z) (hS _)
  -- Write both values of `y` as convolutions with its kernel, and integrate.
  have conv_int (g : G D.E s) : Integrable fun z ↦ typeKernel l s z * y (g * (z, 1)) :=
    hy.isBoundedMeasurable.integrable_mul_comp cusp.integrable _
  have shift_int : Integrable fun z ↦ major (u⁻¹ * z) := major_int.comp_mul_left u⁻¹
  calc ‖y (x * (u, 1)) - y x‖
    _ = ‖∫ z, typeKernel l s (u⁻¹ * z) * y (x * (u, 1) * (u⁻¹ * z, 1)) -
        typeKernel l s z * y (x * (z, 1))‖ := by
      nth_rw 1 2 [← hy.realConv_eq cusp.integrable]
      rw [realConv, realConv, ← integral_mul_left_eq_self _ u⁻¹,
        ← integral_sub ((conv_int _).comp_mul_left _) (conv_int _)]
    _ ≤ ∫ z, (major (u⁻¹ * z) + major z) * (β / m) * S :=
      norm_integral_le_of_norm_le (((shift_int.add major_int).mul_const _).mul_const _)
        (.of_forall integrand_le)
    _ = 2 * (∫ z, major z) * (β / m) * S := by
      rw [integral_mul_const, integral_mul_const, integral_add shift_int major_int,
        integral_mul_left_eq_self major, two_mul]
    _ ≤ 2 * (m / (16 * β)) * (β / m) * S := by gcongr
    _ = S / 8 := by field
    _ ≤ S / 2 := by linarith

omit [Nonempty n] in
/-- Let `y` be a function on the group of `V` whose Petersson product with `x ↦ φ ((x ⊕ 1) ω)` is
zero for all forms `φ` on `Z = V ⊕ ⟨1⟩` of type `l'` and level `K`, where the parameters `l' w` have
large gaps for `2 A` and `8 (card n + 1)² < A`. Fix a real point `α` and put `c g = ∏ w, conj ((l'
w).dsCoeff ((α w)⁻¹ * g w * ω w))`, the translated coefficient for `l'`. Then the Poincaré series
over the rational points `γ` of `Z` of `c` times the indicator of `K` at the finite part
(`poincareKernel`), centred at `x ⊕ 1`, has zero period against `y` over the quotient of the group
of `V` by its rational points (`quotMeasure`). -/
lemma New.Exchange.poincare_period_translatedCoeff_eq_zero
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hA : 8 * (card n + 1) ^ 2 < A)
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    {ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : G D.E s → ℂ}
    {K : Subgroup (Gf D.E (n ⊕ Unit))} [IsLevel K]
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace D.E (1 : Unit → ℤˣ))).formRep (typeKernel l' (s ⊕ᵥ 1))) K,
      V.petersson y (fun x : G D.E s ↦ φ (G.sum (x, 1) * (ω, 1))) = 0)
    (x : G D.E s) (α : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    ∫ h : G D.E s, ∑' γ : (V.sum (signedSpace D.E (1 : Unit → ℤˣ))).Γ,
      poincareKernel (translatedCoeff l' α ω) K
        ((G.inlLine D.E s x)⁻¹ * γ * G.inlLine D.E s h) * y h ∂V.quotMeasure = 0 := by
  -- The Poincaré series is, up to the nonzero formal degrees, the conjugate of the value at
  -- `G.sum (h, 1) * (ω, 1)` of a form `Q` of type `l'` and level `K` on `Z`; the series converges
  -- to a form by the decay of the coefficient.
  let Z : Space D.E (n ⊕ Unit) (s ⊕ᵥ 1) := V.sum (signedSpace D.E 1)
  let term (γ : Z.Γ) (h : G D.E s) : ℂ :=
    poincareKernel (translatedCoeff l' α ω) K ((G.inlLine D.E s x)⁻¹ * γ.val * G.inlLine D.E s h)
  let deg : ℂ := ∏ w, (l' w).formalDegree
  have deg_ne : deg ≠ 0 := by simp [deg, prod_ne_zero_iff, (formalDegree_pos (h_gap' _)).ne']
  have h_order : 8 * card (n ⊕ Unit) ^ 2 < 2 * A := by grind [card_sum, card_unit]
  let centreInv : G D.E (s ⊕ᵥ 1) := (G.sum (x, 1) * (α, 1))⁻¹
  obtain ⟨Q, hQ⟩ : ∃ Q : levelSpace (Z.formRep (typeKernel l' (s ⊕ᵥ 1))) K,
      ∀ g : G D.E (s ⊕ᵥ 1), conj (Q.val g) = ∑' γ : Z.Γ,
        typeKernel l' (s ⊕ᵥ 1) (centreInv * γ * g).1 * Set.indicator K 1 (centreInv * γ * g).2 :=
    Z.exists_kernel_form h_order (isCuspKernel_typeKernel h_gap') centreInv K
  have conj_Q (h : G D.E s) :
      conj (Q.val (G.sum (h, 1) * (ω, 1))) = deg * ∑' γ : Z.Γ, term γ h := by
    rw [hQ, ← tsum_mul_left]
    congr! 2 with γ
    simp [term, deg, centreInv, poincareKernel, G.inlLine, translatedCoeff, typeKernel, dsKernel,
      prod_mul_distrib, mul_assoc]
  refine (mul_eq_zero_iff_left deg_ne).1 ?_
  calc deg * ∫ h : G D.E s, ∑' γ : Z.Γ, term γ h * y h ∂V.quotMeasure
    _ = V.petersson (fun h : G D.E s ↦ Q.val (G.sum (h, 1) * (ω, 1))) y := by
      simp_rw [petersson, conj_Q, tsum_mul_right, ← integral_const_mul, mul_assoc]
    _ = 0 := by rw [← conj_petersson, h_orth Q.val Q.prop, map_zero]

omit [Nonempty n] in
/-- Assume the size conditions `HasDeepLevelSizes D n A L N β m` and large gaps for `2 A` of the
parameters `l' w`. Let `y` be automorphic on `V`, of the deep level
`principalLevel n D.gridLevelGen`, and bounded by `S`. Let it also be orthogonal to
`x ↦ φ ((x ⊕ 1) ω)` for all forms `φ` on `V ⊕ ⟨1⟩` of type `l'` and deep level. For a real point
`α`, the translated coefficient `translatedCoeff l' α ω g` is
`∏ w, conj ((l' w).dsCoeff ((α w)⁻¹ * g w * ω w))`. Where
`m² ≤ m ^ (3 card n + 2) * (V.move x).firstMinimum`, its restriction along the block embedding
`inl s 1` is integrable. The convolution of this restriction with `y` at `x` is then at most
`10 S / m` times `sliceConst A α ω = ∏ w, (2 (‖α w‖ ‖ω w‖)²) ^ A * 16 ^ A * v`, with `v` the volume
of the unit ball around `1` in `U(s)`. -/
lemma New.Exchange.norm_realConv_translatedCoeff_le
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    {ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))} {y : G D.E s → ℂ} (hy : V.IsAutomorphic y)
    (hy_level : HasLevel y (principalLevel n D.gridLevelGen))
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace D.E (1 : Unit → ℤˣ))).formRep (typeKernel l' (s ⊕ᵥ 1)))
        (principalLevel (n ⊕ Unit) D.gridLevelGen),
      V.petersson y (fun x : G D.E s ↦ φ (G.sum (x, 1) * (ω, 1))) = 0)
    {S : ℝ} (hS : ∀ g : G D.E s, ‖y g‖ ≤ S) {x : G D.E s}
    (h_large : m ^ 2 ≤ m ^ (3 * card n + 2) * (V.move x).firstMinimum)
    (α : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    Integrable (fun r : GInf D.E s ↦ translatedCoeff l' α ω (inl s 1 ∘ r)) ∧
    ‖realConv (fun r : GInf D.E s ↦ translatedCoeff l' α ω (inl s 1 ∘ r)) y x‖ ≤
      sliceConst A α ω * S * (10 / m) := by
  -- The period of the Poincaré series of the coefficient against `y` is `0` by `h_orth`, so its
  -- identity term is as small as the error in `norm_poincare_period_sub_le`.
  have m_ge : 16 ≤ m := h_size.sixteen_le.trans h_size.beta_le_m
  let vol : ℝ := volume.real (principalLevel n D.gridLevelGen : Set (Gf D.E n))
  let slice (r : GInf D.E s) : ℂ := translatedCoeff l' α ω (inl s 1 ∘ r)
  have key : Integrable slice ∧
      ‖0 - vol • realConv slice y x‖ ≤ vol * sliceConst A α ω * S * (10 / m) := by
    rw [← poincare_period_translatedCoeff_eq_zero h_size.rank_sq_lt h_gap' h_orth x α]
    exact norm_poincare_period_sub_le hy hS Fact.out hy_level h_size.pow_le_norm_gridLevelGen
      h_size.dim_le
      h_size.rank_sq_lt h_gap' (by positivity) x h_large (h_size.places_le.trans h_size.beta_le_m)
      (by linarith) ω α
  -- The positive volume `vol` of the level cancels.
  simpa [slice, vol, measureReal_pos_of_isLevel, abs_of_pos, mul_assoc] using key

/-- Let the parameter `l` have large gaps for `4 * A` (`HasLargeGap`), let `16 ≤ β` and
`‖ω‖ ^ 2 ≤ β`. Then the norm of the kernel `dsKernel l r`, times
`(2 (‖inl s 1 r * ω‖ ‖ω‖)²) ^ A * 16 ^ A`, is at most
`l.formalDegree * (2 / ‖r‖) ^ (2 A) * (2 β) ^ (3 A)`. Here `inl s 1 r = diag(r, 1)`. -/
lemma New.Exchange.norm_dsKernel_mul_pow_le {l : HCParam s} (h_gap : l.HasLargeGap (4 * A))
    (hβ : 16 ≤ β) {ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hω : ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β) (r : USign s) :
    ‖dsKernel l r‖ *
      ((2 * (‖((inl s 1 r * ω : USign (s ⊕ᵥ 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ *
        ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) ^ 2) ^ A * 16 ^ A) ≤
      l.formalDegree * (2 / ‖(r : Matrix n n ℂ)‖) ^ (2 * A) * (2 * β) ^ (3 * A) := by
  set ρ : ℝ := ‖(r : Matrix n n ℂ)‖
  set σ : ℝ := ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖
  have ρ_pos : 0 < ρ := one_pos.trans_le (one_le_norm r)
  have hdeg : 0 < l.formalDegree := formalDegree_pos h_gap
  have kernel_le : ‖dsKernel l r‖ ≤ l.formalDegree * (2 / ρ) ^ (4 * A) := by
    grw [← norm_dsCoeff_le_pow h_gap le_add_self r]
    simp [dsKernel, abs_of_pos hdeg]
  have norm_le :
      ‖((inl s 1 r * ω : USign (s ⊕ᵥ 1)) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ≤ ρ * σ :=
    (norm_mul_le _ _).trans_eq (by simp [ρ, σ, one_le_norm])
  calc
    _ ≤ l.formalDegree * (2 / ρ) ^ (4 * A) * ((2 * (ρ * β) ^ 2) ^ A * β ^ A) := by
      grw [kernel_le, norm_le, mul_assoc ρ, ← sq, hω, hβ]
    _ = l.formalDegree * (2 / ρ) ^ (2 * A) * (2 * β) ^ (3 * A) := by
      simp only [pow_mul, mul_assoc, ← mul_pow]
      congr 2
      field

/-- Let the parameters `l w` have large gaps for `4 A`, so that their formal degrees are positive,
and let `ω` be a real point, with a component `ω w` in `U(s ⊕ᵥ 1)` at each infinite place `w`. Pair
the conjugate of the kernel `typeKernel l s`, divided by the value of the kernel at `1`, with the
restriction along `inl s 1 : r ↦ r ⊕ 1` of
`translatedCoeff l' ω ω g = ∏ w, conj ((l' w).dsCoeff ((ω w)⁻¹ * g w * ω w))`. This integral over
the real points is the product over `w` of the local pairings of the matrix coefficients. -/
lemma New.Exchange.integral_translatedCoeff_mul_eq_prod
    {l : NumberField.InfinitePlace D.E → HCParam s}
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))) :
    ∫ z : GInf D.E s,
        translatedCoeff l' ω ω (inl s 1 ∘ z) * (conj (typeKernel l s z) / typeKernel l s 1) =
      ∏ w : NumberField.InfinitePlace D.E, ∫ r : USign s, (l w).dsCoeff r *
        conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1))) := by
  rw [← integral_fintype_prod_volume_eq_prod]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  -- The formal degrees in `dsKernel` are positive and cancel in the quotient.
  simp [translatedCoeff, field, typeKernel, dsKernel, prod_mul_distrib, prod_eq_zero_iff, ne_of_gt,
    formalDegree_pos (h_gap _)]

omit [Nonempty n] in
/-- Right translation of the point by the real point `u` moves `u ⊕ 1` into the left argument of
the translated coefficient. -/
lemma New.Exchange.realConv_translatedCoeff_mul
    (l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ)))
    (α ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))) (y : G D.E s → ℂ) (x : G D.E s) (u : GInf D.E s) :
    realConv (fun r : GInf D.E s ↦ translatedCoeff l' α ω (inl s 1 ∘ r)) y (x * (u, 1)) =
      realConv (fun r : GInf D.E s ↦ translatedCoeff l' (inl s 1 ∘ u * α) ω (inl s 1 ∘ r)) y x := by
  rw [realConv, realConv, ← integral_mul_left_eq_self (fun z ↦ _ * y (x * (z, 1))) u]
  -- The products stay in the group, where `(inl u)⁻¹ * inl u` cancels.
  simp [translatedCoeff, mul_assoc, -Subgroup.coe_mul, -MulMemClass.coe_mul]

/-- Let `y` be a form on `V` of type `l` and of the deep level `D.gridLevelGen`, bounded by `S` and
orthogonal to `x ↦ φ ((x ⊕ 1) ω)` for all forms `φ` on `V ⊕ ⟨1⟩` of type `l'` and deep level. Assume
the size conditions for the deep level, large gaps of the parameters, bounded entries of `l`, that
`ω` is not large (`hω`) and that the local pairings of the coefficients for `l` and `l'` are bounded
from below (`h_pair`). Where the first minimum of `V.move x` is at least the threshold of the cusp
estimate, whose constant `cuspConst D.E n D.cyclotomicConductor` depends on the rank and on a number
in the different of `D.E`, we have `‖y x‖ ≤ S / 2`. -/
lemma New.Exchange.norm_le_half_of_le_firstMinimum {l : NumberField.InfinitePlace D.E → HCParam s}
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    {ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hω : ∀ w : NumberField.InfinitePlace D.E,
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β)
    (h_pair : ∀ w : NumberField.InfinitePlace D.E,
      volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1} ≤ β ^ N *
        ‖∫ r : USign s, (l w).dsCoeff r *
          conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1)))‖)
    {y : G D.E s → ℂ} (hy : V.IsForm (typeKernel l s) y)
    (hy_level : HasLevel y (principalLevel n D.gridLevelGen))
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace D.E (1 : Unit → ℤˣ))).formRep (typeKernel l' (s ⊕ᵥ 1)))
        (principalLevel (n ⊕ Unit) D.gridLevelGen),
      V.petersson y (fun x : G D.E s ↦ φ (G.sum (x, 1) * (ω, 1))) = 0)
    {S : ℝ} (hS : ∀ g : G D.E s, ‖y g‖ ≤ S) {x : G D.E s}
    (h_large : (m⁻¹ ^ 2 / (D.M * cuspConst D.E n D.cyclotomicConductor ^ 2)) ^ card n ≤
      (V.move x).firstMinimum) :
    ‖y x‖ ≤ S / 2 := by
  -- Average the small convolution of `norm_realConv_translatedCoeff_le` over the kernel of `y`.
  -- The result is `η * y x`, where `η` is the product of the local pairings of `h_pair`.
  set v : ℝ := volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1}
  have hβ₁₆ : 16 ≤ β := h_size.sixteen_le
  have m_ge : 16 ≤ m := hβ₁₆.trans h_size.beta_le_m
  have S_nonneg : 0 ≤ S := (norm_nonneg (y x)).trans (hS x)
  have v_pos : 0 < v := ENNReal.toReal_pos (measure_sublevel_ne_zero volume (by simp))
    (measure_ball_ne_top_of_isProperMap volume .monoidHom_id 1)
  have cusp : IsCuspKernel (4 * A) (typeKernel l s) := isCuspKernel_typeKernel h_gap
  obtain ⟨major_int, integral_major⟩ := integral_typeKernelMajorant_le h_size h_gap hl
  let ψ (α : GInf D.E (s ⊕ᵥ 1)) (r : GInf D.E s) : ℂ := translatedCoeff l' α ω (inl s 1 ∘ r)
  let growth (α : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))) (w : NumberField.InfinitePlace D.E) : ℝ :=
    (2 * (‖(α w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ *
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖) ^ 2) ^ A
  have conv_bound (α : GInf D.E (s ⊕ᵥ 1)) : Integrable (ψ α) ∧
      ‖realConv (ψ α) y x‖ ≤ (∏ w, growth α w * (16 ^ A * v)) * S * (10 / m) :=
    norm_realConv_translatedCoeff_le h_size h_gap' hy.toIsAutomorphic hy_level h_orth hS
      (h_size.sq_le_pow_mul_firstMinimum h_large) α
  -- Fubini, then the rank one formula `realConv_translate`.
  let η : ℂ := ∫ z, ψ ω z * (conj (typeKernel l s z) / typeKernel l s 1)
  have average : ∫ u, typeKernel l s u * realConv (ψ ω) y (x * (u, 1)) = η * y x := by
    rw [integral_mul_realConv hy.isBoundedMeasurable (conv_bound ω).1 cusp.integrable _]
    simp_rw [hy.realConv_translate cusp, ← mul_assoc, integral_mul_const, η]
  have η_ge : (v / β ^ N) ^ D.f ≤ ‖η‖ := by
    simp only [η, ψ, integral_translatedCoeff_mul_eq_prod h_gap, norm_prod]
    grw [← fun w ↦ (div_le_iff₀' (by bound)).2 (h_pair w)]
    simp [div_pow]
  have integrand_le (u : GInf D.E s) : ‖typeKernel l s u * realConv (ψ ω) y (x * (u, 1))‖ ≤
      typeKernelMajorant l A u * (((2 * β) ^ (3 * A) * v) ^ D.f * S * 10 / m) := by
    calc ‖typeKernel l s u * realConv (ψ ω) y (x * (u, 1))‖
      _ ≤ (∏ w, ‖dsKernel (l w) (u w)‖ * (growth (inl s 1 ∘ u * ω) w * 16 ^ A) * v) *
          (S * (10 / m)) := by
        grw [norm_mul, realConv_translatedCoeff_mul, (conv_bound (inl s 1 ∘ u * ω)).2]
        simp [typeKernel, prod_mul_distrib, mul_assoc]
      _ ≤ (∏ w, (l w).formalDegree * (2 / ‖(u w : Matrix n n ℂ)‖) ^ (2 * A) *
          (2 * β) ^ (3 * A) * v) * (S * (10 / m)) := by
        gcongr (∏ w, ?_ * _) * _ with w
        exact norm_dsKernel_mul_pow_le (h_gap w) hβ₁₆ (hω w) (u w)
      _ = typeKernelMajorant l A u * (((2 * β) ^ (3 * A) * v) ^ D.f * S * 10 / m) := by
        simp only [typeKernelMajorant, prod_mul_distrib, prod_const, card_univ]
        ring
  -- Integrate: the constants of `η_ge`, `integrand_le` and `integral_major` cancel.
  have average_le : (v / β ^ N) ^ D.f * ‖y x‖ ≤
      m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f *
        (((2 * β) ^ (3 * A) * v) ^ D.f * S * 10 / m) := by
    grw [η_ge, ← norm_mul, ← average, ← integral_major, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (major_int.mul_const _) (.of_forall integrand_le)
  have norm_le : ‖y x‖ * 16 * β ≤ S * 10 := by simpa [field, mul_pow, div_pow] using average_le
  grw [← hβ₁₆] at norm_le
  linarith

/-- The vanishing criterion at a real point `ω` of `GInf D.E (s ⊕ᵥ 1)`. Assume the following. First,
the size conditions `HasDeepLevelSizes D n A L N β m`. Second, large gaps of the parameters: entries
of `l w / 2` with different signs differ by at least `500 n³ + 4 A`, and likewise for `l'` with
`n + 1` and `2 A`. Third, entries of `l` bounded by `L`. Fourth, `ω` is not large (`hω`). Fifth, at
each infinite place the coefficient for `l` pairs nontrivially with the restriction of the
coefficient for `l'` conjugated by `ω`, with the explicit lower bound `h_pair`. Then a form `y` on
`V` of type `l` and level `D.chosenLevel` vanishes if it is orthogonal to `x ↦ φ ((x ⊕ 1) ω)` for
every form `φ` on `V ⊕ ⟨1⟩` of type `l'` and of the deep level
`principalLevel (n ⊕ Unit) D.gridLevelGen`. -/
theorem New.Exchange.eq_zero_of_petersson_translate_eq_zero
    {l : NumberField.InfinitePlace D.E → HCParam s}
    {l' : NumberField.InfinitePlace D.E → HCParam (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    {ω : GInf D.E (s ⊕ᵥ (1 : Unit → ℤˣ))}
    (hω : ∀ w : NumberField.InfinitePlace D.E,
      ‖(ω w : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β)
    (h_pair : ∀ w : NumberField.InfinitePlace D.E,
      volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1} ≤ β ^ N *
        ‖∫ r : USign s, (l w).dsCoeff r *
          conj ((l' w).dsCoeff ((ω w)⁻¹ * inl s 1 r * ω w : USign (s ⊕ᵥ 1)))‖)
    {y : G D.E s → ℂ} (hy : V.IsForm (typeKernel l s) y) (hy_level : HasLevel y D.chosenLevel)
    (h_orth : ∀ φ ∈ levelSpace
        ((V.sum (signedSpace D.E (1 : Unit → ℤˣ))).formRep (typeKernel l' (s ⊕ᵥ 1)))
        (principalLevel (n ⊕ Unit) D.gridLevelGen),
      V.petersson y (fun x : G D.E s ↦ φ (G.sum (x, 1) * (ω, 1))) = 0) :
    y = 0 := by
  -- By `le_of_halving` it is enough to halve every bound `S` of `‖y‖`.
  -- Where `(V.move x).firstMinimum` is large this follows from the orthogonality, by unfolding a
  -- Poincaré series; where it is small, from cuspidality and the fact that `y` varies slowly.
  have level (a : NumberField.RingOfIntegers D.E) (ha : D.piM ∣ a) :
      HasLevel y (principalLevel n a) :=
    fun k hk ↦ hy_level k (D.principalLevel_le_chosenLevel ha hk)
  have half (S : ℝ) (hS : ∀ g : G D.E s, ‖y g‖ ≤ S) (x : G D.E s) : ‖y x‖ ≤ S / 2 := by
    obtain h_large | h_small := le_or_gt
      ((m⁻¹ ^ 2 / (D.M * cuspConst D.E n D.cyclotomicConductor ^ 2)) ^ card n)
      (V.move x).firstMinimum
    · exact norm_le_half_of_le_firstMinimum h_size h_gap h_gap' hl hω h_pair hy
        (level D.gridLevelGen D.piM_dvd_gridLevelGen) h_orth hS h_large
    · exact norm_le_half_of_firstMinimum_lt h_size h_gap hl hy
        (level D.M (Dvd.intro _ D.piM_mul_star)) hS h_small
  obtain ⟨C, hC⟩ := hy.bounded
  exact funext fun x ↦
    norm_le_zero_iff.1 (le_of_halving hC le_rfl (fun S _ hS x ↦ .inl (half S hS x)) x)

variable (n A β) in
/-- Let `l` be the parameters of the forms on `V` and `l'` those of the forms on `V ⊕ ⟨1⟩`, whose
signs `t` are `s ⊕ᵥ 1`. Assume large gaps for `4 A` of `l w` and for `2 A` of `l' w`, `|l w i| ≤ L`,
the size conditions of `HasDeepLevelSizes`, and that at each infinite place some point `ω` with
`‖ω‖ ^ 2 ≤ β` makes the pairing for `l` and `l'` not small (`h_place`). Then there is a real point
`g` such that a form `y` on `V` of type `l` and level `D.chosenLevel` vanishes if it is orthogonal
to `x ↦ φ ((x ⊕ 1) g)` for all forms `φ` on `V ⊕ ⟨1⟩` of type `l'` and of the deep level
`D.gridLevelGen`. -/
lemma New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero_oai {t : n ⊕ Unit → ℤˣ}
    {l : NumberField.InfinitePlace D.E → HCParam s}
    {l' : NumberField.InfinitePlace D.E → HCParam t} {h_signs : s ⊕ᵥ 1 = t}
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (h_gap' : ∀ w : NumberField.InfinitePlace D.E, (l' w).HasLargeGap (2 * A))
    (h_entry : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    (h_rank : 8 * (card n + 1) ^ 2 < A) (h_exponent : N < A)
    (h_dim : 2 * D.f * (card n + 1) + 2 ≤ A)
    (h_cusp : D.M * cuspConst D.E n D.cyclotomicConductor ^ 2 ≤ β)
    (h_rank_pow : 2000 * (card n + L + 1) ^ 6 ≤ β) (h_places : D.f ≤ β)
    (h_pow_le : β ^ (20 * A * (D.f + 1)) ≤ m)
    (h_level : ∀ w : NumberField.InfinitePlace D.E,
      m ^ (3 * card n + 2) ≤ ‖Φ w D.gridLevelGen.val‖)
    (h_place : ∀ w : NumberField.InfinitePlace D.E, ∃ ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ)),
      ‖(ω : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ)‖ ^ 2 ≤ β ∧
      volume.real {r : USign s | ‖(r : Matrix n n ℂ) - 1‖ ≤ 1} ≤ β ^ N *
        ‖∫ r : USign s, (l w).dsCoeff r *
          conj ((toHCParam (s ⊕ᵥ 1) (l' w)).dsCoeff
            (ω⁻¹ * inl s 1 r * ω : USign (s ⊕ᵥ (1 : Unit → ℤˣ))))‖) :
    ∃ g : GInf D.E t, ∀ y ∈ levelSpace (V.formRep (typeKernel l s)) D.chosenLevel,
      (∀ φ ∈ levelSpace
          (((V.sum (signedSpace D.E 1)).reindex (.refl (n ⊕ Unit)) h_signs).formRep
            (typeKernel l' t))
          (principalLevel (n ⊕ Unit) D.gridLevelGen),
        V.petersson y
          (fun x : G D.E s ↦ φ (G.reindex (.refl (n ⊕ Unit)) h_signs (.sum (x, 1)) * (g, 1))) = 0) →
      y.val = 0 := by
  subst h_signs
  choose ω hω_norm h_pair using h_place
  exact ⟨ω, fun y hy_level h_orth ↦ eq_zero_of_petersson_translate_eq_zero
    ⟨h_rank, h_exponent, h_dim, h_cusp, h_rank_pow, h_places, h_pow_le, h_level⟩ h_gap h_gap'
    h_entry hω_norm h_pair y.prop (mem_levelSpace_formRep_iff.1 hy_level) h_orth⟩

end DeepLevelTest

/-! ## Forms of level `J_M` on Y₀ -/
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero_oai := @GRHReadable.New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero_oai
