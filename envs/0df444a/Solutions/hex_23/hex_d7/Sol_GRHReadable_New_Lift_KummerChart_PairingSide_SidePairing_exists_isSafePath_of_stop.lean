-- Prove2me | solution 1 for GRHReadable.New.Lift.KummerChart.PairingSide.SidePairing.exists_isSafePath_of_stop
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:49:42.761545+00:00
-- url     : https://prove2.me/submissions/d4f196e7-a33c-4d09-8343-c8a9c431e2dc

import Mathlib
import Definitions.hex_f3.hex_80.Def_GRHReadableT143
import Theorems.hex_eb.hex_ff.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_SidePairing_isSafeMoveFst_of_orders
import Theorems.hex_ee.hex_34.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_SidePairing_isSafeMoveSnd_of_killsCokernel
import Theorems.hex_ff.hex_30.Thm_GRHReadable_New_Lift_KummerChart_PairingSide_pointsOver_nonempty_of_killsCokernel

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.KummerChartDeRham
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kummer charts: the different, the primes φ^a E of A_inf and their images in B_dR

Fix a Kummer chart `k` (`New.Lift.KummerChart`) with ring `S ⊆ A_inf` and distinguished element `E`.
The file studies the elements p_a = φ^a E and δ = zτ of A_inf and bounds the different of the chart.

## Main definitions and results

* `New.Lift.KummerChart.exists_derivative_dvd_p_pow`: a bound for the different.
* `New.Lift.phiInvToBdR`: the map `r ↦ φ^{-a} r` from `A_inf` to `B_dR`.
* `New.Lift.KummerChart.phiInvToBdR_mem_hodgeFil_one_iff`,
  `New.Lift.KummerChart.phiInvToBdR_frobE_zpow_mem_hodgeFil`: it sends `r` to an element of positive
  order exactly when `φ^a E` divides `r`, and the `m`-th power of the image of `φ^a E` has order at
  least `m`.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` in which values are taken.
* `New.Lift.KummerChart.sum_phiInvToBdR_map_mul_mem_of_mem_valueField`: `S`-linear maps `A_inf → S`
  preserve linear relations over `𝒦_a`.
* `New.Lift.KummerChart.smul_sub_mem_hodgeFil_of_valueField`: if `φ^a E` divides `gs − s` for all
  `s` in `S`, then `g` fixes the elements of `𝒦_a` of order at least `0` modulo `t`; more generally,
  the same holds for the sums `∑ l, t l s` and `∑ l, t l x`, with the `t l` in the Galois monoid.

Notions from other files:
* `New.Period.Ainf`: the ring A_inf of p-typical Witt vectors over the tilt O^♭ of the ring O_C of
  integers of C_p.
* `New.Period.tau`, `New.Period.xi`: τ = [ε^(1/p)] − 1, with φ τ = μ = [ε] − 1, and ξ = μ/τ.
* `New.Lift.FrobGroup`: the group ℤ × Γ, acting on A_inf by (n, g) ↦ φ^n j(g).
* `New.Lift.Chart.S`, `New.Lift.Chart.bicommutant`: for a chart, the Λ-subalgebra S of A_inf that is
  the image of the chart's map Λ[[X]] → A_inf, with `k.coord₀ : A_inf → S` an S-linear retraction of
  A_inf onto S, and the subalgebra S_B of B^+, the closure of S[E/p] with p inverted.
* `New.Period.hodgeFil`: the step Fil^n = t^n B_dR^+ of the filtration of B_dR, for n in ℤ.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Lift.FrobGroup _root_.ValuationRing _root_.NeZero

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] (a : ℕ)

/-! ### The primes p_a = φ^a E and the element δ = zτ -/

variable {a : ℕ} {b : ℕ} (g : k.galMonoid)

/-- For any action of ℤ × Γ on a type X, an element g of the Galois monoid of the chart commutes
with φ^a. -/
lemma smul_phi_pow_comm {X : Type*} [MulAction (FrobGroup Γ) X] (x : X) :
    g • φ ^ a • x = φ ^ a • g • x := by
  -- the second component of `φ` is `1`, and the first factor `ℤ` is commutative
  have h_comm : Commute (g : FrobGroup Γ) (φ ^ a) :=
    (Commute.prod (.all _ _) (.one_right _)).pow_right a
  simp only [Submonoid.smul_def, smul_smul, h_comm.eq]

lemma zTau_dvd_phi_pow_smul (a : ℕ) : k.zTau ∣ φ ^ a • k.zTau := by
  simp [k.z_eq_teichmuller, phi_pow_smul, mul_dvd_mul, tau, sub_one_dvd_pow_sub_one, zTau,
    NeZero.ne]

lemma not_frobE_dvd_zTau (a : ℕ) : ¬(k.frobE a : Ainf) ∣ k.zTau := by
  -- `zTau` divides `φ ^ a • zTau`, and `φ ^ a • E` does not divide the latter.
  intro h
  simpa [zTau, frobE_dvd_iff, Chart.theta_z_ne_zero] using h.trans (zTau_dvd_phi_pow_smul a)

/-! ### The action of Γ' on the chart -/

end New.Lift.KummerChart

/-! ## The fields 𝒦_a in B_dR and linearity of coordinate maps over them -/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.Algebra _root_.IntermediateField _root_.IntermediateField.algebraAdjoinAdjoin _root_.GRHReadable.New.Period.BdRPlus _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.GRHReadable.Finset _root_.Finset

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  (a : ℕ) {n : ℤ} {x y : BdR} {r : Ainf}

variable {a}

namespace KummerChart

variable (g : k.galMonoid)

/-- An element g of the Galois monoid commutes with the map `r ↦ φ^{-a} r` from A_inf to
BdR. -/
@[simp] lemma smul_phiInvToBdR : g • phiInvToBdR a r = phiInvToBdR a (g • r) := by
  simp [phiInvToBdR, eq_inv_smul_iff, ← smul_phi_pow_comm]

end KummerChart

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Modules
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kisin modules of Kummer charts: lattices with jump sets, letter projectors, invariant forms

For a Kummer chart `k : New.Lift.KummerChart Γ` there is a ring S ⊂ A_inf, the image of Λ⟦X⟧ with
Λ = W(𝔽_{p^f}), and a subgroup Γ' of Γ. Kisin modules are defined inside `L.Ambient = W(C^♭) ⊗ L`
for a lattice L with prescribed jump sets. The objects are functorial in L and compatible with
Frobenius and with Γ'. They split according to the letters `i ∈ 𝔽_{p^f}ˣ`, on which the root of
unity ζ of the coefficients acts as the Teichmüller lift `ω i = letterTeich i`.

## Main definitions and results

* `New.Lift.KummerChart.Letter`: the letters, the units i of 𝔽_{p^f}. For coefficients O with
  ζ^(p^f − 1) = 1 (`New.Lift.KummerChart.Coeffs`), the letter i cuts out the part
  `New.Lift.KummerChart.JumpLattice.letterPart` where ζ = [i].
* `New.Lift.KummerChart.JumpLattice`: a lattice L, crystalline over Γ', with a finite set
  `jumpSet i` of integers for each letter that holds its jumps at the embeddings above i.
* `New.Lift.KummerChart.JumpLattice.forms`: forms, A_inf-linear maps to B_dR that are Γ'-equivariant
  on 1 ⊗ L.
* `New.Lift.KummerChart.JumpLattice.kisinAinf`, `New.Lift.KummerChart.JumpLattice.kisinModule`,
  `New.Lift.KummerChart.JumpLattice.kisinLoc`: an A_inf-module cut out by forms, the Kisin module N,
  and N with all φ^a E inverted.
* `New.Lift.KummerChart.JumpLattice.mem_letterPart_iff_letterProj`,
  `New.Lift.KummerChart.JumpLattice.sum_letterProj`: `e i = letterProj i` projects onto the letter
  `i`, and the `e i` sum to the identity.
* `New.Lift.KummerChart.JumpLattice.exists_span_formsOfType_mod_pred`: the functionals of type `u`
  at `i`, modulo those of type `u - 1`, are spanned over Q̄_p by at most `L.jumpMultiplicity i u` of
  them.
* `New.Lift.KummerChart.JumpLattice.formsOfType_subset_pred_of_notMem`: if `n ∉ L.jumpSet i`, the
  functionals of type `n` at `i` are of type `n - 1`.

Notions from other files:
* `New.Lift.KummerChart`: a chart Λ⟦X⟧ → A_inf (ring `S`, element `E` generating ker θ,
  `frobE a` = φ^a(E)) together with a subgroup Γ' of Γ whose fixed field it belongs to.
* `New.Lift.GalLattice`: a finite free O-module with an O-linear representation of Γ.
* `New.Period.WittCFlat`: the ring W(C^♭) of p-typical Witt vectors over the fraction field C^♭ of
  the tilt O^♭ of the ring of integers of C_p.
* `New.Period.overZp`: a representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.jump`: the multiplicity of a Hodge–Tate jump u of a representation at an embedding γ
  of the coefficients into ℂ_p.

## Relation to the literature

Known result: Hodge–Tate weights of Kisin modules. This is the analogue, for the Kisin module of one
Kummer chart inside A_inf, of the statements on Wach modules in the literature. This file proves
only the bounds on the weights, not that the Galois action is trivial modulo the variable. It holds
per unramified embedding of the coefficients, and it gives only upper bounds by the multiplicity of
each jump.
Source: L. Berger, Limites de représentations cristallines, Compositio Math. 140 (2004), 1473–1498,
§III; N. Wach, Représentations p-adiques potentiellement cristallines, Bull. SMF 124 (1996),
375–400.

See also `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

/-!
## Letters, lattices with jump sets, forms and Kisin modules

* `New.Lift.saturateBy`: the saturation of a submodule P by a submonoid M, the x with mx in P for
  some m in M.
* `New.Lift.KummerChart.Letter`, `New.Lift.KummerChart.Coeffs`,
  `New.Lift.KummerChart.JumpLattice`: the letters, rings of coefficients with a root ζ, and
  lattices with jump sets.
* `New.Lift.KummerChart.JumpLattice.letterOp`, `letterPart`, `letterProj`: the operator ω(i)⁻¹ζ,
  the part at the letter i, and the projector onto it.

Conventions: `New.Lift.FrobGroup Γ` = ℤ × Γ acts on W(C^♭) ⊗ L, with φ the Frobenius;
`DiagTensor.mk 1 t` is 1 ⊗ t; `hodgeFil n` is tⁿB_dR^+; E is an element of S, a generator of ker θ,
and `k.frobE a` is φ^a E.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.Fintype _root_.Algebra

/-! ### Saturation of a submodule -/

namespace KummerChart

/-! ### Letters, coefficients and lattices with jump sets -/

end KummerChart

end New.Lift

/-!
## Letter projectors, functoriality, and forms of a given type

A functional is an `A_inf`-linear map `L.Ambient → B_dR`. It is invariant (`forms`) if it is
`Γ'`-equivariant on `1 ⊗ L`. It is of type `u` at `i` (`formsOfType`) if moreover it maps
`letterProj i (1 ⊗ L)` into `t ^ (-u) B_dR⁺`.
-/

namespace New.Lift.KummerChart.JumpLattice

open _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L L' : JumpLattice O} {l a b : ℕ} {i i' : Letter} {n : ℤ}
  {x : L.Ambient} (g : k.galMonoid) (F : L.Hom L') (m : FrobGroup Γ) {μ : L.Functional}

/-! ### The projectors to the letters -/

/-- If `m` in ℤ × Γ sends ω(i)⁻¹ to ω(i')⁻¹, it carries the projector to the letter i into the
projector to the letter i'. -/
lemma smul_letterProj {m : FrobGroup Γ}
    (h_teich : m • (k.letterTeich i⁻¹).val = k.letterTeich i'⁻¹) (x : L.Ambient) :
    m • L.letterProj i x = L.letterProj i' (m • x) := by
  induction x using DiagTensor.induction with
  | h_mk a t => simp [letterProj, smul_comm m, smul_sum, smul_eq_val_smul, h_teich,
    frobGroup_smul_smul]
  | h_add x y hx hy => simp [hx, hy]

/-- An element `g` of the Galois monoid of the chart commutes with the projector to each letter. -/
lemma gal_smul_letterProj (x : L.Ambient) :
    g.val • L.letterProj i x = L.letterProj i (g.val • x) := by
  -- `g` comes from `Γ'`, which fixes the Teichmüller lift `letterTeich i⁻¹`
  obtain ⟨γ, hγ⟩ := g.property
  refine smul_letterProj ?_ x
  rw [← hγ]
  exact (fixes γ).1 _

/-- φ^l sends ω(i)⁻¹ to ω(j)⁻¹, where j is the image of i under the l-th power of i ↦ i^p. -/
lemma phi_pow_smul_letterTeich :
    φ ^ l • (k.letterTeich i⁻¹).val = k.letterTeich ((k.letterFrob ^ l) i)⁻¹ := by
  -- `φ ^ l` raises the Teichmüller lift `letterTeich i⁻¹` to the power `p ^ l`, as `letterFrob ^ l`
  -- does with `i`. We use `erw`, as `frobEnd` is `x ↦ x ^ p` only up to unfolding.
  erw [phi_pow_smul, k.letterFrob.coe_pow, pow_iterate, map_pow, k.S.coe_pow, Subtype.coe_mk,
    map_teichmuller]
  simp

/-- The projector to the letter i takes values in the part at the letter i. -/
lemma letterProj_mem_letterPart : L.letterProj i x ∈ letterPart i := by
  -- Let `q` be the order of `k.Letter`. The geometric sum gives
  -- `(letterOp i - 1) * ∑ n < q, letterOp i ^ n = letterOp i ^ q - 1`, and `letterOp i ^ q = 1`
  -- because `ζ ^ q = 1` and `i⁻¹ ^ q = 1`.
  have hζ : O.ζ.val ^ Fintype.card k.Letter = 1 := by simpa using O.ζ.property
  have h_order (y : L.Ambient) : (L.letterOp i ^ Fintype.card k.Letter) y = y := by
    induction y using DiagTensor.induction with
    | h_mk a t => simp [← map_pow, hζ, map_one]
    | h_add y z hy hz => rw [map_add, hy, hz]
  change ((L.letterOp i - 1) * L.letterProj i) x = 0
  simp [letterProj, mul_geom_sum, h_order]

/-- x lies in the part at the letter i exactly when the projector to i fixes it. -/
lemma mem_letterPart_iff_letterProj : x ∈ letterPart i ↔ L.letterProj i x = x := by
  constructor
  · -- if `letterOp i` fixes `x`, so do its powers, and `letterProj i` is their average
    intro hx
    simp_all [letterProj, End.pow_apply, letterPart, Function.iterate_fixed, sub_eq_zero,
      invOf_smul_eq_iff, Nat.cast_smul_eq_nsmul]
  · intro h_fixed
    simpa [h_fixed] using (letterProj_mem_letterPart : L.letterProj i x ∈ letterPart i)

/-- `φ ^ a • x` lies in the part at the letter i exactly when x lies in the part at `i.stepBack a`,
the letter whose `p ^ a`-th power is i. -/
lemma phi_pow_smul_mem_letterPart_iff :
    φ ^ a • x ∈ letterPart i ↔ x ∈ letterPart (i.stepBack a) := by
  have h_comm (y : L.Ambient) :
      φ ^ a • L.letterProj (i.stepBack a) y = L.letterProj i (φ ^ a • y) := by
    simpa using smul_letterProj (phi_pow_smul_letterTeich (l := a) (i := i.stepBack a)) y
  simp [mem_letterPart_iff_letterProj, ← h_comm, smul_left_cancel_iff]

/-! ### Small facts on the Kisin module and the constants -/

/-! ### Invariant functionals and their conjugates -/

/-! ### The letters decompose the module -/

/-! ### Functionals of given type and Hodge–Tate jumps -/

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.ExponentLattices
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lattices with prescribed orders, depth steps and the depth lemma

This file studies lattices with prescribed orders in W(C^♭) ⊗ L, for a lattice datum L over a
Kummer chart k with ring S = Λ⟦z⟧ ⊆ A_inf, coordinate z, p_a = φ^a(E), δ = zτ and Galois group Γ'.
Here τ = `tau` is the element [ε^{1/p}] − 1 of A_inf, `valueAt a μ` is μ ∘ φ^{−a} with values in
B_dR, and `hodgeFil n` is tⁿB_dR^+. `L.withOrders i c` consists of the x in the A_inf-span
`L.kisinLocAinf` at the letter i with `valueAt a μ x ∈ hodgeFil (c a u)` for all a, all u in
`L.jumpSet (i.stepBack a)` and all forms μ of type u at the letter `i.stepBack a`; such x are said
to have orders c at i. An element x of the Kisin module `L.kisinLoc` (all φ^a E inverted) has
depth n at p_a for a form μ if `valueAt a μ x` is a constant modulo `hodgeFil n`. Such an x at the
letter i has depth o a u at p_a for all a, all u in `L.jumpSet (i.stepBack a)` and all forms of
type u at `i.stepBack a` if and only if gx − x has orders o at i for every g in Γ'
(`New.Lift.KummerChart.JumpLattice.mem_invariantsMod_withOrders_iff`). The depth lemma gives an
operator p^c + υ ∑ (t_l − 1)/δ, with t_l in Γ', that sends elements of depth n to elements whose
value is a constant modulo `hodgeFil (n + 1)`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.withOrders`: the elements with orders at least c(a, u) at p_a
  on the jumps u.
* `New.Lift.KummerChart.JumpLattice.valueAt_mem_of_hodgeFil_le`: the gap rule, bounds for forms
  whose type need not be a jump.
* `New.Lift.KummerChart.JumpLattice.invariantsMod`: the x with gx − x in Q for all g in Γ'.
* `New.Lift.KummerChart.JumpLattice.mem_withOrders_improvedOrders`: an element with orders lo
  that is invariant modulo the elements with orders hi has the orders
  `New.Lift.KummerChart.JumpLattice.improvedOrders lo hi`.
* `New.Lift.KummerChart.JumpLattice.exists_valueAt_sub_mem_hodgeFil_succ`: the depth lemma, with c =
  `k.cost a n`.

Notions from other files:
* `New.Lift.KummerChart.galMonoid`: the group Γ' as a submonoid of `FrobGroup Γ` = ℤ × Γ, whose
  first factor is generated by the Frobenius `φ`.
* `New.Lift.thetaPhiInv`: the ring map θ ∘ φ^{−a} from A_inf to O_C, with kernel generated by p_a.
* `New.Lift.KummerChart.JumpLattice.kisinLocAinf`, `New.Lift.KummerChart.JumpLattice.kisinLoc`: the
  A_inf-module A_inf·𝒩 and the S-module 𝒩 in `L.Ambient` = W(C^♭) ⊗ L, where 𝒩 is the Kisin module
  with all p_a inverted (`New.Lift.KummerChart.JumpLattice.span_kisinLoc` shows that the first,
  defined as a saturation, is the span of the second).
* `New.Lift.KummerChart.JumpLattice.formsOfType`: the A_inf-linear maps `L.Ambient → B_dR` that are
  Γ'-equivariant on 1 ⊗ L and send its projection to the letter i into t^{−u}B_dR^+.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` generated over
  `localFieldOf k.subgroup` by the images of `S_B = k.bicommutant ⊆ B⁺` and of `φ^{-a} S`.
* `New.Lift.KummerChart.Letter`: the units of the field with p^f elements. The letter `i.stepBack a`
  is the one whose p^a-th power is i, `L.letterPart i` is the part of `L.Ambient` on which the root
  of unity ζ of the coefficient ring acts as the Teichmüller lift of i, and `L.jumpSet i` is a
  finite set of integers, called the jumps at i, that contains the Hodge–Tate jumps of L above i.

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` for related work. See
`Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

section ExponentLattices

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.MulAction _root_.Pointwise _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.NeZero _root_.MulSemiringAction _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Algebra _root_.LinearMap

variable {p : ℕ} [P : ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  {O : Coeffs} {L : JumpLattice O} (a : ℕ) (i : Letter) (c : ℕ → ℤ → ℤ) {l : ℕ} {n u : ℤ}

/-! ### Steps in the Galois group of the chart and their costs -/

namespace JumpLattice

/-! ### Lattices with given orders -/

variable {a i c} {L' : JumpLattice O} {c' : ℕ → ℤ → ℤ} {μ : L.Functional} {x : L.Ambient}
  {g : k.galMonoid}

/-- `x` has orders `c` at the letter `i` if and only if it lies in `L.kisinLocAinf` and in the
part at `i`, and `L.valueAt a μ x` lies in `hodgeFil (c a u)` for all `a`, all jumps `u` at the
letter `i.stepBack a` and all forms `μ` of type `u` at that letter. -/
lemma mem_withOrders_iff :
    x ∈ L.withOrders i c ↔
      x ∈ L.kisinLocAinf ∧ x ∈ L.letterPart i ∧ ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a),
        ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c a u) :=
  and_assoc

/-- To raise orders it is enough to check the values where they go up. Let L be a lattice with
Galois action over the Kummer chart, and let i be a letter. Let x in `L.Ambient` = W(C^♭) ⊗ L have
orders c at i. This means three things. First, x lies in `L.kisinLocAinf`, the A_inf-span of the
Kisin module with all φ^a E inverted. Second, x lies in the part at i. Third,
`valueAt a μ x` = μ(φ^{−a}x) lies in t^{c(a,u)}B_dR^+ for all a, all jumps u at the letter
j = `i.stepBack a` and all forms μ of type u at j. Suppose μ(φ^{−a}x) lies in t^{c'(a,u)}B_dR^+ for
all such a, u and μ with c(a, u) < c'(a, u). Then x has orders c' at i. -/
lemma mem_withOrders_of_mem_hodgeFil {i : Letter} {c c' : ℕ → ℤ → ℤ} {x : L.Ambient}
    (hx : x ∈ L.withOrders i c)
    (h_raise : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c a u < c' a u →
      ∀ μ ∈ L.formsOfType (i.stepBack a) u, L.valueAt a μ x ∈ hodgeFil (c' a u)) :
    x ∈ L.withOrders i c' := by
  obtain ⟨h_span, h_letter, h_exp⟩ := mem_withOrders_iff.1 hx
  refine mem_withOrders_iff.2 ⟨h_span, h_letter, fun a u hu μ hμ ↦ ?_⟩
  obtain h_lt | h_ge := lt_or_ge (c a u) (c' a u)
  exacts [h_raise a u hu h_lt μ hμ, hodgeFil_anti h_ge (h_exp a u hu μ hμ)]

/-- An element with orders `c` also has all smaller orders `c'`; only the values at the
jumps are compared. -/
lemma mem_withOrders_of_le {i : Letter} {c c' : ℕ → ℤ → ℤ} {x : L.Ambient}
    (hx : x ∈ L.withOrders i c)
    (h_le : ∀ a : ℕ, ∀ u ∈ L.jumpSet (i.stepBack a), c' a u ≤ c a u) : x ∈ L.withOrders i c' :=
  mem_withOrders_of_mem_hodgeFil hx fun a u hu h_lt ↦ absurd h_lt (h_le a u hu).not_gt

/-- Saturation: let r in A_inf be divisible by no φ^a E, and let x lie in `L.kisinLocAinf`, the
A_inf-span of the Kisin module with all φ^a E inverted. If rx has orders c at the letter i, then
so does x. -/
lemma mem_withOrders_of_smul {r : Ainf} (hr : ∀ a : ℕ, ¬(k.frobE a).val ∣ r)
    (hx : x ∈ L.kisinLocAinf) (hrx : r • x ∈ L.withOrders i c) :
    x ∈ L.withOrders i c := by
  obtain ⟨-, h_letter, h_exp⟩ := mem_withOrders_iff.1 hrx
  refine mem_withOrders_iff.2 ⟨hx, ?_, fun a u hu μ hμ ↦ ?_⟩
  · simpa [mem_letterPart_iff_letterProj, show r ≠ 0 from fun h ↦ hr 0 (by simp [h])]
      using h_letter
  · have h_mul : phiInvToBdR a r * L.valueAt a μ x ∈ hodgeFil (c a u) := by
      simpa using h_exp a u hu μ hμ
    rwa [← mul_mem_hodgeFil_iff_of_not_frobE_dvd (hr a) 1, zpow_one]

/-! ### Divisibility of `g x - x` by `zTau` -/


/-! ### Frobenius, values and retractions -/

/-- The map `E ^ h • φ` preserves the Kisin module `L.kisinModule`. Here `h = L.jumpBound` is the
least natural number with all Hodge–Tate jumps of `L` over `Γ'` in `[-h, h]`, and `k.frobEUnit 0` is
`E` as a unit of `W(C^♭)`. This is a part of `frame_theorem`. -/
lemma frobEUnit_pow_smul_phi_smul_mem_kisinModule {x : L.Ambient} (hx : x ∈ L.kisinModule) :
    k.frobEUnit 0 ^ L.jumpBound • φ • x ∈ L.kisinModule :=
  L.frame_theorem.frobEUnit_pow_smul_phi_smul_mem_kisinModule x hx

/-- Frobenius φ maps `L.kisinLoc`, the Kisin module of L with all φ^a E inverted, into itself. -/
lemma phi_smul_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc) : φ • x ∈ L.kisinLoc := by
  refine kisinLoc_induction (C := fun y ↦ φ • y ∈ L.kisinLoc) hx (fun y hy ↦ ?_) fun a y _ ih ↦ ?_
  · rw [← frobEUnit_zpow_smul_mem_kisinLoc_iff (a := 0) (n := L.jumpBound), zpow_natCast]
    exact kisinModule_le_kisinLoc (frobEUnit_pow_smul_phi_smul_mem_kisinModule hy)
  · -- `φ (p_a • y) = p_(a+1) • φ y`, and `p_(a+1)` can be cancelled
    rw [← frobEUnit_zpow_smul_mem_kisinLoc_iff (a := a + 1) (n := 1)]
    simpa [val_frobE, pow_succ', mul_smul, frobGroup_smul_smul] using ih

/-- Every power φ^l of Frobenius maps `L.kisinLoc`, the Kisin module of L with all φ^a E inverted,
into itself. -/
lemma phi_pow_smul_mem_kisinLoc {x : L.Ambient} (hx : x ∈ L.kisinLoc) : φ ^ l • x ∈ L.kisinLoc := by
  induction l with
  | zero => simpa using hx
  | succ l ih => simpa only [pow_succ', mul_smul] using phi_smul_mem_kisinLoc ih

/-! ### The gap rule and depth -/

/-- Let x lie in the Kisin module `L.kisinLoc` (all φ^a E inverted) and g in the Galois group Γ' of
the chart. If gx − x has orders c at the letter i (`L.withOrders i c`), then so does
(gx − x)/(zτ). -/
lemma zTauUnit_inv_smul_sub_mem_withOrders {x : L.Ambient} {g : k.galMonoid}
    (hx : x ∈ L.kisinLoc) (h_orders : g • x - x ∈ L.withOrders i c) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ L.withOrders i c := by
  refine mem_withOrders_of_smul not_frobE_dvd_zTau (zTauUnit_inv_smul_sub_mem_kisinLocAinf g hx)
    ?_
  rwa [← zTauUnit_smul, smul_inv_smul]

end JumpLattice

end New.Lift.KummerChart

end ExponentLattices

/-! ## Invariants modulo a submodule and the depth lemma -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.HodgeExpansion
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponents of lattice elements in a Hodge basis and the length of one step on a line

Let `L` be a crystalline lattice over a Kummer chart `k` with prime `p` and residue degree
`f = k.f`. A letter is a unit of the field with `p ^ f` elements; it singles out some of the
embeddings of the coefficients into `ℂ_p`, and `i.stepBack a` is the letter `j` with `j^(p^a) = i`.
Take an element `x` of `L.kisinLocAinf` lying in the letter `i`. Then `x ∈ L.withOrders i c` says
the following: for every level `a : ℕ` and every form `μ` of a type `u ∈ L.jumpSet j` at the letter
`j = i.stepBack a`, the value `valueAt a μ x = μ (φ^(-a) x)` lies in `t^(c a u) B_dR⁺`. The file
shows how exponents behave under coordinates and Frobenius. It then shows that among sufficiently
many elements with given exponents some primitive `ℤ_[p]`-combination gains a step: it splits into
parts with raised exponents. The line `u` of a system `c` of exponents is the family `a ↦ c a u`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.mem_withOrders_stdOrders_iff`: the standard exponents
  `New.Lift.KummerChart.stdOrders l` cut out, at the letter, the span
  `New.Lift.KummerChart.JumpLattice.frobKisinAinf l`, the image of `L.kisinAinf` under `φ^l`.
  On the line `u` these exponents are `0` below level `l` and `-u` from level `l` on.
* `New.Lift.KummerChart.JumpLattice.prod_frobEUnit_zpow_smul_mem_kisinLoc_and_withOrders_iff`:
  for a product `F` of integer powers of the `φ^a(E)`, the module `F` times the `S`-span of the
  image under `φ^l` of the Kisin module `L.kisinModule` is cut out in `L.kisinLoc`, at the letter,
  by the standard exponents raised by those of `F`.
* `New.Lift.KummerChart.JumpLattice.wittPairing_mem_withOrders`: exponents add under an
  equivariant bilinear map of lattices.
* `New.Lift.KummerChart.JumpLattice.raiseOrder`, `New.Lift.KummerChart.JumpLattice.raiseOrdersAt`:
  the system of exponents `o` with the single value `o a u`, or all values at the level `a`, raised
  by one.
* `New.Lift.KummerChart.JumpLattice.exists_sum_smul_mem_locKisinPart_sup`: let the chart be
  unramified and the jump `u` of multiplicity at most `n` at the letter `b` steps before `l`. Let
  `o b u < o b v` on the lines `v < u` in `L.jumpSet (l.stepBack b)`. Then any `k.f * n + 1`
  elements of `L.kisinLoc` with exponents `o` at the letter `l` have a `ℤ_[p]`-combination with one
  coefficient `1` that is the sum of two elements of `L.kisinLoc`: one with all exponents at level
  `0` raised by one, and one with the exponent at level `b` on the line `u` raised by one.

Notions from other files:
* `JumpLattice O`: a finite free `O`-module `L` with a crystalline action and, for each letter `i`,
  a finite set `L.jumpSet i` that holds its jumps. `L.Ambient` is `W(C^♭) ⊗ L`, and `L.Functional`
  is the type of `A_inf`-linear maps `L.Ambient → B_dR`.
* `L.forms`, `L.formsOfType i u`: the functionals that are `Γ'`-equivariant on `1 ⊗ L`, and those
  among them that send the letter-`i` projection of `1 ⊗ L` into `t^(-u) B_dR⁺`.
* `L.ainfLattice` is the `A_inf`-span of `1 ⊗ L`. `L.kisinAinf` consists of the `x` in
  `A_inf[1/τ] ⊗ L` with `μ (φ^n x) ∈ B_dR⁺` for all forms `μ` and all `n ≥ 1`, and
  `L.kisinLocAinf` is its saturation by the elements `k.frobE a = φ^a(E)`.
* `saturateBy M P`: the elements that some member of the submonoid `M` multiplies into `P`.

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` and `New.Congruences.Lifting.CupOrthogonalityBounds` for
related work. For sources see `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

namespace New.Lift.KummerChart.JumpLattice

/-! ## Standard exponents, Frobenius on exponents, and additivity of exponents -/

section HodgeExpansion

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Matrix _root_.Matrix

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : Coeffs}
  {L A C : JumpLattice O}

section StandardExponents

variable {l a : ℕ} {i : k.Letter} {n : ℤ} {μ : L.Functional} {c : ℕ → ℤ → ℤ}
  {x : L.Ambient} {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier}

/-- Let `μ` be a form. Let `x` lie in `L.kisinLocAinf`, that is, a product of elements `φ^j(E)`
multiplies it into `L.kisinAinf`, the module of the `z` in `A_inf[1/τ] ⊗ L` with `ν (φ^j z) ∈ B_dR⁺`
for all forms `ν` and all `j ≥ 1`. Then `μ (φ ^ (m + 1) • x)` lies in `hodgeFil 0 = B_dR⁺`. -/
lemma apply_phi_pow_succ_smul_mem_hodgeFil_zero (hμ : μ ∈ L.forms) (hx : x ∈ L.kisinLocAinf)
    (m : ℕ) : μ (φ ^ (m + 1) • x) ∈ hodgeFil 0 := by
  -- True on `L.kisinAinf` by definition; it remains to cancel a factor `k.frobE j`.
  refine saturateBy_induction hx (fun y ⟨_, hy_int⟩ ↦ hy_int m μ hμ) fun j y hy ↦ ?_
  -- Frobenius turns the factor into `k.frobE (m + 1 + j)`, which `k.frobE 0` does not divide.
  have h_not_dvd : ¬(k.frobE 0 : Ainf) ∣ k.frobE (m + 1 + j) := not_frobE_dvd_frobE_of_ne (by lia)
  have h_factor : φ ^ (m + 1) • (k.frobE j).val • y =
      (k.frobE (m + 1 + j)).val • φ ^ (m + 1) • y := by
    simp [val_frobE, pow_add, mul_smul, frobGroup_smul_smul]
  have h_mul : phiInvToBdR 0 (k.frobE (m + 1 + j)).val * μ (φ ^ (m + 1) • y) ∈ hodgeFil 0 := by
    rwa [h_factor, ← valueAt_zero, map_smulₛₗ, valueAt_zero] at hy
  exact (mul_mem_hodgeFil_iff_of_not_frobE_dvd h_not_dvd 1).1 (by rwa [zpow_one])

/-- Frobenius shifts exponents. If `x` has exponents `c` at `i.stepBack l`, then `φ ^ l • x` has the
following exponents at `i`: `0` at levels `a < l`, and `c (a - l)` at levels `a ≥ l`. -/
lemma phi_pow_smul_mem_withOrders (hx : x ∈ L.withOrders (i.stepBack l) c) :
    φ ^ l • x ∈ L.withOrders i (shiftedOrders l 0 c) := by
  obtain ⟨⟨hx_loc, hx_letter⟩, hx_value⟩ := hx
  refine ⟨⟨span_kisinLoc.le <| mapsTo_span (f := semilinearAct (φ ^ l))
    (fun _ ↦ phi_pow_smul_mem_kisinLoc) (span_kisinLoc.ge hx_loc),
    phi_pow_smul_mem_letterPart_iff.2 hx_letter⟩, fun a u hu μ hμ ↦ ?_⟩
  -- The value of φ^l x at level a is μ(φ^{l-a} x).
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, l = a + m + 1 ∨ a = l + m := ⟨max (l - a - 1) (a - l), by lia⟩
  · -- The value is μ(φ^{m+1} x), and the exponent is 0.
    simpa [valueAt, pow_add, mul_smul, Nat.lt_succ_iff] using
      apply_phi_pow_succ_smul_mem_hodgeFil_zero hμ.1 hx_loc m
  · -- The value is that of x at level m.
    rw [show i.stepBack (l + m) = (i.stepBack l).stepBack m by simp [pow_add]] at hu hμ
    simpa [valueAt, pow_add, mul_smul] using hx_value m u hu μ hμ

/-! ### The standard exponents -/

end StandardExponents

/-! ### Exponents add -/

end HodgeExpansion

/-!
## The length of one step on one line of exponents

`New.Lift.KummerChart.JumpLattice.withOrders l o` is the module of elements at the letter `l`
with exponent at least `o a v` at every level `a` on every line `v`.
-/

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.CupProductBound
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sides of a pairing, cokernel killers and the pairing lemma for cup products

A side `New.Lift.KummerChart.PairingSide` consists of a lattice Y, a lattice C (`paramLattice`) and
an O-linear map α (`cocycleMap`) from C to the crystalline cocycles Z_f(Y)
(`New.Period.crysCocycles`). These cocycles define an extension of the trivial lattice on
`S.paramLattice` by Y. All lattices are tensored with W(C^♭), on which ℤ × Γ acts with φ the
Frobenius, and `P` is a pairing of the lattices of two sides modulo p^m. The pairing lemma shows
that, for cocycles that pair safely, safe moves from (φx, φx') to (x, x') make a multiple `p ^ e` of
their cup product, read in ℚ̄_p^×, a coboundary.

On a Kummer chart let z be the coordinate, E a generator of ker θ and N the Kisin module. The ideal
J_l(i) is generated by a modulus r and by the multipliers s ∈ A_inf for which s times each constant
(the letter-i part of 1 ⊗ c, c ∈ C) lifts to the extension inside A_inf·φ^{l*}N. Elements of the
form p^κ E^s and z^a are shown to lie in it.

## Main definitions and results

* `New.Lift.Pairing.IsSafe`: a pair is safe if `p ^ e` times its pairing is small, that is, lies in
  the image `New.Lift.smallPart` of W(𝔪^♭).
* `New.Lift.Pairing.IsScaledCupCoboundary`: the cup product of the cocycles `S.cocycleMap c` and
  `p ^ e • S'.cocycleMap c'` is a coboundary.
* `New.Lift.Pairing.IsScaledCupCoboundary.of_isSafePath`: the pairing lemma, which derives this from
  a path of safe moves.
* `New.Lift.KummerChart.PairingSide.liftIdeal`, `New.Lift.KummerChart.PairingSide.KillsCokernel`:
  the ideal J_l(i); p^κ E^s lies in J_0(i) with r = 0.
* `New.Lift.KummerChart.PairingSide.exists_z_pow_mem_liftIdeal`: z^a ∈ J_0(i) with r = p^{κ+1} and
  (p − 1)a ≤ e(ω + κ), where the jumps are ≤ ω and e is the ramification index.
* `New.Lift.KummerChart.PairingSide.killsCokernel_of_isUnramified`: on an unramified chart with p ≥
  5, p^s E^t ∈ J_0(i), r = 0, when the jumps are ≤ (p − 3)(s + t).

Notions from other files:
* `New.Lift.KummerChart.Coeffs`: a ring of coefficients O, a finite free Z_p-algebra with an element
  ζ such that ζ^{p^f−1} = 1; ζ cuts out the letters.
* `New.Lift.KummerChart.JumpLattice`: a finite free O-module with an action of Γ, crystalline over
  the subgroup Γ' of the chart, with a finite set `jumpSet i` of integers holding its jumps at each
  letter i. Its `Ambient` is its tensor product with W(C^♭).
* `New.Lift.KummerChart.Letter`: the letters of a Kummer chart: the multiplicative group of the
  field with p^f elements inside C^♭, where f is the number `k.f` of the chart.
* `New.Lift.KummerChart.stdOrders`: the exponents (a, u) ↦ 0 for a < l and −u for a ≥ l, prescribed
  at φ^a E for the jump u.
* `New.Lift.KummerChart.JumpLattice.stdOrdersPart`: the elements of 𝒩, the Kisin module with all φ^a
  E inverted, that lie at the letter i and have the standard exponents of level l.
-/

noncomputable section

/-! ## The pairing lemma for scaled cup products -/

/-!
## Elements p^κ E^s killing the cokernel on Kisin modules

The tool is that the operators α (g − 1)/zτ, with g ∈ Γ' and τ the element `tau` of A_inf, preserve
the ideals J_l(i) (`New.Lift.KummerChart.PairingSide.mem_liftIdeal_of_eq_zTau_mul_smul_sub`), and
that at level one they may also be divided by E
(`New.Lift.KummerChart.PairingSide.mem_liftIdeal_of_eq_mul_smul_sub`). One works modulo p^{κ+1} and
drops the modulus by Nakayama's lemma
(`New.Lift.KummerChart.PairingSide.liftIdeal_le_of_p_pow_mem`). Here `k.letterFrob` is i ↦ i^p, and
`L.withOrders i (stdOrders l)` is the letter-i part of A_inf·φ^{l*}N
(`New.Lift.KummerChart.JumpLattice.mem_withOrders_stdOrders_iff`).
-/

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Lift.KummerChart.JumpLattice

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : Coeffs}

namespace PairingSide

/-- The `l`-th power of Frobenius sends the constant of `c ∈ C` at the letter `i` to its constant at
the letter `σ^l(i) = i ^ (p ^ l)`, where σ is `k.letterFrob`. -/
lemma phi_pow_smul_constantAt {S : PairingSide O} {l : ℕ} {i : Letter}
    (c : S.paramLattice.Carrier) :
    φ ^ l • S.constantAt i c = S.constantAt ((k.letterFrob ^ l) i) c := by
  simp [constantAt, smul_letterProj phi_pow_smul_letterTeich]

/-! ### Frobenius and the ideals -/

/-! ### Monomials in p, z and E that lie in the ideals -/

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.SidePoints
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Lift.Pairing end GRHReadable.New.Lift.Pairing
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Jump windows, the gap condition and points of the sides of a Kummer chart

This file defines windows of integers in which the jumps of lattices in a Kummer chart are required
to lie. It defines the gap condition that `p` divides no non-zero integer near 0, `b` or `-b`, and
it bounds sums of `p`-adic valuations over two windows. For one side it defines deep elements of
the extension, operators of a given cost and points of the extension over constants, and moves
points by Frobenius. It also defines pairings of sides and the standard points, stops and rule
bound used by the walk.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.pointsOver`: points of the extension over `p ^ e c`, with
  orders and a depth.
* `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_killsCokernel`,
  `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_costs`: points exist, and their depth can
  be raised at a cost in powers of `p`.

Notions from other files:
* `New.Lift.KummerChart.Letter`: the letters of a Kummer chart, that is, the multiplicative group of
  the field with p^f elements in O^♭.
* `New.Lift.KummerChart.PairingSide`: lattices Y and C with an O-linear map `cocycleMap` from C to
  the crystalline cocycles of Y, and for each letter a finite set of jumps that contains 0.
* `New.Lift.Pairing`: a pairing of Y and L modulo p^m, that is, an O-linear ψ: Y ⊗ L → O(1) with
  gψ − ψ = p^m c(g) for a crystalline cocycle c, and a Z_p-linear f: O → Z_p.
* `New.Lift.Pairing.IsSafe`: the pair (w, y) is safe for κ if p^κ times the pairing of the first
  components of w and y lies in the image of W(𝔪^♭).

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` for related work.
-/

noncomputable section

/-! ## Low and far windows of jumps, the gap condition, valuation sums -/

/-!
## Points of a side and safe-move criteria for pairings

A side `S` (`New.Lift.KummerChart.PairingSide`) is a lattice `Y` with crystalline cocycles indexed
by a lattice `C`. These cocycles define the extension `S.extensionLattice` of the trivial lattice
`S.trivialLattice` by `S.kerLattice` (that is, `Y`). All of these are taken over `W(C^♭)` and cut
into letters `i`.

`L.withOrders i o` holds the elements at the letter `i` with orders at least `o a u` (`a` stands for
the prime `φ ^ a E`, `u` is a jump), `i.stepBack a` is the letter `a` steps before `i`, `k.zTauUnit`
is `z τ`, and `k.galMonoid` is the group `Γ'` of the chart.

The invariant forms `L.forms` are the `Ainf`-linear maps `μ` from `W(C^♭) ⊗ L` to `BdR` that are
`Γ'`-equivariant on `1 ⊗ L`. Such a form has type `u` at a letter if it sends the part of `1 ⊗ L` at
that letter into `hodgeFil (-u)`, where `hodgeFil n` is `tⁿ B_dR⁺`.
-/

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.New.Lift.Pairing _root_.Equiv _root_.Fintype _root_.LinearMap _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : k.Coeffs}

namespace PairingSide

variable {S S' : PairingSide O} {c : S.paramLattice} {i : k.Letter}

section Points

variable {c' : S'.paramLattice} {l κ s e e' : ℕ} {o o' o₁ o₂ o₃ : ℕ → ℤ → ℤ}
  {x w : S.extensionLattice.Ambient} {y : S'.extensionLattice.Ambient} {P : S.SidePairing S'}

/-! ### Strictness of the inclusion, and points of one side -/

/-- Let `x` lie in `S.pointsOver c i e o₁ o`: it lies over `p ^ e` times the constant of `c` at the
letter `i`, with orders `o₁`, and is fixed by `Γ'` modulo orders `o`. Then for `g` in `k.galMonoid`
the element `(g • x - x) / (z τ)` (`k.zTauUnit⁻¹ • (g • x - x)`) lies in `S.kerWithOrders i o`. -/
lemma zTauUnit_inv_smul_sub_mem_kerWithOrders (hx : x ∈ S.pointsOver c i e o₁ o) (g : k.galMonoid) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ S.kerWithOrders i o := by
  obtain ⟨x_mem, pr_x, -, x_deep⟩ := hx
  refine ⟨JumpLattice.zTauUnit_inv_smul_sub_mem_withOrders x_mem (x_deep g), ?_⟩
  simp [k.galMonoid.smul_def, pr_x, smul_comm, constantAt, gal_smul_letterProj]

/-- Two points `x` and `w` over the same constant, with orders `o₁` and `o₂`, differ by a vector
over `0` with orders `o₁ ⊓ o₂`. -/
lemma sub_mem_kerWithOrders_of_pointsOver (hx : x ∈ S.pointsOver c i e o₁ o)
    (hw : w ∈ S.pointsOver c i e o₂ o₃) : w - x ∈ S.kerWithOrders i (o₁ ⊓ o₂) := by
  obtain ⟨-, pr_x, x_exp, -⟩ := hx
  obtain ⟨-, pr_w, w_exp, -⟩ := hw
  exact ⟨sub_mem (mem_withOrders_of_le w_exp (by simp))
    (mem_withOrders_of_le x_exp (by simp)), by simp [pr_w, pr_x]⟩

/-- Let `φ` be the Frobenius and `S.pointsOver c j e o o'` the points over `p ^ e` times the
constant of `c` at the letter `j` with orders `o` that are fixed by `Γ'` modulo orders `o'` (the
depth). The power `φ ^ l` moves such a point at the letter `i.stepBack l`, `l` steps before `i`, to
a point at `i` over the same constant, with orders `shiftedOrders l 0 o` and depth
`shiftedOrders l 1 o'`. -/
lemma phi_pow_smul_mem_pointsOver (hw : w ∈ S.pointsOver c (i.stepBack l) e o o') :
    φ ^ l • w ∈ S.pointsOver c i e (shiftedOrders l 0 o) (shiftedOrders l 1 o') := by
  have ⟨w_mem, pr_w, w_exp, _⟩ := hw
  refine ⟨phi_pow_smul_mem_kisinLoc w_mem, ?_, phi_pow_smul_mem_withOrders w_exp, fun g ↦ ?_⟩
  · simp [pr_w, smul_comm, phi_pow_smul_constantAt, Perm.coe_inv]
  -- `g • w - w` is divisible by `k.zTau`, and `φ ^ l • k.zTau` vanishes at the levels `a < l`,
  -- which raises the order there from `0` to `1`
  have quot : φ ^ l • k.zTauUnit⁻¹ • (g • w - w) ∈
      S.extensionLattice.withOrders i (shiftedOrders l 0 o') :=
    phi_pow_smul_mem_withOrders (zTauUnit_inv_smul_sub_mem_kerWithOrders hw g).1
  have factor : g • φ ^ l • w - φ ^ l • w =
      (φ ^ l • k.zTau) • φ ^ l • k.zTauUnit⁻¹ • (g • w - w) := by
    simp [← frobGroup_smul_smul, ← zTauUnit_smul, smul_sub, smul_phi_pow_comm]
  rw [factor]
  refine mem_withOrders_of_mem_hodgeFil (smul_mem _ _ quot) fun a u hu h_lt μ hμ ↦ ?_
  -- the order to reach differs from the order of the quotient only at the levels below `l`
  have ha : a < l := by lia
  have h_zTau : phiInvToBdR a (φ ^ l • k.zTau) ∈ hodgeFil 1 := by
    rw [phiInvToBdR_mem_hodgeFil_one_iff, zTau, smul_mul']
    exact (frobE_dvd_phi_pow_tau ha).mul_right _
  simpa [ha] using mul_mem_hodgeFil h_zTau (quot.2 a u hu μ hμ)

end Points

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.SafeMoves
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Lift.Pairing end GRHReadable.New.Lift.Pairing
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Safe moves and the walk for pairings of sides of a Kummer chart

This file concerns two sides of a Kummer chart with a pairing `P` modulo `p ^ m`. From numerical
conditions on orders it derives safe moves. It then walks along Frobenius orbits to derive the
condition `New.Lift.Pairing.IsScaledCupCoboundary`. It shows that at plain cuts deep enough standard
points are stops, and it sorts jumps in the windows into sides that are down or up.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.SidePairing.isSafe_of_orders`: for `w`, `y` over `0`, the
  pairs `(z τ w, y)` and `(w, z τ y)` are safe (`New.Lift.Pairing.IsSafe`) if the orders of `w`, `y`
  and a point of the Tate dual side `New.Lift.Pairing.tateDualSide` add up to a positive number.
* `New.Lift.KummerChart.PairingSide.SidePairing.isSafeMoveFst_of_killsCokernel`,
  `New.Lift.KummerChart.PairingSide.SidePairing.isSafeMoveSnd_of_killsCokernel`: the rule. A move is
  safe if a power of `p` times a power of `E` kills the cokernel of the Tate dual side and the
  orders of the move and the depth of the point at rest add up to at least `ruleBound`.
* `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_stops`: the walk. Standard
  points at the cuts are carried along by Frobenius; at each cut one side moves to a stop, rests
  there while the other side moves, and goes on to its own point.
* `New.Lift.KummerChart.PairingSide.SidePairing.exists_mem_stopPoints_isSafeMoveSnd`,
  `New.Lift.KummerChart.PairingSide.SidePairing.exists_mem_stopPoints_isSafeMoveFst`: at a plain
  cut, where one side is down and the other is up, a deep enough standard point is a stop.

Notions from other files:
* `New.Lift.KummerChart.PairingSide`: lattices Y and C with an O-linear map `cocycleMap` from C to
  the crystalline cocycles of Y, and for each letter a finite set of jumps that contains 0.
* `New.Lift.Pairing`: a pairing of Y and L modulo p^m, that is, an O-linear ψ: Y ⊗ L → O(1) with
  gψ − ψ = p^m c(g) for a crystalline cocycle c, and a Z_p-linear f: O → Z_p.
* `New.Lift.KummerChart.PairingSide.pointsOver`: points of the extension over `p ^ e c`, with
  exponents and a depth.
* `New.Lift.KummerChart.PairingSide.stopPoints`: the points over `p ^ e c` with the exponents
  `stopOrders η l` of a stop, where one side rests while the other side moves.
* `New.Lift.KummerChart.PairingSide.ruleBound`: the least sum of the orders of a move and the depth
  of the point at rest that the rule for `l` allows.

## Relation to the literature

Explicit powers of p and of the Eisenstein polynomial kill cokernels of Kisin modules on crystalline
extensions, and Galois operators buy divisibility at known cost. A walk along Frobenius orbits makes
cup products of crystalline classes vanish up to powers of p, and these tools bound the loss above p
in the Selmer bound. Zero cokernel for weights of one sign, cup products via Ext and torsion bounds
by Sen operators are known in the literature. Related work: Čoupek–Gazaki–Marmora, Exactness
property of Breuil–Kisin functors and Bloch–Kato Selmer groups, 2026; Gao–Liu, Integral Sen theory
and integral Hodge filtration, 2024; Chang–Diamond, Extensions of rank one (φ,Γ)-modules and
crystalline representations, 2011.

The file `New.Congruences.Lifting.CutExponentBounds` applies the walk to two choices of cuts.
-/

noncomputable section

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.New.Lift.Pairing _root_.Equiv _root_.Fintype _root_.LinearMap _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : k.Coeffs}

namespace PairingSide

variable {S S' : PairingSide O} {c : S.paramLattice} {i : k.Letter}

section Points

variable {c' : S'.paramLattice} {l κ s e e' : ℕ} {o o' o₁ o₂ o₃ : ℕ → ℤ → ℤ}
  {x w : S.extensionLattice.Ambient} {y : S'.extensionLattice.Ambient} {P : S.SidePairing S'}

/-! ### Safe pairs and the walk -/

lemma mem_letterPart_of_mem_pointsOver (hx : x ∈ S.pointsOver c i e o o') :
    x ∈ S.extensionLattice.letterPart i := by
  obtain ⟨-, -, ⟨⟨-, x_letter⟩, -⟩, -⟩ := hx
  exact x_letter

end Points


/-- A point of the side `S` over `p ^ e c` at the letter `i` satisfies `LiesOver`: it is in the
part at `i` and projects to `p ^ e` times the constant of `c`. -/
lemma liesOver_of_mem_pointsOver {e : ℕ} {o d : ℕ → ℤ → ℤ} {x : S.extensionLattice.Ambient}
    (hx : x ∈ S.pointsOver c i e o d) : S.LiesOver c i e x :=
  have ⟨_, x_over, _⟩ := hx
  ⟨mem_letterPart_of_mem_pointsOver hx, x_over⟩

/-- The orders of `φ ^ l` of a point of the Tate dual side with a pole of order `t`, on the line of
jump `-u - u' - 1`, and `ruleBound l t` add up to `1`. With `s = u + u'`, at the levels `a` below,
at and above `l` the first term is `0`, `s + 1 - t`, `s + 1` (`shiftedOrders l 0 o` is `0` below `l`
and `o` shifted up by `l` levels from there on) and the second is `1`, `t - s`, `-s`. -/
lemma shiftedOrders_raisedOrdersAtZero_add_ruleBound (l t a : ℕ) (u u' : ℤ) :
    shiftedOrders l 0 (raisedOrdersAtZero (-t)) a (-u - u' - 1) + ruleBound l t a (u + u') = 1 := by
  simp only [shiftedOrders, raisedOrdersAtZero, ruleBound]
  split_ifs <;> omega

/-- The orders `raisedOrdersAtZero t a u`, which are `t - u` at the level `0` and `-u` above it,
decrease in the jump `u`. -/
lemma antitone_raisedOrdersAtZero (t : ℤ) (a : ℕ) : Antitone (raisedOrdersAtZero t a) :=
  fun _ _ h_le ↦ sub_le_sub_left h_le (if a = 0 then t else 0)

/-- Let `p ^ κ * E ^ t` kill the cokernel of the Tate dual side `Hom(Y ⊗ Y', O(1))` of the pairing
`P` of the sides `S`, `S'` at the letter `l` steps before `i`, `E` being the Eisenstein polynomial
of the chart. Let `y` be a vector over `0` with orders `o` at `i` (`kerWithOrders`) and `x'` a point
of the second side over `p ^ e' c'`, fixed by `Γ'` modulo orders `d'` (its depth). If at all jumps
`u`, `u'` these add up to at least `ruleBound l t`, then the move by `y` is safe with `x'` at rest:
`p ^ κ` times the pairing of `y` and `g • x' - x'` lies in the image of `W(𝔪^♭)` for all `g` in
`Γ'`. -/
lemma SidePairing.isSafeMoveFst_of_killsCokernel {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e' l t : ℕ} {o o' d' : ℕ → ℤ → ℤ}
    {y : S.extensionLattice.Ambient} {x' : S'.extensionLattice.Ambient}
    (h_kill : P.tateDualSide.KillsCokernel (i.stepBack l) κ t) (hy : y ∈ S.kerWithOrders i o)
    (hx' : x' ∈ S'.pointsOver c' i e' o' d')
    (h_sum : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), ∀ u' ∈ S'.jumpSet (i.stepBack a),
      ruleBound l t a (u + u') ≤ o a u + d' a u') :
    P.IsSafeMoveFst κ y x' := by
  obtain ⟨n, hn⟩ := pointsOver_nonempty_of_killsCokernel h_kill 1
  refine P.isSafeMoveFst_of_orders hn (antitone_raisedOrdersAtZero (-t)) hy hx' fun a u hu u' hu' ↦
    ?_
  linarith [shiftedOrders_raisedOrdersAtZero_add_ruleBound l t a u u', h_sum a u hu u' hu']

/-- The first move of the walk satisfies the rule for `l`: the orders of the move from `φ ^ l` of a
standard point at the cut before to a stop, and the depth of `φ ^ l` of a standard point at rest,
add up to at least `ruleBound l t₀`, on every pair of jumps `u`, `v`. A standard point at the cut
before has depth `standardDepth t₀ η l₀`, and `shiftedOrders l n o` is `n` at the levels below `l`
and `o` shifted up by `l` levels from there on. -/
lemma ruleBound_le_inf_add_shiftedOrders {l l₀ : ℕ} (hl₀ : 0 < l₀) (t₀ η a : ℕ) (u v : ℤ) :
    ruleBound l t₀ a (u + v) ≤
      (stopOrders η l ⊓ shiftedOrders l 0 (raisedOrdersAtZero (-η))) a u +
        shiftedOrders l 1 (standardDepth t₀ η l₀) a v := by
  simp only [Pi.inf_apply, ruleBound, stopOrders, stdOrders, shiftedOrders, raisedOrdersAtZero,
    standardDepth]
  split_ifs <;> omega

/-- The third move of the walk satisfies the rule for `0`: the orders of the move from a stop to a
standard point, and the depth of a standard point at rest, add up to at least `ruleBound 0 t`, on
every pair of jumps `u`, `v`. -/
lemma ruleBound_zero_le_inf_add_standardDepth {l : ℕ} (hl : 0 < l) (t η a : ℕ) (u v : ℤ) :
    ruleBound 0 t a (u + v) ≤
      (raisedOrdersAtZero (-η) ⊓ stopOrders η l) a u + standardDepth t η l a v := by
  simp only [Pi.inf_apply, ruleBound, stopOrders, stdOrders, raisedOrdersAtZero, standardDepth]
  split_ifs <;> omega

/-- The moves at a cut (a marked letter) `i` whose predecessor among the cuts is `l` steps back, at
`i.stepBack l`; the cut before that is `l₀` steps further back. Let `x₀`, `x₀'` and `x`, `x'` be
standard points at the two cuts, and let `p ^ κ * E ^ t₀`, `p ^ κ * E ^ t` kill the cokernels of the
Tate dual side there. If one side has a stop at which it can rest while the other moves safely, then
for some `w`, `w'` over the same constants (`LiesOver`) four safe moves, of one side with the other
at rest, lead from `(φ ^ l x₀, φ ^ l x₀')` by `(w, φ ^ l x₀')` and `(w, w')` and `(x, w')` to
`(x, x')` (`IsSafePath`). -/
lemma SidePairing.exists_isSafePath_of_stop_oai {c' : S'.paramLattice} {P : S.SidePairing S'}
    {κ e e' η l l₀ t t₀ : ℕ}
    {x₀ x : S.extensionLattice.Ambient} {x₀' x' : S'.extensionLattice.Ambient}
    (hl : 0 < l) (hl₀ : 0 < l₀) (h_kill : P.tateDualSide.KillsCokernel i κ t)
    (h_kill₀ : P.tateDualSide.KillsCokernel (i.stepBack l) κ t₀)
    (hx : x ∈ S.standardPoints c i e t η l) (hx' : x' ∈ S'.standardPoints c' i e' t η l)
    (hx₀ : x₀ ∈ S.standardPoints c (i.stepBack l) e t₀ η l₀)
    (hx₀' : x₀' ∈ S'.standardPoints c' (i.stepBack l) e' t₀ η l₀)
    (h_stop : (∃ q ∈ S.stopPoints c i e η l, P.IsSafeMoveSnd κ q (φ ^ l • x₀' - x')) ∨
      ∃ q' ∈ S'.stopPoints c' i e' η l, P.IsSafeMoveFst κ (φ ^ l • x₀ - x) q') :
    ∃ (w : S.extensionLattice.Ambient) (w' : S'.extensionLattice.Ambient),
      S.LiesOver c i e w ∧ S'.LiesOver c' i e' w' ∧
      P.IsSafePath κ (φ ^ l • x₀) w x (φ ^ l • x₀') w' x' := by
  -- The moves from `φ ^ l x₀` and `φ ^ l x₀'` to a stop satisfy the rule for `l`, those from a stop
  -- to `x` and `x'` the rule for `0`; the remaining move is zero.
  have hy : φ ^ l • x₀ ∈ S.pointsOver c i e (shiftedOrders l 0 (raisedOrdersAtZero (-η)))
      (shiftedOrders l 1 (standardDepth t₀ η l₀)) := phi_pow_smul_mem_pointsOver hx₀
  have hy' : φ ^ l • x₀' ∈ S'.pointsOver c' i e' (shiftedOrders l 0 (raisedOrdersAtZero (-η)))
      (shiftedOrders l 1 (standardDepth t₀ η l₀)) := phi_pow_smul_mem_pointsOver hx₀'
  obtain ⟨q, hq, h_rest⟩ | ⟨q', hq', h_rest⟩ := h_stop
  · -- The first side leads: it moves to `q`, rests there, and goes on to `x`.
    have h_first : P.IsSafeMoveFst κ (φ ^ l • x₀ - q) (φ ^ l • x₀') :=
      P.isSafeMoveFst_of_killsCokernel h_kill₀ (sub_mem_kerWithOrders_of_pointsOver hq hy) hy'
        fun a u _ v _ ↦ ruleBound_le_inf_add_shiftedOrders hl₀ t₀ η a u v
    have h_third : P.IsSafeMoveFst κ (q - x) x' :=
      P.isSafeMoveFst_of_killsCokernel (l := 0) h_kill
        (sub_mem_kerWithOrders_of_pointsOver hx hq) hx'
        fun a u _ v _ ↦ ruleBound_zero_le_inf_add_standardDepth hl t η a u v
    exact ⟨q, x', liesOver_of_mem_pointsOver hq, liesOver_of_mem_pointsOver hx',
      h_first, h_rest, h_third, fun g ↦ by simp [IsSafe]⟩
  · -- The second side leads: it moves to `q'`, rests there, and goes on to `x'`.
    have h_second : P.IsSafeMoveSnd κ (φ ^ l • x₀) (φ ^ l • x₀' - q') :=
      P.isSafeMoveSnd_of_killsCokernel h_kill₀ (sub_mem_kerWithOrders_of_pointsOver hq' hy') hy
        fun a u _ v _ ↦ ruleBound_le_inf_add_shiftedOrders hl₀ t₀ η a u v
    have h_fourth : P.IsSafeMoveSnd κ x (q' - x') :=
      P.isSafeMoveSnd_of_killsCokernel (l := 0) h_kill
        (sub_mem_kerWithOrders_of_pointsOver hx' hq') hx
        fun a u _ v _ ↦ ruleBound_zero_le_inf_add_standardDepth hl t η a u v
    exact ⟨φ ^ l • x₀, q', liesOver_of_mem_pointsOver hy, liesOver_of_mem_pointsOver hq',
      fun g ↦ by simp [IsSafe], h_second, h_rest, h_fourth⟩

end PairingSide

end New.Lift.KummerChart

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Lift.KummerChart.PairingSide.SidePairing.exists_isSafePath_of_stop_oai := @GRHReadable.New.Lift.KummerChart.PairingSide.SidePairing.exists_isSafePath_of_stop_oai
