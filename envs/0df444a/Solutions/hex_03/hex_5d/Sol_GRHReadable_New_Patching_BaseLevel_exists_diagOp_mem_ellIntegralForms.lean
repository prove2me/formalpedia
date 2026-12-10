-- Prove2me | solution 1 for GRHReadable.New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForms
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:20:22.044322+00:00
-- url     : https://prove2.me/submissions/29f94215-bb4b-45e9-8225-21ffdc90d3a4

import Mathlib
import Definitions.hex_9c.hex_ba.Def_GRHReadableT188
import Theorems.hex_5e.hex_a9.Thm_GRHReadable_New_Patching_BaseLevel_exists_deformed_norm_family

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.PadicLimitsValuation
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraicity from ℓ-adic bounds, roots of unity as limits, and the ℓ-adic valuation

This file proves three groups of facts. `New.isAlgebraic_of_norm_complexToCp_le` shows that a
complex number that stays ℓ-adically bounded under all isomorphisms ℂ ≅ ℚ̄_ℓ, for one prime ℓ, is
algebraic. The second section approximates the roots of unity ζ in ℂ_p with ζ^{q_p} = ζ by images of
integers of K = ℚ(√−d); the third collects properties of the ℓ-adic valuation and of coefficient
rings.

* `quadInt d` is the ring of integers of K inside ℂ, and a `PadicPlace p` fixes a map ιₚ : ℂ → ℂ_p.
* `primeNorm d p` is the number q_p, equal to p² if the Legendre symbol `chiK d p` = (p/d) is −1 and
  to p otherwise.
* v = `New.ellVal` is the normalised valuation on ℚ̄_ℓ = `PadicAlgCl ℓ`, truncated to 0 on elements
  of norm at least 1, so that its values lie in [0, ∞].
* O denotes a ring in `New.CoeffRing ℓ`: the ring of integers of a finite Galois extension of ℚ_ℓ
  inside ℚ̄_ℓ. `ThePrime ℓ` says that ℓ is prime.

## Main definitions and results

* `New.mem_normPairClosure_of_pow_eq`: an element `ζ` of `ℂ_p` of norm 1 with `ζ ^ q_p = ζ` is a
  limit of images of integers `α` of `K`, in such a way that the image of `α ᾱ` tends to
  `ζ ^ (p + 1)`.
* `New.CoeffRing.normLength`, `New.CoeffRing.normLength_addVal`: the rescaling of lengths of
  O-modules that sends the additive valuation of x to v(x), so that they become comparable for
  different O.
* `New.CoeffRing.eventually_exists_isPrimitiveRoot`: all large O hold a primitive k-th root of
  unity.

## Relation to the literature

Known result: Teichmüller representatives as limits of powers. Source: Serre, Local Fields, Chapter
II.
-/

/-!
## An ℓ-adic criterion for algebraicity of complex numbers

A transcendental number can be sent to any transcendental element of `PadicAlgCl ℓ` by
`New.exists_ringEquiv_extend`, and these elements have unbounded norm.
-/

namespace New

/-!
## Roots of unity as limits of integers of `K`

Proof idea: lift the residue of `ζ` to an integer `a` of `K` and take the powers `a ^ q_p ^ n`.
-/

/-!
## The normalised ℓ-adic valuation and normalised lengths

We have v(x) = −log_ℓ |x| for |x| ≤ 1, with v(ℓ) = 1 and v(0) = ∞, and v(x) = 0 for |x| ≥ 1.
By this truncation, v is in general only subadditive on products (`New.ellVal_mul_le`). Each O is an
instance of `New.PadicIntegerRing`; in particular O/x is finite for x ≠ 0.
-/

section Valuation

open _root_.IsDiscreteValuationRing _root_.Real _root_.ENNReal _root_.NeZero

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {x y : PadicAlgCl ℓ} {c : NNReal}

/-! ### The valuation on ℚ̄_ℓ -/

/-- The valuation v = `ellVal` is antitone in the norm: if `‖y‖ ≤ ‖x‖`, then v(x) ≤ v(y). -/
lemma ellVal_le_ellVal (h_le : ‖y‖ ≤ ‖x‖) : ellVal x ≤ ellVal y := by
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp [ellVal]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
  rw [ellVal, ellVal, ite_eq_right (hy_pos.trans_le h_le).ne', ite_eq_right hy_pos.ne']
  gcongr
  exact mod_cast (Fact.out : ℓ.Prime).one_lt

end Valuation

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.AllRanks
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Isotypic spaces of eigenforms and attached Galois representations in every positive rank

This file treats algebraic modular forms on a definite unitary group and their attached Galois
representations. The statement `New.GaloisRep.SphericalCompat` asserts the existence of an attached
Galois representation and local–global compatibility at a place where the form is spherical.

## Overview of this theory

Let `ℓ` be a prime and `ι : ℂ ≃ ℚ̄_ℓ` a fixed isomorphism. Let `E` be a CM field with `New.WeilData`
(auxiliary adelic data). Let `f` be an eigenform of weight `κ`, with Hecke polynomials `P w` at
finite places `w`, on the unitary group of the standard definite hermitian space of rank `n ≥ 1`. A
continuous `r : Gal(Ω/E) → GL_n(ℚ̄_ℓ)` with non-degenerate trace form is `New.GaloisRep.Attached` to
`P` if, for each `ε > 0`, `det (X - r s)` is coefficientwise within `ε` of `ι(P w)` for most
Frobenii `s` at places `w` (`New.mostFrobenii`).

* `New.GaloisRep.sphericalCompat_std`: such an `r` exists. If `f` has maximal level at `w`, every
  such `r` is unramified or crystalline above `w`, with the Hodge–Tate jumps of `κ`; for split `w`
  the Hecke polynomial kills geometric Frobenius. `New.GaloisRep.Attached.trace_eq`: `P` determines
  `tr r`.
* `New.GaloisRep.Attached.local_global_of_eigencharacter`: let `w` be split (`w̄ ≠ w`) and `A` a
  place above it. Let `f` be a pro-`p` Iwahori eigenvector (`p` below `w`) with character
  `ξ = (ξᵢ)`, where `‖ξᵢ(ϖ)‖` is non-increasing for the uniformiser `ϖ`. Then `r` is of finite type
  at `A` (`New.GaloisRep.IsFiniteTypeAt`) and has the jumps of `κ`. Also `∏ (X - ι ξᵢ(x))` kills, in
  the sense of `New.GaloisRep.PolyKillsAt`, each `s` in the decomposition group with `s⁻¹` the
  `q^k`-th power on the residue field (`q` the residue cardinality, `k ≥ 0`). Here `x ∈ E_wˣ` has
  order `k` and local Artin symbol the class of `s`.
* `New.GaloisRep.Attached.isLabelledAt`: the first two conclusions also hold if `f` has a
  `New.HasProductLabel` at `w`. Then a polynomial built from the values of the label's tame
  characters kills each element of inertia, in the same sense.

These replace base change to `GL_n` (Labesse), Galois representations with local–global
compatibility (Shin, Chenevier–Harris, Barnet-Lamb–Gee–Geraghty–Taylor) and the local Langlands
correspondence. Local polynomials kill but need not be characteristic. No Weil–Deligne
representation is built.

Plan. `Lib.Shimura`: models of signature `(1, n - 1)`, the congruence relation and, for odd `n`,
eigenvalues of forms with a cuspidal type in cohomology. `Lib.Cohomology`: base change, fixed point
formula. `Lib.PadicComparison`: cohomology above `ℓ` is crystalline; Hodge classes give jumps.
`Main.SeedRepresentation` cuts it to rank `n` by `KillingPolynomials`. `Main.OddRank`: all forms by
`ℓ`-adic limits (`WeightCongruence`, `Pseudocharacter`, `Lib.PadicHodge.Limit`), then fields with
Weil data by `Main.QuadraticStep` and `BaseChange`. `Main.ThetaLift`, `Main.AllRanks`: two lifts to
rank `2n + 1`, then cancel characters. `LocalGlobal`: tame base change down to the spherical case.

## Main definitions and results

* `New.GaloisRep.sphericalCompat_std`: `New.GaloisRep.SphericalCompat` holds in every positive rank
  n. The proof lifts the eigenform to the odd rank 2n + 1 along two different characters and cancels
  the n + 1 extra characters from each of the two representations.
* `New.Patching.eigenformsAt`: forms spherical at `w` with given eigenvalues (no condition if `w` is
  not split).
* `New.Patching.Isotypic`: the isotypic spaces, each the `liminf` of the `New.Patching.eigenformsAt`
  over the places. They are kept by operators supported at one place
  (`New.Patching.Isotypic.map_mem`).
* `New.Patching.Isotypic.iSupIndep_val`: the isotypic spaces are independent.
* `New.Patching.Isotypic.galRep`, `New.Patching.Isotypic.attached_galRep`: a chosen Galois
  representation of an isotypic space, attached to its Hecke polynomials when the space is nonzero
  (`New.Patching.Isotypic.exists_attached`, `New.Patching.Isotypic.attached_galRep_of_exists`).

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E: ȷ in E with ȷ = −ȷ̄, Im τȷ > 0 for every τ in
  the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed integers Ô are
  self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at uniformisers of
  the places w with w = w̄.
* `New.AutChar.HasWeight μ e ψ`: the character μ of U(1)(𝔸) has weight e and tame part ψ, that is
  μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) when u has integral finite part. From it,
  `HasWeight.toAlgebraic k j` is the algebraic Hecke character μ(x/x̄) υ(x)^{−k} |x|^{j−k/2}, and
  `New.heckeCoeff χ ∅ w` is the value of a Hecke character χ at the chosen uniformiser of w.
* `New.IsTraceNondeg r`: the trace form on the span of the image of r is non-degenerate.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank`, `Lib.ClassField.Global.CMSplittingCharacters` and
`Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` for sources.
-/

noncomputable section

/-!
## Attached Galois representations in every positive rank

The local clauses are `New.GaloisRep.IsGoodAt` (unramified or crystalline),
`New.GaloisRep.HasJumpsAt` (Hodge–Tate jumps) and `New.GaloisRep.PolyKillsAt` (a polynomial kills a
Weil element: `P(r s) = 0` if ℓ is a unit at `A`, else `P` kills the Weil pairs of `s` along each
local datum at `A`). `New.mostFrobenii` is the filter of most Frobenii of degree one; a
`FrobeniusDatum` `y` gives a place `y.place` and a Frobenius element `y.frob` at it, and
`mostFrobeniiAt E g` also lets `y.frob` tend to `g`.
-/

/-!
## Isotypic spaces of eigenforms and their Galois representations

Decomposition of algebraic modular forms on a definite unitary group by their Hecke eigenvalues at
almost all places. `V.forms κ` is the space of forms of weight `κ`, `V.formTranslation κ` the action
of the finite adelic group on it by right translation, and `New.heckeSplit` the Hecke operator
`T_{w,j}` at a split place `w`.
-/

namespace New.Patching

open _root_.NumberField _root_.Filter _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.Gf _root_.GRHReadable.New.GaloisRep _root_.Algebra _root_.Fintype
open scoped _root_.Classical

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] {V : Space E n 1} {κ : Weight E}
  {S : Finset (FinPlace E)} {a : V.forms κ →ₗ[ℂ] V.forms κ} {f : V.forms κ} {v w : FinPlace E}
  {t : ℕ → ℂ} {x : Isotypic V κ}

/-- The translation by an element `y` of `G_f` that is trivial at `w` commutes with every operator
`a` in the algebra generated by the translations supported at `w` and `w̄`. -/
lemma commute_of_mem_localGroupAlgebra (ha : a ∈ localGroupAlgebra w) {y : Gf E n}
    (hy : y ∈ trivialOn n {w}) :
    Commute (V.formTranslation κ y) a := by
  -- It suffices to check the generators, the translations by elements supported at `w` and `w̄`.
  refine commute_of_mem_adjoin_of_forall_mem_commute ha ?_
  rintro _ ⟨g, hg, rfl⟩
  exact (commute_supportedOn_trivialOn hg hy).symm.map (V.formTranslation κ)

/-- An operator `a` in `localGroupAlgebra v`, the algebra generated by the translations supported at
one place `v` and its conjugate, maps the isotypic space `x` into itself. -/
lemma Isotypic.map_mem (ha : a ∈ localGroupAlgebra v) (hf : f ∈ x.val) : a f ∈ x.val := by
  rw [mem_iff_eventually] at hf ⊢
  -- at a place `w` away from `v`, the operator `a` commutes with the translations supported at `w`
  filter_upwards [eventually_notMem_star_notMem 1 {v}, hf] with w hw hfw
  have h_comm (g : Gf E n) (hg : g ∈ supportedOn n {w}) :
      a (V.formTranslation κ g f) = V.formTranslation κ g (a f) := by
    have hg_off : g ∈ trivialOn n {v} := by grind [mem_supportedOn, mem_trivialOn, star_star]
    exact (LinearMap.congr_fun (commute_of_mem_localGroupAlgebra ha hg_off).eq f).symm
  -- hence it keeps the vectors fixed by `maxCompactAt n w` and the eigenspaces of the `T_{w,j}`
  refine mem_eigenformsAt_iff.mpr fun hw_split ↦ ?_
  obtain ⟨hf_sph, hf_eig⟩ := mem_eigenformsAt_iff.mp hfw hw_split
  refine ⟨?_, fun j ↦ ?_⟩
  · -- `maxCompactAt n w` is supported at `w`, so its elements commute with `a` on `f`
    simp_all [← h_comm]
  · rw [← map_heckeSplit _ _ a h_comm, hf_eig j, map_smul]

/-! ### Independence and the attached Galois representation -/

end New.Patching

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.TaylorWiles
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Auxiliary places, base level, integral Hecke algebra and operators at the auxiliary places

Base data `D` consist of a finite set `D.places` of places and a space `D.forms` of forms of a fixed
type at `D.places`. The forms of principal level at finitely many further places make up a
finite-dimensional space with an integral lattice. Functions on the systems of eigenvalues act on
this space, by a scalar on the forms of each system. Those that keep integral forms make up a closed
integral Hecke algebra. At the auxiliary places, translations and the action of `GL_N` over the
residue fields give operators that commute with this algebra.

## Main definitions and results

* `New.Patching.TaylorWilesPlaces`: Frobenius data at places `w j` whose residue fields have
  order ≡ 1 mod m.
* `New.Patching.BaseLevel.formsOfLevel`: the forms of that type and principal level at `L`, with the
  lattice `New.Patching.BaseLevel.ellIntegralForms` of integral forms and the algebra
  `New.Patching.BaseLevel.integralEnd` that keeps it.
* `New.Patching.BaseLevel.heckeAlgebra`, `New.Patching.BaseLevel.heckeAction`: the functions whose
  operator keeps integral forms, and their action; `New.Patching.BaseLevel.isClosed_heckeAlgebra`:
  they form a closed set for the product topology on functions from systems to `PadicAlgCl ℓ`.
* `New.Patching.BaseLevel.localOperators`: the operators that come from translations at one place
  `w j`. They commute with the Hecke algebra.
* `New.Patching.BaseLevel.residueRep`: the action of the groups `GL_N` over the residue fields,
  `N = |n|`; its fixed forms are those of base level
  (`New.Patching.BaseLevel.mem_formsOfLevel_empty_iff_residueRep_fixed`).
* `New.Patching.BaseLevel.exists_higman_operator`: for a finite group `Δ` embedded in the product of
  the groups `GL_N` over the residue fields at the places `w j` (all off level), an operator `Ψ`
  with `∑ g⁻¹ Ψ g = c`.

Notions from other files:
* `New.levelOf`: The elements of K₀ = `stdLevel E n` whose reductions modulo the places w_i lie in a
  subgroup H of ∏_i GL_n(k_{w_i}); for H = ⊥ this is the principal level at these places.
* `New.Space.forms`: Algebraic modular forms of weight κ on a definite space V: functions f on G_f
  with open right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `New.Space.weightRep`.
* `New.Patching.Isotypic`: An isotypic space of forms: for a system t of Hecke eigenvalues at the
  finite places, the forms that are Hecke eigenforms with eigenvalues t at almost all places.
* `New.Patching.localFormRep`: The action of GL_N(E_w), N = |n|, on forms at a split place w.

## Relation to the literature

Known result: Taylor–Wiles freeness at auxiliary primes, up to the orders of the stabilisers. Here
the setting is integral forms of principal level on a definite unitary group, with any finite
subgroup of the product of the finite general linear groups at the auxiliary places. Freeness holds
only up to a fixed integer and is expressed as one Higman operator. Source: Taylor–Wiles, Ann. Math.
141 (1995); Clozel–Harris–Taylor, Publ. IHES 108 (2008), §3.
-/

noncomputable section

/-!
## Auxiliary places, base level and integral forms

* `New.Patching.TaylorWilesPlaces`, `New.Patching.BaseLevel`: the auxiliary places and the base
  data.
* `New.Patching.BaseLevel.ellIntegralForms`, `New.Patching.BaseLevel.formsOfLevel`,
  `New.Patching.BaseLevel.integralEnd`: the integral forms, the forms of level `L`, and the
  endomorphisms of the latter that keep integral forms.
* `New.Patching.BaseLevel.Eigensystem`, `New.Patching.BaseLevel.IsOffLevel`: the systems of
  eigenvalues that occur, and the places at which all of them have their eigenvalues.
-/

namespace New.Patching

open _root_.GRHReadable.New.Gf _root_.NumberField _root_.Module _root_.Algebra _root_.NormedField

variable {ℓ : ℕ} (E J : Type)
  {n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  (V : Space E n 1) (κ : Weight E) (m : ℕ)

variable {E J}

/-! ### The base level and deeper levels -/

variable {V κ m} {D : BaseLevel V κ m} (L : J → FinPlace E)

namespace BaseLevel

/-- The forms of the base level, with no auxiliary places, are forms of every level `L`. -/
lemma formsOfLevel_base_le : D.formsOfLevel ![] ≤ D.formsOfLevel L := by
  -- The principal level at the places `L` lies in the level of the empty family of places.
  have h_le : (levelOf L ⊥ : Subgroup (Gf E n)) ≤ levelOf (![] : Fin 0 → FinPlace E) ⊥ :=
    -- The product of the groups over the empty family is trivial.
    fun g hg ↦ mem_levelOf.mpr
      ⟨levelOf_le_stdLevel hg, Subgroup.mem_bot.mpr (Subsingleton.elim _ _)⟩
  exact inf_le_inf_left D.forms (levelSpace_anti h_le)

end BaseLevel

end New.Patching

/-!
## Scalar action of systems and the integral Hecke algebra

For base data `D` (`New.Patching.BaseLevel`) and finitely many places `L`,
`New.Patching.BaseLevel.formsOfLevel` is the space of forms in `V.forms κ` with two properties. At
`D.places` they satisfy the level condition of `D`. Off `D.places` and its conjugates they have
principal level at `L` and maximal level elsewhere.

* The space has finite dimension and is spanned by its isotypic parts
  (`New.Patching.BaseLevel.formsOfLevel_le_of_eigensystem`), so operators can be compared there
  (`New.Patching.BaseLevel.formEnd_ext`).
* The space has only finitely many systems, and almost every place is off the level
  (`New.Patching.BaseLevel.eventually_isOffLevel`).
* `New.Patching.BaseLevel.diagOp`, `New.Patching.BaseLevel.systemAction`: a function `t` from
  systems to `PadicAlgCl ℓ` acts on the part `x` by the scalar `ιℓ.symm (t x)`.
-/

/-!
## Operators at the auxiliary places

Fix base data `D : New.Patching.BaseLevel` (a type of forms at a finite set of places, a multiple
`c` of the orders of all stabilisers) and auxiliary split places `w j` given by
`Q : New.Patching.TaylorWilesPlaces`.
-/

section AuxPlaceOperators

namespace New.Patching.BaseLevel

open _root_.Pi _root_.Fintype _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Algebra _root_.GRHReadable.New.Gf _root_.GRHReadable.New.stdLevel _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MulAction _root_.Module

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E : Type} [Field E] [CMType E] {n : Type} [Fintype n] [DecidableEq n]
  {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] {ν c : ℕ}
  (D : BaseLevel V κ c) [Algebra E Ω]
  (Q : TaylorWilesPlaces E J (ℓ ^ ν)) (j : J)

/-! ### Operators at one place and the action of the finite groups -/

variable {D Q j}

private lemma residueRep_apply_coe (g : ∀ j : J, GL (Fin (card n)) (ResField (Q.place j)))
    (y : ↥(formsOfLevel Q.place)) :
    ((D.residueRep Q g).val y : V.forms κ) =
      D.repOff (liftResidue ((reindexResidueGL Q).toMonoidHom g)) y :=
  rfl

/-- A form of principal level at the auxiliary places has the maximal level `stdLevel` off
`D.places` and its conjugates exactly when it is fixed by the group ∏_j GL_N(k_{w_j}), N = |n|. -/
lemma mem_formsOfLevel_empty_iff_residueRep_fixed {y : ↥(formsOfLevel Q.place)} :
    ↑y ∈ D.formsOfLevel ![] ↔
      ∀ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), (D.residueRep Q g).val y = y := by
  obtain ⟨hy_Y, hy_level⟩ := Submodule.mem_inf.1 y.prop
  refine ⟨fun hy g ↦ Subtype.ext ?_, fun hy ↦ ⟨hy_Y, ?_⟩⟩
  · -- `D.residueRep Q g` acts through an element `k` of `stdLevel`, which is in the level of no
    -- places and so fixes a form of base level
    have hk_level : (liftResidue ((reindexResidueGL Q).toMonoidHom g) : Gf E n) ∈ levelOf ![] ⊥ :=
      mem_levelOf.2 ⟨(liftResidue _).prop, Subgroup.mem_bot.2 (funext nofun)⟩
    simpa [residueRep_apply_coe] using
      mem_levelSpace.1 (Submodule.mem_inf.1 hy).2 ⟨_, hk_level⟩
  · -- an element `k` of `stdLevel` acts on `y` as its reduction at the auxiliary places does
    rintro ⟨_, k, hk, rfl⟩
    have h_red : (D.residueRep Q ((reindexResidueGL Q).symm (reduceFamily Q.place k))).val y =
      D.repOff k y :=
      apply_liftResidue_eq (χ := 1) ⟨_, hy_level⟩ k ((reindexResidueGL Q).right_inv _).symm
    simpa [hy] using h_red.symm

/-- An operator at `w j` commutes with the operator of every element t of the Hecke algebra. -/
lemma localOperators.commute_heckeAction {a : integralEnd Q.place} (ha : a ∈ D.localOperators Q j)
    (t : heckeAlgebra Q.place) :
    Commute (heckeAction t) a := by
  -- test on forms `y` of one system `x`: `a` keeps these, and `heckeAction t` acts on them by a
  -- scalar
  obtain ⟨b, hb⟩ := ha
  refine Subtype.ext (formEnd_ext fun x y hy ↦ Subtype.ext ?_)
  have hby : b.val y ∈ (x : Isotypic V κ).val := Isotypic.map_mem b.prop hy
  simp [BaseLevel.heckeAction, systemAction, diagOp_apply _ x, hb, hy, hby]

/-! ### Auxiliary places off the level

In the results below, the hypothesis `hQ`, where it is assumed, says that every place `w j` is off
the base level: `w j` and its conjugate are not in `D.places`, `w j` is not above `ℓ`, and the forms
of base level in each system have its eigenvalues at `w j` (`New.Patching.BaseLevel.IsOffLevel`).
-/

/-- Let the places `w j` be off the base level. For an integral matrix `k` at `w j`, its reduction
placed at the index `j` acts on a form `y` of principal level as `k` does in the representation
`New.Patching.localFormRep` of GL_N(E_{w j}) on forms. -/
lemma residueRep_mulSingle [DecidableEq J] (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (k : localIntGL (Fin (card n)) (Q.place j)) (y : ↥(formsOfLevel Q.place)) :
    ((D.residueRep Q (Pi.mulSingle j (reduceGL k))).val y).val =
      localFormRep V κ (Q.apart.star_ne j j) k y := by
  -- `k'` is `k` with indices in `n`; `x` has component `k'` at `w j` and is `1` off `w j` and
  -- its conjugate, so `D.repOff` does not cut it
  have hk'_int : (reindexGL (equivFin n)).symm (k : GL (Fin (card n)) (LocField (Q.place j))) ∈
      localIntGL n (Q.place j) := by
    obtain ⟨m, hm⟩ := k.prop
    exact ⟨reindexGL (equivFin n).symm m, by rw [← hm]; rfl⟩
  let k' : localIntGL n (Q.place j) := ⟨(reindexGL (equivFin n)).symm k, hk'_int⟩
  let x : stdLevel E n := ⟨ofSplitPlace (Q.apart.star_ne j j) k', by simp⟩
  have x_red : reduceFamily Q.place x = reindexResidueGL Q (mulSingle j (reduceGL k)) :=
    (reduceFamily_ofSplitPlace j k').trans (Function.update_eq_iff.2 (by aesop))
  obtain ⟨h_w_notMem, h_star_w_notMem, -, -⟩ := hQ j
  have x_off : (x : Gf E n) ∈ trivialOn n D.places :=
    supportedOn_compl.le (supportedOn_mono (by simp [h_w_notMem, h_star_w_notMem])
      (ofSplitPlace_mem_supportedOn _ _))
  calc _ = D.repOff x y :=
        apply_liftResidue_eq (χ := 1) ⟨_, (Submodule.mem_inf.1 y.prop).2⟩ x x_red
    _ = V.formTranslation κ x y := by rw [repOff_eq_of_mem_trivialOn _ x_off]

/-- Let the places `w j` be off the base level. An element `g` of GL_N(k_{w j}), placed at the
index `j`, acts by an operator at `w j`. -/
lemma residueRep_mem_localOperators [DecidableEq J] (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (g : GL (Fin (card n)) (ResField (Q.place j))) :
    D.residueRep Q (Pi.mulSingle j g) ∈ D.localOperators Q j := by
  -- `g` is the reduction of an integral `k`, and acts as the translation by `k` at `w j`
  obtain ⟨k, rfl⟩ := reduceGL_surjective g
  exact ⟨⟨localFormRep V κ (Q.apart.star_ne j j) k, subset_adjoin ⟨_, by simp, rfl⟩⟩,
    residueRep_mulSingle hQ k⟩

/-- Let `Γ`, `K` be subgroups of `G`, let `π` map `K` and let `ψ` embed a finite group `Δ` into
`H`, and let `c` be a multiple of the orders of all the groups `classAut Γ K g` = Γ ∩ gKg⁻¹. Then
there are weights `u q d` in ℕ, for `q` in `G ⧸ Γ` and `d` in `Δ`, such that
`u (y⁻¹ • q) 1 = u q d` whenever `y` in `K` has `π y = ψ d⁻¹`, and the weights `u q d` add up to
`c` over `d` for each `q`. -/
lemma exists_orbit_weight {G H Δ : Type*} [Group G] [Group H] [Group Δ] [Fintype Δ]
    {Γ K : Subgroup G} (π : K →* H) {ψ : Δ →* H} (hψ : Function.Injective ψ) {c : ℕ}
    (h_aut : ∀ g : G, Nat.card (classAut Γ K g) ∣ c) :
    ∃ u : G ⧸ Γ → Δ → ℕ,
      (∀ (q : G ⧸ Γ) (y : K) (d : Δ), π y = ψ d⁻¹ → u (y⁻¹ • q) 1 = u q d) ∧
      ∀ q : G ⧸ Γ, ∑ d : Δ, u q d = c := by
  classical
  -- The preimage of `ψ.range` in `K` acts on `G ⧸ Γ`. Choose `x q` that moves `q` to the chosen
  -- point of its orbit, and let `A q` be the image of the stabiliser of that point. The weight is
  -- `c / #(ψ⁻¹ (A q))` on the coset of the `d` with `π (x q) / ψ d ∈ A q`, and `0` elsewhere.
  have h_out : ∀ a : G ⧸ Γ, orbitRel (comap π ψ.range) (G ⧸ Γ) ⟦a⟧.out a :=
    Quotient.mk_out (s := orbitRel (ψ.range.comap π) (G ⧸ Γ))
  choose x hx using h_out
  let A (q : G ⧸ Γ) : Subgroup H := (stabilizer K ((x q).val • q)).map π
  refine ⟨fun q d ↦ if π (x q) / ψ d ∈ A q then c / card ((A q).comap ψ) else 0, fun q y d hy ↦ ?_,
    fun q ↦ ?_⟩
  · -- `y⁻¹ • q` and `q` lie in one orbit, so they have the same chosen point
    have h_point : (x (y⁻¹ • q)).val • y⁻¹ • q = (x q).val • q := by
      simp only [← Subgroup.smul_def, hx]
      have hy_mem : y ∈ comap π ψ.range := ⟨d⁻¹, hy.symm⟩
      exact congrArg Quotient.out (Quotient.sound ⟨(⟨y, hy_mem⟩ : comap π ψ.range)⁻¹, rfl⟩)
    have h_stab_mem :
        (↑(x (y⁻¹ • q)) * y⁻¹ / ↑(x q) : K) ∈ stabilizer K ((x q).val • q) := by
      simp [mul_smul, h_point, division_def]
    have h_mem : π (x (y⁻¹ • q) * y⁻¹ / x q) ∈ A q := mem_map_of_mem π h_stab_mem
    simp [hy, h_point, A, ← mul_mem_cancel_left (y := π (x q) / ψ d) h_mem]
  · -- the stabiliser of the point `g Γ` in `K` embeds in `classAut Γ K g⁻¹` by conjugation
    have h_stab (p : G ⧸ Γ) : Nat.card (stabilizer K p) ∣ c := by
      obtain ⟨g, rfl⟩ : ∃ a : G, (a : G ⧸ Γ) = p := QuotientGroup.mk_surjective p
      let f : K →* G := (MulAut.conj g⁻¹).toMonoidHom.comp K.subtype
      have h_le : stabilizer K (g : G ⧸ Γ) ≤ (classAut Γ K g⁻¹).comap f := fun k hk ↦ by
        simpa [f, classAut, mul_assoc] using QuotientGroup.eq.mp hk.symm
      calc _ ∣ Nat.card ((classAut Γ K g⁻¹).comap f) := card_dvd_of_le h_le
        _ ∣ Nat.card (classAut Γ K g⁻¹) := card_comap_dvd_of_injective _ f (by simp [f])
        _ ∣ c := h_aut g⁻¹
    have h_dvd : Nat.card ((A q).comap ψ) ∣ c :=
      calc Nat.card ((A q).comap ψ)
        _ ∣ Nat.card (A q) := (A q).card_comap_dvd_of_injective _ hψ
        _ ∣ Nat.card (stabilizer K ((x q).val • q)) := (stabilizer K _).card_map_dvd π
        _ ∣ c := h_stab _
    -- with `ψ k = π (x q)`, substitute `d⁻¹ * k` for `d`: the coset becomes `ψ⁻¹ (A q)`
    obtain ⟨k, hk⟩ : ∃ k : Δ, ψ k = π (x q) := (x q).prop
    have h_cond (d : Δ) : π (x q) / ψ ((Equiv.divLeft k).symm d) ∈ A q ↔ d ∈ (A q).comap ψ := by
      simp [← hk]
    rw [← (Equiv.divLeft k).symm.sum_comp]
    simp_rw [h_cond]
    -- the weight `c / #(ψ⁻¹ (A q))` is summed over `ψ⁻¹ (A q)`, which has order dividing `c`
    simpa [Finset.sum_ite, Fintype.card_subtype] using Nat.mul_div_cancel' h_dvd

/-- Higman's criterion up to c, for auxiliary places `w j` off the base level: for a finite group Δ
embedded by φ in ∏_j GL_N(k_{w_j}), N = |n|, some operator Ψ on forms of principal level that keeps
the integral forms has ∑_{g∈Δ} g⁻¹Ψg = c, with g acting by `New.Patching.BaseLevel.residueRep` and c
the common multiple of the stabiliser orders fixed in `D`. -/
lemma exists_higman_operator (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    {Δ : Type*} [Group Δ] [Fintype Δ]
    (φ : Δ →* ∀ j : J, GL (Fin (card n)) (ResField (Q.place j))) (hφ : Function.Injective φ) :
    ∃ Ψ : D.integralEnd Q.place, ∑ g : Δ,
      D.residueRep Q (φ g⁻¹) * Ψ * D.residueRep Q (φ g) = c := by
  -- `Ψ` multiplies a form by the weight `g ↦ u g⁻¹ 1` of `exists_orbit_weight`. Conjugated by
  -- `φ d` it multiplies by `u g⁻¹ d`, and these numbers add up to `c`.
  obtain ⟨u, h_shift, h_sum⟩ := exists_orbit_weight (reduceFamily Q.place)
    (ψ := (reindexResidueGL Q).toMonoidHom.comp φ) ((reindexResidueGL Q).injective.comp hφ)
    D.card_aut_dvd
  -- cutting off the components at `D.places` does not change the reductions at the auxiliary places
  have h_cut (x : stdLevel E n) :
      reduceFamily Q.place ⟨_, componentOn_mem_stdLevel (S := (.conjClosure D.places)ᶜ) x.prop⟩ =
        reduceFamily Q.place x :=
    funext fun j ↦ (div_mem_ker_iff _).1 (reduceAt_eq_one_of_atPlace (by simp [forall_and.1 hQ]))
  -- the weight is invariant under the principal level
  have h_inv (q : Gf E n ⧸ V.Γf) (x : Gf E n) (hx : x ∈ levelOf Q.place ⊥) :
      u (x⁻¹ • q) 1 = u q 1 :=
    h_shift q ⟨x, (mem_levelOf.1 hx).1⟩ 1 (by simpa using (mem_levelOf.1 hx).2)
  -- for `x` in the principal level that fixes `f`, the weighted `f` has at `g x` its value at `g`
  have h_weight_mul (f : Gf E n → WeylIndex n κ.fst → ℂ) (x : Gf E n)
      (hx_stab : ∀ g : Gf E n, f (g * x) = f g) (hx_level : x ∈ levelOf Q.place ⊥) (g : Gf E n) :
      u (x⁻¹ • ↑g⁻¹) 1 • f (g * x) = u ↑g⁻¹ 1 • f g := by
    rw [h_inv ↑g⁻¹ x hx_level, hx_stab g]
  -- multiplication by the weight keeps forms: the weight ignores rational points, and the product
  -- is fixed by the stabiliser of `f` intersected with the principal level, which is open
  let T : End ℂ (V.forms κ) :=
    .restrict ((fun g : Gf E n ↦ u ↑g⁻¹ 1) • 1) fun f hf ↦
      ⟨(rightStabilizer _ ⊓ levelOf Q.place ⊥).isOpen_mono
          (fun x hx g ↦ h_weight_mul f x hx.left hx.right g) (.and hf.left isOpen_levelOf),
        by simp [hf.right _, -nsmul_eq_mul]⟩
  have h_comm (k : Gf E n) (hk : k ∈ levelOf Q.place ⊥) : Commute (V.formTranslation κ k) T := by
    refine LinearMap.ext fun f ↦ Subtype.ext (funext fun g ↦ ?_)
    -- at `g` the sides are the weights at `g k` and at `g` times `f (g k)`; they agree by `h_inv`
    exact congrArg (fun w : ℕ ↦ w • (f : Gf E n → WeylIndex n κ.fst → ℂ) (g * k)) (h_inv ↑g⁻¹ k hk)
  -- so `T` keeps the type at `D.places` and the principal level
  have hT : ∀ f ∈ D.formsOfLevel Q.place, T f ∈ D.formsOfLevel Q.place := by
    intro f hf
    obtain ⟨hf_Y, hf_level⟩ := Submodule.mem_inf.1 hf
    refine ⟨D.map_mem_forms T (fun k ↦ h_comm _ ?_) hf_Y, map_mem_levelSpace_of_commute hf_level ?_⟩
    · -- the part of `k` at `D.places` is trivial at the places `w j`, which are off `D.places`
      exact inf_trivialOn_le_levelOf ⟨componentOn_mem_stdLevel k.prop, by simp [forall_and.1 hQ]⟩
    · rintro ⟨_, x, hx, rfl⟩
      exact h_comm _ ⟨_, (h_cut x).trans hx, rfl⟩
  -- at `g`, `T f` agrees with an integer multiple of `f`, so `T` keeps the integral forms
  use ⟨T.restrict hT, fun f hf g ↦ nsmul_mem hf (u ↑g⁻¹ 1) g⟩
  ext y g i
  -- evaluate at `y`, `g`, `i`, write `c` as `∑ d, u g⁻¹ d`, and compare term by term
  let f : Gf E n → WeylIndex n κ.fst → ℂ := (y : V.forms κ)
  suffices h_terms : ∑ d : Δ,
      (((D.residueRep Q (φ d⁻¹)).val (T.restrict hT ((D.residueRep Q (φ d)).val y)) : V.forms κ) :
        Gf E n → WeylIndex n κ.fst → ℂ) g i = ∑ d : Δ, u ↑g⁻¹ d • f g i by
    simpa [f, ← h_sum ↑g⁻¹, -CharP.cast_eq_zero] using h_terms
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have h_cancel : D.residueRep Q (φ d⁻¹) * D.residueRep Q (φ d) = 1 := map_mul_eq_one _ (by simp)
  -- `D.residueRep Q (φ d⁻¹)` translates by `k`, the part off `D.places` of a lift of `φ d⁻¹`; this
  -- turns the weight into `u g⁻¹ d`
  let k : stdLevel E n := ⟨_, componentOn_mem_stdLevel (S := (.conjClosure D.places)ᶜ)
    (liftResidue (((reindexResidueGL Q).toMonoidHom.comp φ) d⁻¹)).prop⟩
  have h_weight : u (k⁻¹ • ↑g⁻¹) 1 = u ↑g⁻¹ d :=
    h_shift ↑g⁻¹ k d ((h_cut _).trans (reduceFamily_liftResidue _))
  -- by definition of `T` the left side is the weight at `g k` times the value of the composite
  calc _ = u (k⁻¹ • ↑g⁻¹) 1 • ((((D.residueRep Q (φ d⁻¹) * D.residueRep Q (φ d)).val y :
          V.forms κ) : Gf E n → WeylIndex n κ.fst → ℂ) g i) := rfl
    _ = u ↑g⁻¹ d • f g i := by
      rw [h_weight, h_cancel]
      rfl

end New.Patching.BaseLevel

end AuxPlaceOperators

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.OnePrime
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Norms, logarithms and first-order deformations of the norm

The algebra behind the family of operators at the auxiliary places. A finite group maps to a ring
`R`, and a congruence `a ≡ b` is an equality `σ a = σ b` after a ring map `σ`. The file treats the
norm `Nm` (the sum of the group elements), the coefficients of a product of first-order deformations
`Nm j + α j ∂ j` of the norms `Nm j` of the factors of a product group (the `α j` are variables
and `∂ j ∈ R`), the first entry on the stabiliser of a line in `GL_N`, and logarithms, that is,
norms weighted by a homomorphism to `ℤ/m`.

## Main definitions and results

* `New.Patching.familyCoeff`, `New.Patching.exists_empty_eq_sum_and_insert_eq_mul`: the coefficients
  of `∏ (Nm j + α j ∂ j)` and their properties.
* `New.Patching.map_top_coeff_mul_C_sub_X_mul_C_eq_zero`,
  `New.Patching.exists_map_pow_mul_family_eq_mul_norm`: this product times any multiple of
  `t - α j r` has top coefficient `≡ 0` when `Nm j t = 0` and `∂ j t ≡ Nm j r`, and suitable
  multiples of the coefficients factor through the norm.
* `New.Patching.transfer_firstEntry`: over a finite field, the transfer to `GL_N` of the first entry
  on the stabiliser of a line is the determinant.
* `New.Patching.map_cosetNorm_mul_weightedSum_mul_cosetNormInv`,
  `New.Patching.map_sub_one_mul_weightedSum_valMinAbs`,
  `New.Patching.exists_map_valMinAbs_mul_sub_one`: three congruences for logarithms.
* `New.Patching.map_valMinAbs_eq_zero_of_shift`: a map on weights that kills all differences
  `f (· - k) - f` kills the logarithm modulo `m / (2 k)`.
* `New.Patching.cosetDerivative`, `New.Patching.exists_map_nsmul_mul_sub_one_eq_sum_mul`: the
  operator `∂` built from a logarithm on a subgroup; `n ∂ (g - 1)` is congruent to a multiple of the
  norm.

Notions from other files:
* `New.LocField w`, `New.LocInt w`, `New.ResField w`: for a finite place `w` of a number field, the
  completion `E_w`, its ring of integers `O_w` and its residue field, which has `w.q` elements.
* `New.localIntGL n w`: the subgroup `GL_n(O_w)` of `GL_n(E_w)`.
-/

/-!
## Congruences, norms and the family
-/

section NormsAndFamily

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Subgroup.IsComplement _root_.MulAction _root_.Subgroup.leftTransversals _root_.ZMod

namespace New.Patching

universe u

section Congruence

variable {R S : Type*} [Ring R] [Ring S] {σ : R →+* S} {m k : ℕ}

/-- Let `R` be an `O`-algebra that has no `k`-torsion, and let `μ ∈ O` satisfy `k μ = m`. There is a
ring map `σ` on `R` that is a reduction modulo `m / k` (it kills `x` if `k x ∈ m R`) and whose
kernel lies in `μ R`. -/
lemma exists_isReductionMod {O : Type*} {R : Type u} [CommRing O] [Ring R] [Algebra O R] {μ : O}
    (hμ : (k : O) * μ = (m : O)) (hk : IsSMulRegular R k) :
    ∃ (S : Type u) (_ : Ring S) (σ : R →+* S),
      IsReductionMod σ m k ∧ ∀ a b : R, σ a = σ b → ∃ y : R, a - b = μ • y := by
  -- Take the quotient map `R → R / μ R`.
  let I : Ideal R := Ideal.span {algebraMap O R μ}
  have mem_I (x : R) : x ∈ I ↔ ∃ y : R, x = μ • y := by
    simp only [I, Ideal.mem_span_singleton', ← Algebra.commutes, ← Algebra.smul_def, eq_comm]
  have : I.IsTwoSided := ⟨fun {x} y hx ↦ by
    obtain ⟨x', rfl⟩ : ∃ x' : R, x = μ • x' := (mem_I x).1 hx
    exact (mem_I _).2 ⟨x' * y, smul_mul_assoc μ x' y⟩⟩
  refine ⟨R ⧸ I, inferInstance, Ideal.Quotient.mk I, fun x y hxy ↦ ?_,
    fun a b hab ↦ (mem_I _).1 (Ideal.Quotient.eq.1 hab)⟩
  have k_smul : k • x = k • μ • y := by
    rw [hxy, ← Nat.cast_smul_eq_nsmul O m, ← Nat.cast_smul_eq_nsmul O k, smul_smul, hμ]
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((mem_I x).2 ⟨y, hk k_smul⟩)

end Congruence

end New.Patching

end NormsAndFamily

/-!
## The first entry on the stabiliser of a line

The transfer of the first entry over a finite field; then the first entry and the determinant of
the reduction of an integral matrix, and the logarithm on the residue units.
-/

/-!
## Logarithms
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.TiedTraces
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tied traces and the dictionary at one auxiliary place

Forms of the base data `D` are taken at principal level at the auxiliary places `Q.place j`. Each
isotypic space `x` has a Galois representation `N x`. This is the twist of `x.galRep` by a character
`a` that is trivial at the tame generators. This file shows that the coefficients of the
characteristic polynomials of the `N x` lie in the Hecke algebra, and so does the indicator function
of the systems congruent to a given one. It defines traces as members of the Hecke algebra, and the
ideal of the tied relations. At one place it gives the dictionary between Galois elements and
operators on forms: the tame generator acts as a diamond operator, and the Frobenius element acts
through the polynomial `p(Ũ)` in a normalised Hecke operator.

## Main definitions and results

* `New.Patching.BaseLevel.charpoly_coeff_mem_heckeAlgebra`,
  `New.Patching.BaseLevel.exists_indicator_isCongruent`: the coefficients of characteristic
  polynomials, and the indicator function of the systems congruent to a given one, lie in the Hecke
  algebra.
* `New.Patching.BaseLevel.traceElement`, `New.Patching.BaseLevel.tiedIdeal`: traces as members of
  the Hecke algebra, and the ideal generated by the traces of the tied relations.
* `New.Patching.BaseLevel.tameTrace_smul_eq_diamond_sub_one`,
  `New.Patching.BaseLevel.tameTrace_smul_eq_aevalHecke`: operators on forms for the tame generator
  and for Frobenius.

Notions from other files:
* `New.Patching.BaseLevel.formsOfLevel`: the forms of the type fixed by `D` that have principal
  level at the places `L j` and maximal level at other places off `D.places` and its conjugate. The
  empty family `L = ![]` gives the base level.
* `New.Patching.BaseLevel.Eigensystem`, `New.Patching.BaseLevel.IsOffLevel`: the systems of level
  `L`, that is, the isotypic spaces (`New.Patching.Isotypic`, spaces of forms with given Hecke
  eigenvalues at almost all places) that contain a nonzero form of level `L`. For such an `x`,
  `(x : Isotypic V κ).val` is the space of forms. `w` is off level `L` if it lies off `D.places`,
  its conjugate and `ℓ`, and the forms of level `L` in each system are Hecke eigenforms at `w`.
* `New.Patching.BaseLevel.integralEnd`, `New.Patching.BaseLevel.localOperators`: the endomorphisms
  of the forms of level `L` that preserve the integral forms, and those among them that come from
  integral combinations of translations supported at `Q.place j` and its conjugate.
* `New.Patching.BaseLevel.heckeAlgebra`, `New.Patching.BaseLevel.heckeAction`: the `ℓ`-adic
  functions `t` on systems such that scaling each system `x` by `ιℓ.symm (t x)` preserves the
  integral forms, and the operator that such a function defines.
* `New.Patching.weightedSum`: `weightedSum ρ ind g = ∑ γ, g (ind γ) • ρ γ` for `g : ZMod m → ℤ`.

## Relation to the literature

See `New.Congruences.FirstOrder.AuxiliaryPrimeTie` for related work.
-/

open _root_.Pi _root_.Fintype _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Nat _root_.Nat _root_.Group _root_.Submodule _root_.ComplexOrder

attribute [local instance low] Fintype.ofFinite

-- Ring homomorphisms are additive and multiplicative: the direct instances are tried first.
attribute [local instance 1100] RingHomClass.toAddMonoidHomClass MonoidHomClass.toMulHomClass

namespace New.Patching.BaseLevel

set_option synthInstance.maxHeartbeats 200000

section BaseData

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν))

omit [Nonempty n] in
/-- If the auxiliary places `w j = Q.place j` are off the base level, the Hecke algebra commutes
with `D.residueRep Q`, the action of `∏ GL_n(𝔽_{w j})` on the forms of principal level. -/
lemma commute_heckeAction_residueRep (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd]
    [WeilData E] (s : D.heckeAlgebra Q.place)
      (g : ∀ j : J, GL (Fin (card n)) (ResField (Q.place j))) :
    Commute (heckeAction s) (D.residueRep Q g) := by
  -- The elements that commute with `s` form a submonoid that contains each factor.
  suffices g ∈ (Submonoid.centralizer {heckeAction s}).comap (D.residueRep Q) by
    simpa [Submonoid.mem_centralizer_iff, commute_iff_eq] using this
  refine Submonoid.pi_mem_of_mulSingle_mem g fun j ↦ ?_
  simpa [Submonoid.mem_centralizer_iff, commute_iff_eq] using
    localOperators.commute_heckeAction (residueRep_mem_localOperators hQ (g j)) s

/-! ### The Hecke algebra: characteristic polynomials, traces and the tied relations -/
section Traces

variable {N : Isotypic V κ → GalRep ℓ E n} {L : J → FinPlace E} [V.IsStd] [WeilData E]
  {a : Gal(Ω/E) →* EllAdicIntegers}

open _root_.GRHReadable.Finset _root_.Finset in
omit [DecidableEq J] in
/-- If `N` is the twist of the Galois representations by `a` (`IsGalRepTwist`) and the
characteristic polynomials of `N x` are integral for all systems `x` of level `L`, then the
indicator function of the systems congruent to `π` lies in the Hecke algebra. A case of the
decomposition of a finite algebra over a henselian local ring as a product of local rings (Stacks,
Tag 04GG), in which the idempotent of one congruence class is written down. -/
lemma exists_indicator_isCongruent (hN : IsGalRepTwist N a)
    (h_int : ∀ (x : D.Eigensystem L) (g : Gal(Ω/E)) (i : ℕ), ‖(N x g).val.charpoly.coeff i‖ ≤ 1)
    (π : Isotypic V κ) :
    ∃ A : D.heckeAlgebra L,
      (∀ x : D.Eigensystem L, IsCongruent N x π → A.val x = 1) ∧
      ∀ x : D.Eigensystem L, ¬IsCongruent N x π → A.val x = 0 := by
  -- For each `x'` not congruent to `π` choose a coefficient with incongruent values at `x'` and
  -- `π`, and subtract it from its value at `x'`. The product `sepProd` of these differences
  -- vanishes at all `x'` and has norm at least `1` at each congruent `x`. The indicator is
  -- `1 - ∏ (1 - sepProd / sepProd x)`.
  have separate (x' : {x : D.Eigensystem L // ¬IsCongruent N x.1 π}) : ∃ u : D.heckeAlgebra L,
      u.1 x'.1 = 0 ∧ ∀ x : D.Eigensystem L, IsCongruent N x.1 π → 1 ≤ ‖u.1 x‖ := by
    obtain ⟨g, i, h_far⟩ : ∃ (g : Gal(Ω/E)) (i : ℕ),
        1 ≤ ‖(N x'.1.1 g).1.charpoly.coeff i - (N π g).1.charpoly.coeff i‖ := by
      simpa [IsCongruent] using x'.2
    let b : EllAdicIntegers := ⟨(N x'.1.1 g).1.charpoly.coeff i, h_int x'.1 g i⟩
    let val : D.heckeAlgebra L :=
      ⟨fun x ↦ (N x.1 g).1.charpoly.coeff i, charpoly_coeff_mem_heckeAlgebra hN g i⟩
    have h_apart (x : D.Eigensystem L) (hx : IsCongruent N x.1 π) :
        1 ≤ ‖(N x'.1.1 g).1.charpoly.coeff i - (N x.1 g).1.charpoly.coeff i‖ := by
      by_contra! h_near
      refine h_far.not_gt ?_
      rw [← sub_add_sub_cancel _ ((N x.1 g).1.charpoly.coeff i)]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h_near (hx g i))
    exact ⟨algebraMap EllAdicIntegers (D.heckeAlgebra L) b - val, sub_self _, h_apart⟩
  choose u u_zero u_unit using separate
  let sepProd : D.heckeAlgebra L := ∏ x', u x'
  have h_zero (x : D.Eigensystem L) (hx : ¬IsCongruent N x.1 π) : sepProd.1 x = 0 := by
    simpa [sepProd] using prod_eq_zero (mem_univ ⟨x, hx⟩) (u_zero _)
  have h_unit (x : D.Eigensystem L) (hx : IsCongruent N x.1 π) : 1 ≤ ‖sepProd.1 x‖ := by
    simpa [sepProd] using Finset.one_le_prod fun x' _ ↦ u_unit x' x hx
  let Cong : Type := {x : D.Eigensystem L // IsCongruent N x.1 π}
  let inv (x : Cong) : EllAdicIntegers :=
    ⟨(sepProd.1 x.1)⁻¹, (norm_inv _).trans_le (inv_le_one_of_one_le₀ (h_unit x.1 x.2))⟩
  let A : D.heckeAlgebra L := 1 - ∏ y : Cong, (1 - inv y • sepProd)
  have A_apply (x : D.Eigensystem L) :
      A.1 x = 1 - ∏ y : Cong, (1 - (sepProd.1 y.1)⁻¹ * sepProd.1 x) := by
    simp [A, inv]
    rfl
  refine ⟨A, fun x hx ↦ ?_, fun x hx ↦ by simp [A_apply, h_zero x hx]⟩
  rw [A_apply, prod_eq_zero (mem_univ (⟨x, hx⟩ : Cong))
    (by simp [norm_pos_iff.1 (one_pos.trans_le (h_unit x hx))]), sub_zero]

/-! ### One place: the dictionary between Galois elements and operators on forms -/

end Traces

end BaseData

end New.Patching.BaseLevel
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.AuxiliaryPrimeTie
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The family of operators at the auxiliary places

Forms of the base data `D` are taken at principal level at the auxiliary places `Q.place j`. Each
isotypic space `x` has a Galois representation `N x`. This is the twist of `x.galRep` by a character
`a` that is trivial at the tame generators. This file builds the first-order term `∂` at one place.
It then builds the family `∏ (Nm j + α j ∂ j)` that kills the ideal of the tied relations. Finally
it shows that the top coefficient of Ribet's element clears the denominator of the projection to the
lifts.

## Main definitions and results

* `New.Patching.BaseLevel.exists_mul_traceElement_tameGenerator_eq_frob`: the first-order term `∂`
  at one place.
* `New.Patching.BaseLevel.exists_deformed_norm_family`: the family `∏ (Nm j + α j ∂ j)`, with `Nm j`
  the sum over `GL_n` of the residue field of `Q.place j` and `α j` variables, kills the ideal of
  the tied relations and, up to powers of a Hecke operator `δ`, factors through the base level; both
  hold modulo `ℓ ^ ν / (2 n!)`.
* `New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForms`,
  `New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForms`: the top coefficient of Ribet's
  element clears the denominator of the projection to the lifts.

Notions from other files:
* `New.Patching.BaseLevel.formsOfLevel`, `New.Patching.BaseLevel.Eigensystem`: the forms of the type
  fixed by `D` that have principal level at the places `L j` and maximal level at the other places
  off `D.places` and its conjugate. The empty family `L = ![]` gives the base level. Systems of
  level `L` are the isotypic spaces (`New.Patching.Isotypic`, spaces of forms with given Hecke
  eigenvalues at almost all places) that contain a nonzero form of level `L`.
* `New.Patching.BaseLevel.integralEnd`, `New.Patching.BaseLevel.localOperators`: the endomorphisms
  of the forms of level `L` that preserve the integral forms, and those among them that come from
  integral combinations of translations supported at `Q.place j` and its conjugate.
* `New.Patching.BaseLevel.heckeAlgebra`, `New.Patching.BaseLevel.heckeAction`: the `ℓ`-adic
  functions `t` on systems such that scaling each system `x` by `ιℓ.symm (t x)` preserves the
  integral forms, and the operator that such a function defines.
* `New.Patching.BaseLevel.traceElement` (in `New.Congruences.FirstOrder.TiedTraces`): the trace
  `x ↦ tr (P(N x h) N x g)` on systems of level `L`, as a member of the Hecke algebra.
* `New.Patching.BaseLevel.tiedIdeal` (in `New.Congruences.FirstOrder.TiedTraces`): the ideal of
  `𝕋[α]` generated by the `ℓ ^ ν tr[g]` and the traces of the tied relations
  `r j = γ j - 1 - α j (φ j - 1) H j (φ j)`.

## Relation to the literature

The norm map from one deep auxiliary level to the base level is deformed in parameters, one per
place, that tie tame inertia to Frobenius. The top coefficient of Ribet's Hecke element, a
polynomial in these parameters, clears the denominator of the projection to lifts up to a known
factor; the orders of the even classes do not enter the bound. Auxiliary tame level and first-order
derivatives in diamond operators occur in the literature in other settings. Related work: Wiles, The
Iwasawa conjecture for totally real fields, 1990; Lecouturier, Mazur–Tate conjecture for prime
conductor, 2019; Dotto–Thorne, Residually reducible representations of rank 2, 2026.

At a suitable Frobenius element, the Hecke polynomial of a weak lift is a full chain of roots times
a factor that is integral once normalised. With the chain lemma this gives, at each added place, an
integral operator on forms under which the tie of inertia to Frobenius holds and weak lifts do not
move. In the literature the chain lemma follows from the spherical unitary dual and Jacquet modules.
Related work: Tadić, Spherical unitary dual of GL(n), 1986; Casselman, Unramified principal series
of p-adic groups I, 1980; Clozel–Harris–Taylor, Automorphy for some l-adic lifts (Lemma 3.1.3,
§3.4), 2008.
-/

open _root_.Pi _root_.Fintype _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Nat _root_.Nat _root_.Group _root_.Submodule _root_.ComplexOrder

attribute [local instance low] Fintype.ofFinite

attribute [local instance 1100] RingHomClass.toAddMonoidHomClass MonoidHomClass.toMulHomClass

namespace New.Patching.BaseLevel

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν)) {N : Isotypic V κ → GalRep ℓ E n}
  [V.IsStd] [WeilData E] {a : Gal(Ω/E) →* EllAdicIntegers}

/-! ### One place: the operator `∂` -/

set_option synthInstance.maxHeartbeats 200000

omit [Nonempty n] [Fintype J] [DecidableEq J] [V.IsStd] [WeilData E] in
lemma integralEnd_mul_apply (s s' : D.integralEnd Q.place) (y : D.formsOfLevel Q.place) :
    (s * s').val y = s.val (s'.val y) := rfl

omit [Nonempty n] [Fintype J] [DecidableEq J] [V.IsStd] [WeilData E] in
lemma isSMulRegular_integralEnd {k : ℕ} (hk : k ≠ 0) :
    IsSMulRegular (D.integralEnd Q.place) k := by
  intro s s' h
  refine Subtype.ext (LinearMap.ext fun y ↦ ?_)
  have h_apply : k • s.val y = k • s'.val y := congr(($h).val y)
  simp only [← cast_smul_eq_nsmul ℂ] at h_apply
  exact smul_right_injective _ (cast_ne_zero.2 hk) h_apply

section

omit [Nonempty n] [V.IsStd] [WeilData E]

/-- Assume that the auxiliary places `Q.place j` are off the level of the base data `D`. Then `c`
times a form of base level `![]` is a norm: an integral operator `Ψ` has `Nm (Ψ y) = c y` for all
such forms `y`, where `Nm` is the sum of the action `residueRep` of the finite group
`∏ GL_n(𝔽_{w j})` and `c` is the common multiple of the stabiliser orders in `D`. -/
lemma exists_norm_apply_eq_smul (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) :
    ∃ Ψ : D.integralEnd Q.place, ∀ y : D.formsOfLevel Q.place, y.val ∈ D.formsOfLevel ![] →
      ((∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g) * Ψ).val y =
        c • y := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : D.integralEnd Q.place, ∑ g,
    D.residueRep Q g⁻¹ * Ψ * D.residueRep Q g = c :=
    exists_higman_operator hQ (.id _) Function.injective_id
  refine ⟨Ψ, fun y hy ↦ ?_⟩
  have fixed (g : ∀ j : J, GL (Fin (card n)) (ResField (Q.place j))) : (D.residueRep Q g).1 y = y :=
    mem_formsOfLevel_empty_iff_residueRep_fixed.1 hy g
  rw [← Equiv.sum_comp (.inv _) (D.residueRep Q)]
  calc _ = (∑ g, D.residueRep Q g⁻¹ * Ψ * D.residueRep Q g).1 y := by simp [fixed]
    _ = c • y := by
        rw [hΨ, SubringClass.coe_natCast, Module.End.natCast_apply]

/-! ### From the top coefficient to the denominator -/

omit [DecidableEq J] in
/-- For `A` and `δ₀` in the Hecke algebra, an integral scalar `n₀` and the constant `c` of the base
data, `δ₀ - n₀` divides `(c² A δ₀) ^ k - (n₀ c²) ^ k A ^ k` in the Hecke algebra. -/
lemma sub_dvd_pow_sub_smul_pow (A δ₀ : D.heckeAlgebra Q.place) (n₀ : EllAdicIntegers) (k : ℕ) :
    δ₀ - algebraMap EllAdicIntegers (D.heckeAlgebra Q.place) n₀ ∣
      (c ^ 2 • (A * δ₀)) ^ k - (n₀ * c ^ 2) ^ k • A ^ k := by
  have h_base : c ^ 2 • (A * δ₀) - (n₀ * c ^ 2) • A =
      (δ₀ - algebraMap EllAdicIntegers (D.heckeAlgebra Q.place) n₀) * c ^ 2 • A := by
    simp only [Algebra.smul_def, map_mul, map_pow, map_natCast, eq_natCast]
    ring
  rw [← _root_.smul_pow]
  exact (Dvd.intro _ h_base.symm).trans (sub_dvd_pow_sub_pow ..)

omit [DecidableEq J] in
/-- Let `A`, `δ₀` and `s` be in the Hecke algebra, which acts on forms through `heckeAction`, and
let `c` be the common multiple of the stabiliser orders in the base data `D`. If `δ₀ y = n₀ y` for
a form `y`, then `(c² A δ₀) ^ i s y = (n₀ c²) ^ i A ^ i s y`. -/
lemma heckeAction_pow_apply {A δ₀ : D.heckeAlgebra Q.place} {n₀ : EllAdicIntegers}
    {y : D.formsOfLevel Q.place} (hy : (heckeAction δ₀).val y = n₀ • y) (i : ℕ)
    (s : D.heckeAlgebra Q.place) :
    (heckeAction ((c ^ 2 • (A * δ₀)) ^ i * s)).val y =
      (n₀ * c ^ 2) ^ i • (heckeAction (A ^ i * s)).val y := by
  obtain ⟨v, hv⟩ := sub_dvd_pow_sub_smul_pow Q A δ₀ n₀ i
  have split : (c ^ 2 • (A * δ₀)) ^ i * s = (n₀ * c ^ 2) ^ i • (A ^ i * s) +
      v * s * (δ₀ - algebraMap _ _ n₀) := by
    rw [eq_add_of_sub_eq hv]
    simp only [Algebra.smul_def]
    ring
  have kill : (heckeAction (v * s * (δ₀ - algebraMap _ _ n₀))).1 y = 0 := by
    simp [map_mul, hy, Algebra.algebraMap_eq_smul_one]
  rw [split, map_add, map_smul, AddMemClass.coe_add, LinearMap.add_apply, kill, add_zero]
  rfl

end

omit [Nonempty n] in
/-- Assume that the auxiliary places are off the level of `D`. Let `Nm` be the sum of the action
`residueRep` of the finite group `∏ GL_n(𝔽_{w j})` and `δ = c² A δ₀`, with `A`, `δ₀` in the Hecke
algebra. If the forms `u`, `l`, `y` satisfy `Nm u = d c l` and `A δ₀ l = n₀ A y`, then
`Nm δ s u = n₀ c² d c A s y` for all `s` in the Hecke algebra. -/
lemma norm_mul_heckeAction_apply (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    {A δ₀ : D.heckeAlgebra Q.place} {n₀ : EllAdicIntegers} {u l y : D.formsOfLevel Q.place} {d : ℕ}
    (hu : (∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g).val u =
      d • c • l)
    (h_proj : (heckeAction (A * δ₀)).val l = n₀ • (heckeAction A).val y)
    (s : D.heckeAlgebra Q.place) :
    ((∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g) *
        heckeAction (c ^ 2 • (A * δ₀) * s)).val u =
      (n₀ * c ^ 2) • d • c • (heckeAction (A * s)).val y := by
  have comm : Commute (heckeAction (c ^ 2 • (A * δ₀) * s)) (∑ g, D.residueRep Q g) :=
    .sum_right _ _ _ fun g _ ↦ commute_heckeAction_residueRep Q hQ _ g
  calc ((∑ g, D.residueRep Q g) * heckeAction (c ^ 2 • (A * δ₀) * s)).1 u
      = (heckeAction (c ^ 2 • (A * δ₀) * s)).1 (d • c • l) := by
        rw [← comm.eq, integralEnd_mul_apply, hu]
    _ = d • c • c ^ 2 • (heckeAction s).1 ((heckeAction (A * δ₀)).1 l) := by
        rw [map_nsmul, map_nsmul, smul_mul_assoc, mul_comm _ s, map_nsmul, map_mul _ s,
          AddSubmonoidClass.coe_nsmul, LinearMap.smul_apply, integralEnd_mul_apply]
    _ = d • c • c ^ 2 • n₀ • (heckeAction (A * s)).1 y := by
        rw [h_proj, LinearMap.map_smul_of_tower, mul_comm A, map_mul, integralEnd_mul_apply]
    _ = (n₀ * c ^ 2) • d • c • (heckeAction (A * s)).1 y := by
        simp only [← cast_smul_eq_nsmul EllAdicIntegers, smul_smul]
        push_cast
        ring_nf

omit [Nonempty n] in
open _root_.GRHReadable.Finset _root_.Finset in
/-- A sum in which only the top term survives. Assume that the auxiliary places are off the level of
`D`, whose common multiple of stabiliser orders is `c`. Let `Nm` be the sum of `residueRep`,
`δ = c² A δ₀`, and let `Y ∅ = δ ^ i`. If `Nm u = d c l`, `A δ₀ l = n₀ A y`, `δ₀ y = n₀ y` and the
Hecke elements `coef S` kill `y` for `S ≠ J`, then `∑ S, Y Sᶜ Nm δ (coef S)` sends `u` to
`(n₀ c²) ^ (i + 1) d c A ^ (i + 1) (coef J) y`. -/
lemma sum_mul_residueRep_apply_eq_smul (h_offLevel : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    {A δ₀ : D.heckeAlgebra Q.place} {n₀ : EllAdicIntegers} {u l y : D.formsOfLevel Q.place}
    {d i : ℕ}
    (hu : (∑ g : (j : J) → GL (Fin (Fintype.card n)) (ResField (Q.place j)),
      D.residueRep Q g).val u = d • c • l)
    (h_proj : (heckeAction (A * δ₀)).val l = n₀ • (heckeAction A).val y)
    (h_lift : (heckeAction δ₀).val y = n₀ • y) {Y : Finset J → D.integralEnd Q.place}
    (Y_empty : Y ∅ = heckeAction (c ^ 2 • (A * δ₀)) ^ i) {coef : Finset J → D.heckeAlgebra Q.place}
    (h_low : ∀ S : Finset J, S ≠ univ → (heckeAction (coef S)).val y = 0) :
    (∑ S : Finset J, Y Sᶜ *
        ((∑ g : (j : J) → GL (Fin (Fintype.card n)) (ResField (Q.place j)), D.residueRep Q g) *
          heckeAction (c ^ 2 • (A * δ₀) * coef S))).val u =
      (n₀ * c ^ 2) ^ (i + 1) • d • c • (heckeAction (A ^ (i + 1) * coef univ)).val y := by
  let δ : D.heckeAlgebra Q.place := c ^ 2 • (A * δ₀)
  let n₁ : EllAdicIntegers := n₀ * c ^ 2
  have term (S : Finset J) :
      (Y Sᶜ * ((∑ g, D.residueRep Q g) * heckeAction (δ * coef S))).1 u =
        n₁ • d • c • (Y Sᶜ).1 ((heckeAction (A * coef S)).1 y) := by
    rw [integralEnd_mul_apply, norm_mul_heckeAction_apply Q h_offLevel hu h_proj,
      LinearMap.map_smul_of_tower, map_nsmul, map_nsmul]
  -- `Y ∅ = δ ^ i` acts as `(n₁ A) ^ i` on `y`.
  have on_y : (Y ∅).1 ((heckeAction (A * coef univ)).1 y) =
      n₁ ^ i • (heckeAction (A ^ (i + 1) * coef univ)).1 y := by
    rw [Y_empty, _root_.pow_succ A, mul_assoc, ← heckeAction_pow_apply Q h_lift,
      map_mul _ (δ ^ i), map_pow, integralEnd_mul_apply]
  have lower_zero (S : Finset J) (_ : S ∈ univ) (hS : S ≠ univ) :
      (Y Sᶜ * ((∑ g, D.residueRep Q g) * heckeAction (δ * coef S))).1 u = 0 := by
    rw [term, map_mul, integralEnd_mul_apply, h_low S hS]
    simp only [map_zero, smul_zero]
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply,
    sum_eq_single_of_mem univ (mem_univ _) lower_zero]
  calc _ = n₁ • d • c • (Y ∅).1 ((heckeAction (A * coef univ)).1 y) := by rw [term, compl_univ]
    _ = n₁ • d • c • n₁ ^ i • (heckeAction (A ^ (i + 1) * coef univ)).1 y := by rw [on_y]
    _ = n₁ ^ (i + 1) • d • c • (heckeAction (A ^ (i + 1) * coef univ)).1 y := by
      rw [smul_comm c, smul_comm d, smul_smul, ← _root_.pow_succ']

open _root_.GRHReadable.Finset _root_.Finset in
/-- The top coefficient `𝒟_J` clears denominators. Assume that the places `Q.place j` are off the
level of `D`, and `N x` is the twist of `x.galRep` by a character `a` that is trivial at the tame
generators. Let `c` be the common multiple of the stabiliser orders in `D`, let `ℓ ^ ν` divide
`q - 1` at each place (part of `Q`), and let `𝔞 ⊆ 𝕋[α]` be the ideal `tiedIdeal` over the Hecke
algebra `𝕋`, generated by the `ℓ ^ ν tr[g]` and `tr[(γ j - 1 - α j (φ j - 1) H j (φ j)) g]` for the
tame generators `γ j` and Frobenius elements `φ j`, where `g` runs over the Galois group and
`tr[g]` is the function `x ↦ tr (N x g)`. Let `𝒟 ∈ 𝕋[α]`, with coefficients `𝒟_S` at
`∏_{j ∈ S} α j`, satisfy `(δ₀ - n₀) 𝒟 ∈ 𝔞`, and suppose that at each `Q.place j`, with residue
field of order `q`, the Hecke polynomial of every system of base level where `A δ₀` does not vanish
is, after scaling by `1 / a(φ j)`, a chain of roots `1, q, …, q ^ (t - 1)`, with `t ≠ 0`, times a
divisor of `H j` (`HasRootChain`). Let `l` be a form of base level with `d l` integral, and let `y`
satisfy `A δ₀ l = n₀ A y`, `δ₀ y = n₀ y` and `𝒟_S y = 0` for `S ≠ J`. If `2 n! (n₀ c²) ^ i₀`
divides `ℓ ^ ν`, where `i₀ = #J + 1`, then `d c A ^ i₀ 𝒟_J y` is integral. In the application `𝒟`
is Ribet's element, `A` is the indicator function of the congruent systems (so `A ^ i₀ = A`), and
`y` is the projection of `l` to the lifts. -/
theorem smul_top_coeff_mem_ellIntegralForms (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {H : J → EllAdicIntegers[X]} {t : ℕ} (ht : t ≠ 0) (A δ₀ : D.heckeAlgebra Q.place)
    (n₀ : EllAdicIntegers)
    (h_chain : ∀ (j : J) (x : D.Eigensystem Q.place), x.val ∈ D.Eigensystem ![] →
      (A * δ₀).val x ≠ 0 →
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((H j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    (h_dvd : (2 * (Fintype.card n)! : ℕ) * (n₀ * c ^ 2) ^ (Fintype.card J + 1) ∣ ℓ ^ ν)
    {𝒟 : MvPolynomial J (D.heckeAlgebra Q.place)}
    (h𝒟 : .C (δ₀ - algebraMap EllAdicIntegers (D.heckeAlgebra Q.place) n₀) * 𝒟 ∈ tiedIdeal Q hN H)
    {l y : D.formsOfLevel Q.place} (hl : l.val ∈ D.formsOfLevel ![]) {d : ℕ}
    (hd : d • l.val ∈ ellIntegralForms)
    (h_proj : (heckeAction (A * δ₀)).val l = n₀ • (heckeAction A).val y)
    (h_lift : (heckeAction δ₀).val y = n₀ • y)
    (h_low : ∀ S : Finset J, S ≠ univ →
      (heckeAction (𝒟.coeff (∑ j ∈ S, .single j 1))).val y = 0) :
    d • c • ((heckeAction (A ^ (Fintype.card J + 1) * 𝒟.coeff (∑ j : J, .single j 1))).val y :
      V.forms κ) ∈ ellIntegralForms := by
  -- Put `δ = c² A δ₀`, `n₁ = n₀ c²` and `i₀ = i + 1`, and let `G` be the coefficient of `∏ α j` in
  -- `𝒩 𝒟`. Modulo `ℓ ^ ν / (2 n!)`, a multiple of `n₁ ^ i₀`, we have
  -- `n₁ ^ i₀ A ^ i₀ G ≡ δ ^ i₀ G = (δ ^ i 𝒩) (δ 𝒟) ≡ ∑ Y Sᶜ Nm δ 𝒟_S`. Apply both sides to
  -- the integral form `u = Ψ (d l)`, whose norm is `d c l`, and cancel `n₁ ^ i₀`.
  set i : ℕ := Fintype.card J
  let δ : D.heckeAlgebra Q.place := c ^ 2 • (A * δ₀)
  let n₁ : EllAdicIntegers := n₀ * c ^ 2
  let coef (S : Finset J) : D.heckeAlgebra Q.place := 𝒟.coeff (∑ j ∈ S, .single j 1)
  obtain ⟨μ', hμ'⟩ := h_dvd
  have modulus : (2 * (Fintype.card n)! : ℕ) * (n₁ ^ (i + 1) * μ') = (ℓ ^ ν : ℕ) := by
    rw [← mul_assoc, cast_pow, hμ']
  obtain ⟨R, _, σ, hσ, ker⟩ : ∃ (R : Type) (_ : Ring R) (σ : D.integralEnd Q.place →+* R),
      IsReductionMod σ (ℓ ^ ν) (2 * (Fintype.card n)!) ∧ ∀ a b : D.integralEnd Q.place, σ a = σ b →
        ∃ W : D.integralEnd Q.place, a - b = (n₁ ^ (i + 1) * μ') • W :=
    exists_isReductionMod modulus (isSMulRegular_integralEnd (D := D) Q (by positivity))
  -- The family `𝒩` kills `𝔞` under `σ`, with `δ ^ i 𝒩 S ≡ Y S Nm` and `Y ∅ = δ ^ i`.
  obtain ⟨𝒩, Y, comm, -, tied, factor, Y_empty⟩ :=
    exists_deformed_norm_family Q hQ hN ha ht (A * δ₀) h_chain hσ
  rw [← map_nsmul] at factor Y_empty
  let G : D.integralEnd Q.place := ∑ S, 𝒩 Sᶜ * heckeAction (coef S)
  let G' : D.integralEnd Q.place := ∑ S, Y Sᶜ * ((∑ g, D.residueRep Q g) * heckeAction (δ * coef S))
  have mul_G (s : D.heckeAlgebra Q.place) : heckeAction s * G =
      ∑ S, 𝒩 Sᶜ * heckeAction ((.C s * 𝒟).coeff (∑ j ∈ S, .single j 1)) := by
    simp only [G, coef, mul_sum, MvPolynomial.coeff_C_mul, map_mul, ← mul_assoc, (comm _ _).eq]
  have congr_ideal : σ (n₁ ^ (i + 1) • (heckeAction (A ^ (i + 1)) * G)) =
      σ (heckeAction δ ^ (i + 1) * G) := by
    obtain ⟨v, hv⟩ := sub_dvd_pow_sub_smul_pow Q A δ₀ n₀ (i + 1)
    have mem : .C (δ ^ (i + 1) - n₁ ^ (i + 1) • A ^ (i + 1)) * 𝒟 ∈ tiedIdeal Q hN H := by
      rw [hv, mul_comm _ v, map_mul, mul_assoc]
      exact Ideal.mul_mem_left _ _ h𝒟
    have kill : σ (heckeAction (δ ^ (i + 1) - n₁ ^ (i + 1) • A ^ (i + 1)) * G) = 0 := by
      rw [mul_G, tied _ mem]
    rw [map_sub, sub_mul, map_sub, sub_eq_zero, map_smul, smul_mul_assoc, map_pow _ δ] at kill
    exact kill.symm
  have congr_factor : σ (heckeAction δ ^ (i + 1) * G) = σ G' := by
    rw [mul_sum, map_sum, map_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    calc σ (heckeAction δ ^ (i + 1) * (𝒩 Sᶜ * heckeAction (coef S)))
        = σ (heckeAction δ ^ i * 𝒩 Sᶜ * heckeAction (δ * coef S)) := by
          rw [pow_succ, map_mul _ δ, mul_assoc, ← mul_assoc (heckeAction δ), (comm δ Sᶜ).eq]
          simp only [mul_assoc]
      _ = σ (Y Sᶜ * ((∑ g, D.residueRep Q g) * heckeAction (δ * coef S))) := by
          rw [σ.map_mul, factor, ← σ.map_mul, mul_assoc]
  obtain ⟨W, hW⟩ := ker _ _ (congr_ideal.trans congr_factor)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : D.integralEnd Q.place, ∀ z : D.formsOfLevel Q.place,
    z.1 ∈ D.formsOfLevel ![] →
      ((∑ g, D.residueRep Q g) * Ψ).1 z = c • z :=
    exists_norm_apply_eq_smul Q hQ
  let u : D.formsOfLevel Q.place := Ψ.1 (d • l)
  have norm_u : (∑ g, D.residueRep Q g).1 u = d • c • l := by
    rw [← integralEnd_mul_apply, map_nsmul, hΨ l hl]
  -- Only the term for `S = J` remains.
  have top : G'.1 u = n₁ ^ (i + 1) • d • c • (heckeAction (A ^ (i + 1) * coef univ)).1 y :=
    sum_mul_residueRep_apply_eq_smul Q hQ norm_u h_proj h_lift Y_empty h_low
  have n₁_ne : algebraMap EllAdicIntegers ℂ (n₁ ^ (i + 1)) ≠ 0 := fun h ↦ by
    simpa [n₁, h, (Fact.out : ℓ.Prime).ne_zero] using congrArg (algebraMap EllAdicIntegers ℂ) hμ'
  have integral : d • c • (heckeAction (A ^ (i + 1) * coef univ)).1 y =
      (heckeAction (A ^ (i + 1)) * G - μ' • W).1 u := by
    refine smul_right_injective _ n₁_ne ?_
    simp only [algebraMap_smul]
    rw [← top, ← sub_sub_cancel (n₁ ^ (i + 1) • _) G', hW, mul_smul, ← smul_sub, SetLike.val_smul,
      LinearMap.smul_apply]
  change (d • c • (heckeAction (A ^ (i + 1) * coef univ)).1 y).1 ∈ ellIntegralForms
  rw [integral]
  exact (heckeAction (A ^ (i + 1)) * G - μ' • W).2 u (Ψ.2 (d • l) hd)

omit [Fintype J] [DecidableEq J] in
/-- If `f` multiplies every `β i` into the ideal `I`, it multiplies
`∏ k, (value k - β (g k)) - ∏ k, value k` into `I`: that difference lies in the ideal spanned by
the `β i`. -/
lemma C_prod_sub_prod_mul_mem {R : Type*} [CommRing R] {ι K : Type*} [Fintype K]
    {I : Ideal (MvPolynomial J R)} {f : MvPolynomial J R} {β : ι → R}
    (hI : ∀ i : ι, .C (β i) * f ∈ I) (g : K → ι) (value : K → R) :
    .C (∏ k, (value k - β (g k)) - ∏ k, value k) * f ∈ I := by
  -- The elements that `f` multiplies into `I` form an ideal modulo which every `β i` is zero.
  suffices h_mem : ∏ k, (value k - β (g k)) - ∏ k, value k ∈ (I.colon {f}).comap MvPolynomial.C by
    simpa [Submodule.mem_colon_singleton] using h_mem
  have h_zero_mod (i : ι) : Ideal.Quotient.mk ((I.colon {f}).comap MvPolynomial.C) (β i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (by simpa [Submodule.mem_colon_singleton] using hI i)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp [map_prod, h_zero_mod]

omit [DecidableEq J] in
open _root_.GRHReadable.Function _root_.Function _root_.Pi.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Selmer in
/-- A trace ideal (`IsTraceIdeal`) is a module `𝒥` of families of polynomials, one for each system,
over an algebra `S` that contains the variables `α j` and the coefficients of the characteristic
polynomials of the `N x`, such that `𝒥` contains, for all `g` in the Galois group, the families
`x ↦ ℓ ^ ν tr (N x g)` and the tied relations `tr[(γ j - 1 - α j (φ j - 1) H j (φ j)) g]` for the
tame generators `γ j` and Frobenius elements `φ j`. A common Ribet element (`IsCommonRibetElement`)
for the `δ i` is an `f ∈ S` that multiplies every `δ i` into `𝒥` and has no term below `∏ α j` on
`𝓧`, where the `δ i` lie in `S` and vanish on `𝓧`; `r` is its coefficient of `∏ α j` at `π`.

Let `N x` be the twist of `x.galRep` by the character `a` (`hN`), let `m` be any fixed scalar in
`PadicAlgCl ℓ`, and suppose that every trace ideal has a common Ribet element with
`v (m r) ≤ bound`, where `v = ellVal`. Then each `δ i` is the function of some `β i` of the Hecke
algebra `𝕋`, and one polynomial `f` over `𝕋` multiplies every `β i` into `tiedIdeal`, the ideal of
`𝕋[α]` spanned by the same two kinds of traces. On `𝓧` the `δ i` and the coefficients of `f` below
`∏ α j` vanish, and the top coefficient of `f` at `π` satisfies the same bound. -/
lemma exists_heckeAlgebra_ribetElement (hN : IsGalRepTwist N a) {ι : Type}
    (δ : ι → D.Eigensystem Q.place → PadicAlgCl ℓ)
    (𝓧 : Set (D.Eigensystem Q.place)) (π : 𝓧) (H : J → EllAdicIntegers[X]) {m : PadicAlgCl ℓ}
    {bound : ENNReal}
    (h_ribet :
      ∀ (S : Subalgebra EllAdicIntegers (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ)))
      (𝒥 : Submodule S (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ))),
      IsTraceIdeal (S := S) (Y := D.Eigensystem Q.place) 𝒥
        (fun (x : D.Eigensystem Q.place) (σ : Gal(Ω/E)) ↦ (N x σ).val)
        (ℓ ^ ν : EllAdicIntegers) (fun (j : J) ↦ (Q.frobData j).isPlaceOver.tameGenerator)
        (fun (j : J) ↦ (Q.frobData j).frob) (fun (j : J) ↦ j) H →
      ∃ r : PadicAlgCl ℓ, IsCommonRibetElement 𝒥 δ π r ∧ ellVal (m * r) ≤ bound) :
    ∃ (β : ι → D.heckeAlgebra Q.place) (f : MvPolynomial J (D.heckeAlgebra Q.place)),
      (∀ i : ι, (β i).val = δ i) ∧
      (∀ i : ι, .C (β i) * f ∈ tiedIdeal Q hN H) ∧
      (∀ (i : ι) (x : D.Eigensystem Q.place), x ∈ 𝓧 → δ i x = 0) ∧
      (∀ x ∈ 𝓧, ∀ d < ∑ j : J, Finsupp.single j 1, (f.coeff d).val x = 0) ∧
      ellVal (m * (f.coeff (∑ j : J, Finsupp.single j 1)).val π) ≤ bound := by
  -- Read polynomials over the Hecke algebra as families of polynomials, one for each system.
  let ψ : MvPolynomial J (D.heckeAlgebra Q.place) →ₐ[EllAdicIntegers]
      D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ) :=
    AlgHom.pi fun x ↦
      MvPolynomial.mapAlgHom ((evalAlgHom _ _ x).comp (D.heckeAlgebra Q.place).val)
  let 𝒥 : Submodule ψ.range (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ)) :=
    ⟨(tiedIdeal Q hN H).1.map ψ, by
      rintro ⟨_, s, rfl⟩ _ ⟨F, hF, rfl⟩
      exact ⟨s * F, smul_mem _ s hF, map_mul ..⟩⟩
  have h_ideal : IsTraceIdeal 𝒥 (fun (x : D.Eigensystem Q.place) (g : Gal(Ω/E)) ↦ (N x.1 g).1)
      (ℓ ^ ν : EllAdicIntegers) (fun j : J ↦ (Q.frobData j).isPlaceOver.tameGenerator)
      (fun j : J ↦ (Q.frobData j).frob) (fun j : J ↦ j) H := by
    refine ⟨fun j ↦ ?_, fun g i ↦ ?_, fun g ↦ ?_, fun g j ↦ ?_⟩
    · exact ⟨.X j, by simp [ψ, funext_iff]⟩
    · let val : D.heckeAlgebra Q.place :=
        ⟨fun x ↦ (N x.1 g).1.charpoly.coeff i, charpoly_coeff_mem_heckeAlgebra hN g i⟩
      exact ⟨.C val, by simp [ψ, val, funext_iff]⟩
    · -- The images of the two kinds of generators of `tiedIdeal`.
      exact ⟨_, subset_span ⟨g, .inl rfl⟩,
        by simp [ψ, traceElement, map_pow, Algebra.smul_def, funext_iff]⟩
    · exact ⟨_, subset_span ⟨g, .inr ⟨j, rfl⟩⟩,
        by simp [ψ, traceElement, funext_iff]⟩
  obtain ⟨_, ⟨h_mem, h_zero, ⟨_, f, rfl⟩, hf_mem, h_low, rfl⟩, h_top⟩ :=
    h_ribet ψ.range 𝒥 h_ideal
  -- Each `δ i` is the constant coefficient of an element of `ψ.range`.
  have h_each (i : ι) : ∃ β : D.heckeAlgebra Q.place, β.1 = δ i ∧ .C β * f ∈ tiedIdeal Q hN H := by
    obtain ⟨β, hβ⟩ := h_mem i
    obtain ⟨F, hF, hF_map⟩ := hf_mem i
    have hb : β.constantCoeff.1 = δ i := funext fun x ↦ by
      simpa [ψ] using congrArg MvPolynomial.constantCoeff (congrFun hβ x)
    have hF_eq : F = .C β.constantCoeff * f := by
      refine MvPolynomial.ext _ _ fun d ↦ Subtype.ext (funext fun x ↦ ?_)
      have h_at : (ψ F x).coeff d = (.C (δ i x) * ψ f x).coeff d := by
        rw [mul_comm]
        exact congrArg (·.coeff d) (congrFun hF_map x)
      simpa [ψ, MvPolynomial.coeff_map, hb] using h_at
    rw [hF_eq] at hF
    exact ⟨β.constantCoeff, hb, hF⟩
  choose β hβ hI using h_each
  exact ⟨β, f, hβ, hI, fun i x hx ↦ h_zero i ⟨x, hx⟩, fun x hx ↦ h_low ⟨x, hx⟩, h_top⟩

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Selmer in
/-- Assume that the places `Q.place j` are off the level of `D`, and `N x` is the twist of
`x.galRep` by a character `a` that is trivial at the tame generators. Let `c` be the common multiple
of the stabiliser orders in `D` and `n` the index type of `V`, of cardinality also written `n`. Take
functions `δ i` on the systems, finitely many of them `δ (sel k)` and ℓ-adic integers `liftValue k`,
and put `δ₀ = ∏ k, (liftValue k - δ (sel k))` and `n₀ = ∏ k, liftValue k`. Suppose that the `N x`
have integral characteristic polynomials; that at each `Q.place j`, with residue field of order `q`,
every system `x` of base level congruent to `π` with `δ₀ x ≠ 0` has a Hecke polynomial that, after
scaling by `1 / a(φ)` with `φ` the Frobenius element at `Q.place j`, is a chain of roots
`1, q, …, q ^ (t - 1)`, with `t ≠ 0`, times a divisor of `H j` (`HasRootChain`); that
`2 n! (n₀ c²) ^ (#J + 1)` divides `ℓ ^ ν`; and that, for a fixed scalar `m`, every trace ideal of
the `N x` has a common Ribet element for the `δ i` at `π` whose coefficient `r` has
`v (m r) ≤ bound` (`v = ellVal`; both notions are described at `exists_heckeAlgebra_ribetElement`).
Then there is a function `s` on systems with `v (m s π) ≤ bound` such that, for every natural number
`d`, the form `d c s y` is integral whenever `l` and `y` are forms of base level, `d l` is integral,
`y` is supported on `𝓧` and agrees with `l` at the systems where `δ₀ ≠ 0`. -/
lemma exists_diagOp_mem_ellIntegralForms_oai (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hN : IsGalRepTwist N a) (ha : ∀ j : J, a (Q.frobData j).isPlaceOver.tameGenerator = 1)
    {ι : Type} (δ : ι → D.Eigensystem Q.place → PadicAlgCl ℓ)
    {K : Type} [Fintype K] (sel : K → ι) (liftValue : K → EllAdicIntegers)
    (𝓧 : Set (D.Eigensystem Q.place)) (π : 𝓧) (H : J → EllAdicIntegers[X]) {t : ℕ} (ht : t ≠ 0)
    (h_int : ∀ (x : D.Eigensystem Q.place) (σ : Gal(Ω/E)) (i : ℕ),
      ‖(N x σ).val.charpoly.coeff i‖ ≤ 1)
    (h_chain : ∀ (j : J) (x : D.Eigensystem Q.place), x.val ∈ D.Eigensystem ![] →
      ∏ k, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (liftValue k) - δ (sel k) x) ≠ 0 →
      IsCongruent N x ((π : D.Eigensystem Q.place) : Isotypic V κ) →
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((H j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t)
    (h_dvd : (2 * (card n)! : ℕ) * ((∏ k, liftValue k) * c ^ 2) ^ (card J + 1) ∣ ℓ ^ ν)
    {m : PadicAlgCl ℓ} {bound : ENNReal}
    (h_ribet :
      ∀ (S : Subalgebra EllAdicIntegers (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ)))
      (𝒥 : Submodule S (D.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ))),
      IsTraceIdeal (S := S) (Y := D.Eigensystem Q.place) 𝒥
        (fun (x : D.Eigensystem Q.place) (σ : Gal(Ω/E)) ↦ (N x σ).val)
        (ℓ ^ ν : EllAdicIntegers) (fun (j : J) ↦ (Q.frobData j).isPlaceOver.tameGenerator)
        (fun (j : J) ↦ (Q.frobData j).frob) (fun (j : J) ↦ j) H →
      ∃ r : PadicAlgCl ℓ, IsCommonRibetElement 𝒥 δ π r ∧ ellVal (m * r) ≤ bound) :
    ∃ s : D.Eigensystem Q.place → PadicAlgCl ℓ, ellVal (m * s π) ≤ bound ∧
      ∀ l ∈ D.formsOfLevel ![], ∀ d : ℕ, d • l ∈ ellIntegralForms → ∀ y ∈ D.formsOfLevel ![],
        -- `y` is supported on `𝓧`
        (∀ u : D.Eigensystem Q.place → PadicAlgCl ℓ, (∀ x ∈ 𝓧, u x = 0) → diagOp u y = 0) →
        -- `y` agrees with `l` at the systems where `δ₀` is not zero
        (∀ u : D.Eigensystem Q.place → PadicAlgCl ℓ, (∀ x : D.Eigensystem Q.place,
          ∏ k, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (liftValue k) - δ (sel k) x) = 0 →
          u x = 0) →
          diagOp u l = diagOp u y) →
        d • c • diagOp s y ∈ ellIntegralForms := by
  -- Apply `smul_top_coeff_mem_ellIntegralForms` with `δ₀ = ∏ k, (liftValue k - β (sel k))`, `n₀`,
  -- where `β i` in the Hecke algebra has the values `δ i`, and with the indicator function `A` of
  -- the systems congruent to `π`.
  obtain ⟨A, A_one, A_zero⟩ :=
    exists_indicator_isCongruent hN h_int ((π : D.Eigensystem Q.place) : Isotypic V κ)
  -- Ribet's element `f`, read as a polynomial over the Hecke algebra.
  obtain ⟨β, f, hβ, hI, h_zero, h_low, h_top⟩ :=
    exists_heckeAlgebra_ribetElement Q hN δ 𝓧 π H h_ribet
  let δ₀ : D.heckeAlgebra Q.place := ∏ k, (algebraMap EllAdicIntegers _ (liftValue k) - β (sel k))
  let n₀ : EllAdicIntegers := ∏ k, liftValue k
  have hδ₀_apply (x : D.Eigensystem Q.place) :
      δ₀.1 x = ∏ k, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (liftValue k) - δ (sel k) x) := by
    simp [δ₀, hβ, Finset.prod_apply]
  -- `δ₀ - n₀` lies in the ideal spanned by the `β i`, which `f` multiplies into the tied ideal.
  have h_mul_mem : .C (δ₀ - algebraMap _ _ n₀) * f ∈ tiedIdeal Q hN H := by
    simpa [δ₀, n₀, map_prod] using
      C_prod_sub_prod_mul_mem hI sel fun k ↦ algebraMap EllAdicIntegers _ (liftValue k)
  refine ⟨(A ^ (Fintype.card J + 1) * f.coeff (∑ j, .single j 1) :),
    (ellVal_le_ellVal ?_).trans h_top, fun l hl d hd y hy y_supp y_eq ↦ ?_⟩
  · simp [A_one π fun g i ↦ by simp]
  lift l to D.formsOfLevel Q.place using formsOfLevel_base_le _ hl
  lift y to D.formsOfLevel Q.place using formsOfLevel_base_le _ hy
  have kill_y (s : D.heckeAlgebra Q.place) (hs : ∀ x ∈ 𝓧, s.1 x = 0) : (heckeAction s).1 y = 0 :=
    Subtype.ext (y_supp s hs)
  -- Every `δ i` vanishes on `𝓧`, so `δ₀` acts on `y` as `n₀`.
  have h_lift : (heckeAction δ₀).1 y = n₀ • y := by
    simpa [sub_eq_zero, Algebra.algebraMap_eq_smul_one] using kill_y (δ₀ - algebraMap _ _ n₀)
      fun x hx ↦ by simp [hδ₀_apply, h_zero _ x hx, n₀, map_prod]
  have h_proj : (heckeAction (A * δ₀)).1 l = n₀ • (heckeAction A).1 y :=
    calc _ = (heckeAction (A * δ₀)).1 y := Subtype.ext (y_eq _ fun x hx ↦ by simp [hδ₀_apply, hx])
      _ = n₀ • (heckeAction A).1 y := by
          rw [map_mul, integralEnd_mul_apply, h_lift, LinearMap.map_smul_of_tower]
  have h_lt_top (S : Finset J) (hS : S ≠ univ) :
      ∑ j ∈ S, Finsupp.single j 1 < ∑ j : J, Finsupp.single j 1 := by
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by simpa [eq_univ_iff_forall] using hS
    exact sum_lt_sum_of_subset (subset_univ S) (mem_univ j) hj (by simp [pos_iff_ne_zero]) (by simp)
  refine smul_top_coeff_mem_ellIntegralForms Q hQ hN ha ht A δ₀ n₀ (fun j x hx h_ne ↦ ?_) h_dvd
    h_mul_mem hl hd h_proj h_lift fun S hS ↦ kill_y _ fun x hx ↦ h_low x hx _ (h_lt_top S hS)
  obtain ⟨hA_ne, hδ₀_ne⟩ := mul_ne_zero_iff.1 h_ne
  exact h_chain j x hx (by rwa [← hδ₀_apply]) (by_contra fun h_far ↦ hA_ne (A_zero x h_far))

end New.Patching.BaseLevel
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForms_oai := @GRHReadable.New.Patching.BaseLevel.exists_diagOp_mem_ellIntegralForms_oai
