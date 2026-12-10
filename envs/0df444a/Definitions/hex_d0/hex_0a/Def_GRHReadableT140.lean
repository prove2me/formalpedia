-- Prove2me | Definitions.hex_d0.hex_0a.Def_GRHReadableT140
-- name    : GRHReadableT140
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:42:53.734575+00:00
-- url     : https://prove2.me/theorems/d00aed99-02db-5ad9-8526-31238d7d6f0e
-- title:
--   Definitions bundle GRHReadableT140 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 58 declarations of that development: 3 definitions, 2 inductive types or structures and 53 theorems. The definitions and types are `GRHReadable.New.GaloisRep.IsTypeLevel`, `GRHReadable.New.IsBaseChangeLevel`, `GRHReadable.New.congruenceLevel`, `GRHReadable.New.padicModel`, `GRHReadable.New.scalarRep`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Landherr`, `Lib.ClassField.Avatar.HeckeBaseChange`, `Lib.GaloisRep.BaseChange.CongruenceLevelMatching`, `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer`, `Lib.GaloisRep.BaseChange.TwistedTraceIdentity`, `Lib.GaloisRep.Main.CuspidalTypes`, `Lib.GaloisRep.Main.SeedRepresentation`, `Lib.GaloisRep.Main.SplitCase`, `Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations`, `Lib.GaloisRep.WeightCongruence`, `Lib.Shimura.TraceFormula.MarkedDefiniteSums`.
--
--   **Imports.** It imports the bundles `GRHReadableT107`, `GRHReadableT111`, `GRHReadableT115`, `GRHReadableT116`, `GRHReadableT117` and `GRHReadableT118` of this split.
--
--   **Imported by** (directly, in this split): the bundle `GRHReadableT154`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_20.hex_19.Def_GRHReadableT107
import Definitions.hex_0c.hex_18.Def_GRHReadableT111
import Definitions.hex_6f.hex_21.Def_GRHReadableT115
import Definitions.hex_47.hex_a4.Def_GRHReadableT116
import Definitions.hex_23.hex_51.Def_GRHReadableT117
import Definitions.hex_d7.hex_ec.Def_GRHReadableT118

section
-- module Solutions.GRHReadable.Lib.Adelic.Landherr
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instNontrivialInfinitePlaceOfHasPrimitiveRoot5040 _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsHermitianInvolutionSignMatrix _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.dsCoeff_neg _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sums of two squares, Landherr's theorem and the Hasse principle for unitary cocycles

Let `E` be a CM field with `New.HasPrimitiveRoot5040 E`, and let `F` be its maximal real subfield.
The file starts with a result on sums of two squares in quadratic algebras over `F`. It then proves
Landherr's theorem: a hermitian space that has an orthonormal frame at the finite places is
determined up to rational isometry by its signs at the infinite places. Finally it proves the Hasse
principle for cocycles of a cyclic Galois group of prime order in the definite unitary group, which
is used for base change. There `E' / E` is a Galois extension of CM fields of prime degree, and
`σ ≠ 1` generates its group.

## Main definitions and results

* `New.exists_sq_add_sq_quadraticAlgebra`: for `E` with a CM type, a totally positive `p` in `F` is
  a sum of two squares in `F[X] / (X² - (q p - B²))` for every `B` in `F`. This holds when `p` has
  valuation `1` outside a set `S` of finite places of `E`, and `q` has valuation `1` at the places
  of `S` and at their complex conjugates.
* `New.Core.exists_form_eq_one`: a hermitian matrix representing `1` over the adeles does so over
  `E`.
* `New.Core.exists_rat_frame_of_adelic`: the same for a diagonal matrix of signs, by induction on
  the columns.
* `New.Space.landherr`, `New.Space.exists_x_eq_and_ratEmbed_conj_eq`: two spaces with the same signs
  differ by a rational change of basis and by moving the point.
* `New.U.hasse_principle_coboundary`: a cocycle that splits over the finite adeles splits
  rationally; the proof combines Hilbert 90 for `GL n` with Landherr's theorem `New.Space.landherr`.

Notions from other files:
* `New.CMType`: makes the field `E` a CM number field with a chosen complex embedding `Φ w` of `E`
  for each infinite place `w`.
* `New.𝔸`: the product of one copy of `ℂ` for each infinite place of `E` and the finite adeles
  `𝔸f E`; this is the adele ring of `E` when `E` is totally complex.
* `New.Space`: a hermitian space with a point. It is a matrix `J` over `E` and `x : GL n (𝔸 E)`
  with `xᴴ J x` equal to `New.stdForm E s`, which is `diag(s)` at the infinite places and `1` at
  the finite places.

## Relation to the literature

Known result: Landherr's Hasse principle for hermitian forms. The Hasse principle is proved only
for adelically unimodular spaces of equal signature over a CM field containing the roots of unity of
order 5040. It uses Hasse's norm theorem and strong approximation for the adeles instead of
Hasse-Minkowski. Source: W.
Landherr, Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper, Abh. Math.
Sem. Hamburg 11 (1936) 245-248; M. Kneser, Lectures on Galois cohomology of classical groups, TIFR
47 (1969), §5.5.
-/

/-!
## A totally positive number as a sum of two squares

Here `QuadraticAlgebra F μ 0` is `F[X] / (X² - μ)`.
-/

/-!
## Landherr's theorem

Vectors are one-column matrices `Matrix n Unit _`.
-/

/-!
## Galois descent and the Hasse principle for unitary cocycles

`New.twistedNorm τ p δ` is the twisted norm `δ · τ δ ⋯ τ^(p-1) δ`; `New.U.mapEnd` and `New.galoisGf`
are the entrywise actions of `σ` on rational and finite adelic unitary matrices.
-/

section UnitaryHassePrinciple

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.UniqueFactorizationMonoid _root_.ComplexOrder _root_.NumberField.ComplexEmbedding _root_.Module _root_.Matrix.Module _root_.GRHReadable.Function _root_.Function _root_.IsGalois

namespace New

variable {E E' n : Type} [Field E] [NumberField E] [Field E'] [NumberField E']
  [Algebra E E'] [IsGalois E E'] [Fintype n] [DecidableEq n] {σ : Gal(E'/E)}

/-- Hasse principle for `H¹(⟨σ⟩, U(n))`, with `U(n) = {g | gᴴ g = 1}`, where `E' / E` is a Galois
extension of CM fields of prime degree `p` and `σ ≠ 1` is in its Galois group. Let `s` be a point
over `E'` such that `s = u σ(u)⁻¹` for a point `u` over the finite adeles of `E'` and the twisted
norm `s σ(s) ⋯ σ^(p-1)(s)` is `1`. Then `s = g σ(g)⁻¹` for a point `g` over `E'`, written as
`σ(g) = s⁻¹ g`. Here `Gf E' n` is the unitary group over the finite adeles, `map` takes `s` into it,
and `U.mapEnd` and `galoisGf` apply `σ` to each entry, `map_star_CM` saying that `σ` commutes with
complex conjugation. Landherr's theorem needs that `E` has a CM type and a primitive root of unity
of order `5040` (`CMType`, `New.HasPrimitiveRoot5040`). -/
lemma U.hasse_principle_coboundary [IsCMField E']
    {E : Type} [Field E] [CMType E] [Algebra E E'] [IsGalois E E']
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) [Fact (finrank E E').Prime]
    [HasPrimitiveRoot5040 E] {s : U (1 : Matrix n n E')} (u : Gf E' n)
    (hs : map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
      (one_map_ringHom (algebraMap E' (𝔸f E'))) s = u * (galoisGf σ u)⁻¹)
    (hs_norm : twistedNorm (mapEnd (map_star_CM σ)) (finrank E E') s = 1) :
    ∃ g : U (1 : Matrix n n E'), mapEnd (map_star_CM σ) g = s⁻¹ * g := by
  -- Hilbert 90 for `GL n` gives `s = g σ(g)⁻¹`. The form `gᴴ g` descends to a matrix `J` over `E`
  -- that is everywhere locally isometric to the standard form, hence globally (Landherr):
  -- `lᴴ J l = 1`. Then `g l` is unitary and still splits `s`.
  let a : E' →+* 𝔸f E' := algebraMap E' (𝔸f E')
  have h_norm : twistedNorm (GeneralLinearGroup.map (σ : E' →+* E')) (orderOf σ) s.1 = 1 := by
    rw [orderOf_eq_prime (p := finrank E E') (by simp [← card_aut_eq_finrank]) hσ,
      ← map_one (U (1 : Matrix n n E')).subtype, ← hs_norm]
    exact (map_twistedNorm (U (1 : Matrix n n E')).subtype (fun _ ↦ rfl) _ s).symm
  -- Hilbert 90 at level `1`, where the congruence condition always holds
  obtain ⟨g, -, hg : s.1.1 * g.1.map (σ : E' →+* E') = g.1, -⟩ :=
    (isTameAtLevel_gal σ).hilbert90_gl (Y := s.1.1 - 1) (.inl inferInstance) s.1
      (by simp) h_norm
  -- `u⁻¹ g` is fixed by `σ`, since `s` is split by both `u` and `g`; so it comes from `E`.
  have hs_mat : s.1.1.map a = (u * (galoisGf σ u)⁻¹).1.1 := congrArg (fun x : Gf E' n ↦ x.1.1) hs
  have h_fixed_adelic : (u.1⁻¹ * g.map a).map (adeleMap σ) = u.1⁻¹ * g.map a := by
    have hg_adelic : (u⁻¹).1.1 * (s.1.1 * g.1.map (σ : E' →+* E')).map a =
        (u⁻¹).1.1 * g.1.map a := by rw [hg]
    -- `using!` identifies the inverse in `Gf E' n` with that in `GL n (𝔸f E')`.
    exact Units.ext <| by simpa [a, hs_mat, comp_def, mul_assoc] using! hg_adelic
  obtain ⟨y, hy⟩ : ∃ y : GL n (𝔸f E), y.map (adeleMap (algebraMap E E')) = u.1⁻¹ * g.map a :=
    exists_gl_map_eq_of_fixed (adeleMap_injective _) (mem_range_finAdeleIncl_of_adeleMap_eq hσ)
      h_fixed_adelic
  -- `gᴴ g` is fixed by `σ`, since `s` is unitary; so it comes from `E` too.
  have h_fixed_form : (star g * 1 * g).map (σ : E' →+* E') = star g * 1 * g := by
    refine Units.ext ?_
    simpa [star, conjTranspose_map _ (map_star_CM _), ← inv_val_eq_conjTranspose, mul_assoc,
      -RingHom.coe_coe] using congrArg (fun M : Matrix n n E' ↦ Mᴴ * M) hg
  obtain ⟨J, hJ⟩ : ∃ J : GL n E, J.map (algebraMap E E') = star g * 1 * g :=
    exists_gl_map_eq_of_fixed (RingHom.injective _) (mem_range_algebraMap_of_fixed_of_prime hσ)
      h_fixed_form
  have hJ_mat : g.1ᴴ * 1 * g.1 = J.1.map (algebraMap E E') := congrArg Units.val hJ.symm
  -- Local isometries: `g` at the infinite places, `y` at the finite places.
  have h_infinite (w : InfinitePlace E) :
      (g.map (lift E' (Φ w))).1ᴴ * signMatrix (1 : n → ℤˣ) * (g.map (lift E' (Φ w))).1 =
        J.1.map (Φ w) := by
    simpa [← ext_iff, mul_apply] using congrArg (Matrix.map · (lift E' (Φ w))) hJ_mat
  have h_adelic : (g.map a).1ᴴ * 1 * (g.map a).1 = J.1.map (a ∘ algebraMap E E') := by
    simpa [← ext_iff, mul_apply, a] using congrArg (Matrix.map · a) hJ_mat
  have h_finite : y.1ᴴ * 1 * y.1 = J.1.map (algebraMap E (𝔸f E)) := by
    apply map_injective (adeleMap_injective (algebraMap E E'))
    -- `y` becomes `u⁻¹ g` over `E'`, and `u⁻¹` is unitary.
    simpa [← hy, comp_def, ↓map_conjTranspose_mul_mul, adeleMap_star] using!
      gram_mul_of_gram_eq u⁻¹.2 h_adelic
  -- Landherr's theorem compares the space of `J` with the standard space `stdSpace E n`.
  let V : Space E n 1 := ⟨J, _, gram_mkAdelicGL (fun w ↦ gram_inv_of_gram_eq (h_infinite w))
    (gram_inv_of_gram_eq h_finite)⟩
  obtain ⟨l, hl : l.1ᴴ * J.1 * l.1 = (stdSpace E n).J⟩ := V.landherr (stdSpace E n)
  refine ⟨⟨g * l.map (algebraMap E E'), gram_mul_of_gram_eq hJ_mat ?_⟩, eq_inv_mul_of_mul_eq ?_⟩
  · simp [← map_conjTranspose_mul_mul, map_star_CM, hl, stdSpace]
  · -- `σ` fixes `l`, so `s σ(g l) = s σ(g) l = g l`.
    ext
    simp only [RingHom.coe_coe] at hg
    simp [U.map, ← mul_assoc, comp_def, hg]

end New

end UnitaryHassePrinciple
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Semisimple representations: conjugacy, continuity, cancellation and stable lattices

This file studies representations `r : G →* GL n k` over an algebraically closed field `k` of
characteristic zero, with semisimplicity expressed by `New.IsTraceNondeg r`. It proves the
Wedderburn–Artin decomposition for maps with semiprime span and Clifford's theorem for
restriction to a normal subgroup. It then shows that equal traces give conjugate
representations, and that continuity follows from the trace. It treats twists by characters
and the cancellation of characters. For continuous ℓ-adic representations of compact groups it
constructs stable lattices over rings of integers `O`.

## Main definitions and results

* `New.IsTraceNondeg.exists_conj_of_trace_eq`: equal traces give conjugate representations.
* `New.IsTraceNondeg.continuous_of_trace`: continuity from the trace.
* `New.IsTraceNondeg.exists_cancel_chars`: if two representations have the same trace after
  subtracting two families of characters with no common member, this common function is the trace
  of a representation.
* `New.eventually_exists_isLatticeIn`: a continuous representation r of a compact group has a
  lattice over every large enough O.

Notions from other files:
* `New.IsTraceNondeg`: Non-degeneracy of the trace form on the span of r(G): any x in that span with
  tr(x r(g)) = 0 for all g is zero.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`, where the
  class `ThePrime ℓ` records that ℓ is the fixed prime.

## Relation to the literature

Known; see `Lib.GaloisRep.Pseudocharacter.Pseudorepresentations` for sources.
-/

noncomputable section

/-!
## Wedderburn–Artin, Clifford's theorem and conjugacy from traces

For a map `ρ : G →* B` into a finite-dimensional algebra, semisimplicity is used in the form
`New.HasSemiprimeSpan k ρ`. The Wedderburn–Artin theorem writes the restriction of `ρ` to a normal
subgroup as an algebra map out of a product `New.PiMatrix` of matrix algebras. Maps out of such a
product are compared through the matrix units `New.piMatrixUnit`.

* `New.exists_rep_of_trace`: a tracial form with natural values at the matrix units is a character.
* `New.IsTraceNondeg.comp`: restriction to a normal subgroup stays semisimple (Clifford).
-/

section SemisimpleReps

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.Fintype _root_.ConjAct _root_.IsArtinianRing _root_.GRHReadable.Set _root_.Set _root_.Algebra _root_.Pi _root_.Units _root_.LinearMap

namespace New

variable {k G H n N B : Type} [Field k] [Group G] [Fintype n] [DecidableEq n] [Fintype N]
  [DecidableEq N] {m : ℕ} {d : Fin m → ℕ}
  {r : G →* GL n k} [∀ i, NeZero (d i)]

/-! ### Products of matrix algebras and idempotents -/

variable {p : Matrix n n k} (f : PiMatrix k d →ₐ[k] Matrix N N k)
  (f' : PiMatrix k d →ₐ[k] Matrix n n k) [Ring B] [Group H] [Algebra k B] [Module.Finite k B]
  (ρ : G →* B)

attribute [local ext] ext_linearMap

/-! ### Intertwiners between algebra maps -/

/-- Multiplying `intertwiner f f' U` by the image of the matrix unit E^i_{ab}, on the right under
`f'` or on the left under `f`, gives the same matrix f(E^i_{a0}) U_i f'(E^i_{0b}). -/
lemma intertwiner_mul_piMatrixUnit (U : Fin m → Matrix N n k) (i : Fin m) (a b : Fin (d i)) :
    intertwiner f f' U * f' (piMatrixUnit i a b) =
      f (piMatrixUnit i a) * U i * f' (piMatrixUnit i 0 b) ∧
    f (piMatrixUnit i a b) * intertwiner f f' U =
      f (piMatrixUnit i a) * U i * f' (piMatrixUnit i 0 b) :=
  ⟨intertwiner_mul_map_piMatrixUnit f f' U i a b, map_piMatrixUnit_mul_intertwiner f f' U i a b⟩

/-! ### The Wedderburn decomposition and its consequences -/

/-! ### Continuity -/

end New

end SemisimpleReps

/-!
## Twists by characters and cancellation of characters

* `New.twistByChar`, `New.IsTraceNondeg.twist`: the twist by a character, which keeps nondegeneracy.

The proof of `New.IsTraceNondeg.exists_cancel_chars` decomposes both sides at once through a product
of matrix algebras (`New.exists_wedderburn`). It then shows that the common virtual character has
multiplicities in `ℕ`.
-/

/-!
## Stable lattices for ℓ-adic representations of compact groups

* `New.Selmer.IsLatticeIn`: a representation u with values in matrices over O is conjugate to a
  given ℓ-adic representation r.

Auerbach's lemma (`New.exists_auerbach`) gives a basis in which all entries have norm at most 1.
Baire's theorem and compactness put them in one finite extension.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Avatar.HeckeBaseChange
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Base change of U(1) and Hecke characters, their L-functions and parallel twists

Let `E` be a CM field with CM type `Φ`. A character `ν` of `U(1)(𝔸)` trivial on rational points
gives by base change the Hecke character `x ↦ ν(x / x̄)` of `E`. For `e ≠ 0` and `S` finite, its
`L`-function without the factors at `S ∪ S̄` does not vanish at real `s ≥ 1`. Algebraic Hecke
characters are also base changed along the norm.

## Main definitions and results

* `New.AutChar.L`: the Euler product of the base change, without the factors at `S ∪ S̄`.
* `New.AutChar.HasWeight.L_ne_zero`: for `e ≠ 0` and `S` finite, this `L`-function does not vanish
  at real `s ≥ 1`.
* `New.AutChar.HasWeight.toAlgebraic`: the algebraic Hecke character
  `ν(x / x̄) υ(x)^{-k} |x|^{j - k/2}`, with `υ` the splitting character of `New.SplittingChar`.
* `New.Variety.exists_twist_algHeckeChar`: twisting ρ by ω, controlled at the places w where ω is
  unramified and its type is one natural number d. The twist is by χ^d·μ, with χ the cyclotomic
  character and μ the ℓ-adic avatar of ω|·|^(−d), whose type vanishes over w.

Notions from other files:
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.HeckeChar`: The group of unitary Hecke characters of E: continuous circle-valued characters
  of the idele group trivial on principal ideles.
* `New.IsHeckeOfType`: The character ψ of the finite ideles is the finite part of a Hecke character
  of type n: its kernel is open and ψ(x) ∏_w (Φ_w(x)/|Φ_w(x)|)^{n_w} = 1 on K^×.
* `New.IsHeckeOfType.toAlgebraic`: the algebraic character `ψ |·|^{k/2}` of infinity type `m`, for
  `ψ` of type `m (Φ w) - m (Φ̄ w)` with `m (Φ w) + m (Φ̄ w) = k` at every infinite place `w`.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.
* `New.heckeCoeff` φ S: the value of φ at the chosen uniformiser at v for v outside S, and 0 for v
  in S; `New.eulerProd` a is the Euler product ∏_v (1 - a_v q_v^(-s))⁻¹.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne`,
`Lib.ClassField.Avatar.LocalGlobalCompatibility` and `Lib.ClassField.Global.CMSplittingCharacters`
for sources.
-/

noncomputable section

namespace New

/-!
## Base change of U(1) characters: L-function and algebraicity

Conventions: `ν.HasWeight e ψ` says that `ν` has weight `e` at infinity and tame part `ψ` (one
character `ψ w` of each residue field). `star` is complex conjugation, also on places. `χ.finPart`
is the restriction to finite ideles, and `χ.atUniformizer w` is the value at the chosen uniformiser
at `w`.
-/

/-!
## Base change of algebraic Hecke characters and twists of parallel type

An element ω of `New.AlgHeckeChar` E is a pair (θ, n). Here θ = ω.1.1 is a character of the finite
ideles with open kernel, n = ω.1.2.toAdd is its type, and θ(x) = ∏_σ σ(x)^(−n_σ) on E^×.
`New.GaloisRep.IsSphericalAbove` ρ R J w P says that above w, ρ is unramified or crystalline, its
jump multiplicities are related to J by R, and P kills every geometric Frobenius.
-/

section HeckeTwist

variable {E K₀ : Type _}
  {ℓ : ℕ} [Field E] [EmbeddedNumberField E] [Field K₀] [NumberField K₀] [ThePrime ℓ]

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.GaloisRep _root_.Units _root_.Fintype _root_.GRHReadable.New.Period

/-- The one-dimensional representation of `Gal(Ω/E)` by the scalars `μ g`. -/
def scalarRep (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ) : Gal(Ω/E) →* GL (Fin 1) (PadicAlgCl ℓ) :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp μ

/-- Mapping the Hecke polynomial of `t` by a ring homomorphism `f` gives the Hecke polynomial of
`f ∘ t`. -/
lemma map_heckePoly {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (q N : ℕ) (t : ℕ → R) :
    (heckePoly q N t).map f = heckePoly q N (f ∘ t) := by
  simp [heckePoly, Polynomial.map_sum]

end HeckeTwist

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.CongruenceLevelMatching
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Matching unit pairs at congruence levels and at unramified places of a step

This file concerns base change along a step `E' / E` (`New.IsStep`): an extension of prime degree
with a character `μ` of the finite ideles of `E`. It constructs levels at which the unit functions
match in the sense of `New.IsMatchingPair`.

## Main definitions and results

* `New.cocyclesSplit_and_isMatchingPair_of_congruence`: at a principal congruence level over a
  profinite ring with tame action, the cocycles split and the indicator functions of the level form
  a matching pair.
* `New.IsStepUnramifiedAt`: `w` is unramified in `E'`, and `μ ∘ Nm` kills the local units above `w`.
* `New.exists_isTameAtLevel_intAdeleMap`: `σ ≠ 1` is tame (`New.IsTameAtLevel`) on the integral
  adeles of `E'` at every `σ`-fixed level that vanishes at the totally ramified places dividing a
  fixed integer `C`.
* `New.exists_isBaseChangeLevel`: below any open subgroup `H` over `E` there are local levels over
  `E'` whose groups above any set of places are `σ`-stable, have split cocycles, and carry matching
  indicator functions.

Notions from other files:
* `New.IsTameAtLevel`: the conditions on a ring endomorphism `τ` with `τ ^ p = 1` and a level `m`
  under which descent works.
* `New.CocyclesSplit`: every `s` in `K` of twisted norm `1` under `τ` is a coboundary `t * (τ t)⁻¹`
  on the support of `u`, for some `t ∈ K` that is `1` off it.
* `New.IsMatchingPair`: a function `f` and a twisted function `φ` match, one characteristic
  polynomial at a time, through a polynomial root (`New.IsNormRoot`).
* `New.localLevel`: the elements of `New.Gf E n` whose component at each place of a set `S` lies in
  a given local group, by default `GL_n` of the local integers, with no condition outside `S`.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

/-!
## Matching pairs at a congruence level over a profinite ring

The main lemma, `New.cocyclesSplit_and_isMatchingPair_of_congruence`, is the local input to the
comparison of trace formulas in base change at places with a principal congruence level.
-/

/-!
## Unramified places of a step and levels with matching unit pairs

`New.placesAbove E' S` is the set of places above `S` and its conjugates, `New.idem A` the adele
that is `1` at the places of `A` and `0` elsewhere, `New.kerCompNorm E' μ` the kernel of `μ ∘ Nm`,
`New.baseChangeGf` the inclusion of the unitary groups, `New.galoisGf σ` the Galois action, and
`New.IsMatchingPairAbove` the matching condition `New.IsMatchingPair` above `S`.
-/

section BaseChangeLevel

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Valued _root_.Module _root_.Matrix.Module _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Subtype _root_.Set.Subtype

namespace New

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [Algebra E E']

variable [CMType E'] [Fintype n] [DecidableEq n] (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ)

/-- The local levels `K u` over `E'` form a base change level below the subgroup `H` of the finite
adelic unitary group over `E`. -/
structure IsBaseChangeLevel (H : Subgroup (Gf E n))
    (K : (u : FinPlace E') → Subgroup (GL n (LocField u))) : Prop where
  /-- Each `K u` lies in `GL_n(O_u)`. -/
  le_localIntGL (u : FinPlace E') : K u ≤ localIntGL n u
  /-- The group cut out by `K` above any set `S` and its conjugates is a matching level. -/
  isMatchingLevel (S : Set (FinPlace E)) :
    IsMatchingLevel σ μ S (localLevel n (placesAbove E' S) K)
  /-- The elements over `E` that lie in `K u` at every `u` lie in `H`. -/
  comap_le : (localLevel n univ K).comap baseChangeGf ≤ H
  /-- `K u = GL_n(O_u)` at the places `u` above an unramified place `w` and its conjugate, when
  `H` contains the integral points supported at `w` and its conjugate (`maxCompactAt n w`). -/
  eq_localIntGL (w : FinPlace E) (hw : IsStepUnramifiedAt E' μ w) (hH : maxCompactAt n w ≤ H)
    (u : FinPlace E') (hu : u ∈ placesAbove E' {w}) : K u = localIntGL n u

end New

namespace New

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E']
  [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} (hσ : σ ≠ 1)
  {μ : (𝔸f E)ˣ →* ℂˣ} [hμ : IsStep (E := E) E' μ] {f : E →+* E}

/-- If the conjugate place `star u` is unramified for the step, so is `u`. -/
lemma IsStepUnramifiedPlace.of_star {u : FinPlace E'}
    (h_unram : IsStepUnramifiedPlace μ (star u)) : IsStepUnramifiedPlace μ u := by
  constructor
  · -- An element outside the inertia group of `star u` is outside that of `u`, since complex
    -- conjugation commutes with it.
    obtain ⟨τ, hτ⟩ := h_unram.exists_notMem_inertia
    refine ⟨τ, fun h_inertia ↦ hτ fun x ↦ ?_⟩
    have h_comm : τ • star x = star (τ • x) := RingOfIntegers.ext (map_star_CM τ.toRingHom _)
    have h_mem : τ • star x - star x ∈ u.asIdeal := h_inertia (star x)
    simpa [h_comm] using h_mem
  · -- For the norm `z` of a local unit `y`, `μ` kills `z * star z`, and `star z` is the norm of a
    -- local unit at `star u`, which `μ` kills too.
    intro y hy
    let z : (𝔸f E)ˣ := Units.map (adeleNorm E E') (locIdele u y)
    have h_sign : μ (z * star z) = 1 :=
      (hμ.apply_norm_eq_one_iff z).2 ⟨1, locIdele u y, by simp [z]⟩
    have h_star : μ (star z) = 1 := by
      rw [← units_map_adeleNorm_star, star_locIdele, adeleNorm_locIdele]
      exact h_unram.apply_localNorm_eq_one _ (by simpa using hy)
    have h_norm : z = locIdele (u.below E) (localNorm E u y) := adeleNorm_locIdele u y
    rwa [map_mul, h_star, mul_one, h_norm] at h_sign

/-- If `a * b = 1`, the adeles that are `1` on `A` and `a`, resp. `b`, off `A` are inverse to each
other. -/
lemma adeleOneOn_mul_adeleOneOn_of_mul_eq_one (A : Set (FinPlace E')) {a b : 𝔸f E'}
    (h_mul : a * b = 1) : adeleOneOn A a * adeleOneOn A b = 1 := by
  -- `idem A` is idempotent, so the product is `a * b` off `A` and `1` on `A`.
  unfold adeleOneOn
  linear_combination (1 - idem A) * h_mul + ((1 - a) * (1 - b)) * idem_mul_self A

/-- Let every place of the set `T` of places of `E` be unramified for the step. Then so is every
place of `E'` above a place of `T` or above the conjugate of one. -/
lemma isStepUnramifiedPlace_of_mem_placesAbove {T : Set (FinPlace E)}
    (hT : ∀ w ∈ T, IsStepUnramifiedAt E' μ w) {u : FinPlace E'} (hu : u ∈ placesAbove E' T) :
    IsStepUnramifiedPlace μ u := by
  -- Either `u` lies above `T`, or `star u` does.
  rcases hu with h_below | h_star_below
  · exact hT (u.below E) h_below u rfl
  · exact (hT (star (u.below E)) h_star_below (star u) (below_star u)).of_star

/-- Let `μ` kill the norms of the local units at the places of `A`. For `x` near `0`, a unit idele
congruent to `1` modulo `adeleOneOn A x` lies in `kerCompNorm E' μ`, the kernel of `μ ∘ Nm`. -/
lemma eventually_mem_kerCompNorm_of_apply_localNorm_eq_one {A : Set (FinPlace E')}
    (hA : ∀ u ∈ A, ∀ x : (LocField u)ˣ, v x.val = 1 →
      μ (locIdele (u.below E) (localNorm E u x)) = 1) :
    ∀ᶠ x : 𝔸f E' in nhds (0 : 𝔸f E'), ∀ y ∈ Ô E', ∀ d ∈ idelesUnitOff ∅,
      d.val - adeleOneOn A x * y = 1 → d ∈ kerCompNorm E' μ := by
  -- By compactness (the tube lemma) it is enough to see this at `x = 0`. There such an idele is
  -- `1` off `A`, and on `A` its components are local units, whose norms `μ` kills.
  have h_compact : IsCompact ((Ô E' : Set (𝔸f E')) ×ˢ
      ((idelesUnitOff (∅ : Set (FinPlace E')) : Set (𝔸f E')ˣ) \ (kerCompNorm E' μ).carrier)) :=
    isCompact_Ô.prod (isCompact_idelesUnitOff_empty.diff hμ.isClopen_kerCompNorm.isOpen)
  refine (h_compact.eventually_forall_mem
      (fun x (p : 𝔸f E' × (𝔸f E')ˣ) ↦ p.snd.val - adeleOneOn A x * p.fst) {1}ᶜ ?_).mono
    fun x hx y hy d hd h_eq ↦ by_contra fun h_notMem ↦ hx (y, d) ⟨hy, hd, h_notMem⟩ h_eq
  rintro ⟨y, d⟩ ⟨-, hd, h_notMem⟩
  refine isOpen_ne.mem_nhds fun h_eq ↦
    h_notMem (mem_of_locIdele_mem hμ.isClopen_kerCompNorm.isClosed fun u ↦ ?_)
  show μ (Units.map (adeleNorm E E') (locIdele u (ideleAt u d))) = 1
  rw [adeleNorm_locIdele]
  by_cases hu : u ∈ A
  · exact hA u hu _ (mem_idelesUnitOff.1 hd u (notMem_empty u))
  · have hd_one : ideleAt u d = 1 := Units.ext <| by
      simpa [adeleOneOn, hu, ideleAt] using congrArg (fun z : 𝔸f E' ↦ z u) h_eq
    simp [hd_one]

/-- Let `A` be a set of unramified places. For `x` near `0`, the norm of a unit idele congruent to
`1` modulo `adeleOneOn A x` is killed by `μ`. -/
lemma eventually_mem_kerCompNorm {A : Set (FinPlace E')} (hA : ∀ u ∈ A, IsStepUnramifiedPlace μ u) :
    ∀ᶠ x : 𝔸f E' in nhds (0 : 𝔸f E'), ∀ y ∈ Ô E', ∀ d ∈ idelesUnitOff ∅,
      d.val - adeleOneOn A x * y = 1 → d ∈ kerCompNorm E' μ :=
  eventually_mem_kerCompNorm_of_apply_localNorm_eq_one fun u hu ↦ (hA u hu).apply_localNorm_eq_one

/-- Let the open subgroup `H` contain the integral points that are trivial on `S`, and let no place
of `A` lie above `S`. For `x` near `0`, an integral point `g` over `E` whose matrix over `E'` is
congruent to `1` modulo `adeleOneOn A x` lies in `H`. -/
lemma eventually_mem_of_baseChangeGf_congr {H : Subgroup (Gf E n)} (hH : H.IsOpen)
    {S : Set (FinPlace E)} (hS : stdLevel E n ⊓ Gf.trivialOn n S ≤ H) {A : Set (FinPlace E')}
    (hA : ∀ u ∈ A, u.below E ∉ S) :
    ∀ᶠ x : 𝔸f E' in nhds (0 : 𝔸f E'),
      ∀ Y : Matrix n n (𝔸f E'), (∀ i j : n, Y i j ∈ Ô E') → ∀ g ∈ stdLevel E n,
      (baseChangeGf g : Gf E' n).val.val - adeleOneOn A x • Y = 1 → g ∈ H := by
  -- By compactness (the tube lemma) it is enough to see this at `x = 0`. There such a point is `1`
  -- at the places of `S`, since no place above `S` is in `A`, so it lies in `H`.
  refine ((isCompact_Ô.matrix.prod (isCompact_stdLevel.diff hH)).eventually_forall_mem
      (fun x (p : Matrix n n (𝔸f E') × Gf E n) ↦
        p.snd.val.val.map (finAdeleIncl E E') - adeleOneOn A x • p.fst) {1}ᶜ ?_).mono ?_
  · rintro ⟨Y, g⟩ ⟨-, hg, h_notMem⟩
    refine isOpen_ne.mem_nhds fun h_eq ↦ h_notMem (hS ⟨hg, Gf.mem_trivialOn.2 fun w hw ↦ ?_⟩)
    obtain ⟨u, rfl⟩ := FinPlace.comap_surjective (algebraMap E E') w
    have huA : u ∉ A := fun hu ↦ hA u hu hw
    refine GeneralLinearGroup.ext fun i j ↦ (locMap (algebraMap E E') (w := u) rfl).injective ?_
    have h_entry : (g.val.val.map (finAdeleIncl E E')) i j u = (1 + adeleOneOn A 0 • Y) i j u := by
      rw [eq_add_of_sub_eq h_eq]
    refine h_entry.trans ?_
    by_cases hij : i = j <;> simp [adeleOneOn, hij, huA]
  · intro x hx Y hY g hg h_eq
    by_contra h_notMem
    exact hx (Y, g) ⟨hY, hg, h_notMem⟩ h_eq

/-- The elements `g` of `GL_n(O_u)` with `k * (g - 1)` integral at `u`. For `k` the inverse of an
integral adele `m`, this is the principal congruence subgroup of level `m` at `u`. -/
noncomputable def congruenceLevel {F : Type} [Field F] [NumberField F] (n : Type) [Fintype n]
    [DecidableEq n] (k : 𝔸f F) (u : FinPlace F) :
    Subgroup (GL n (LocField u)) :=
  congruenceGL ((v.leSubmodule 1).comap (.mulLeft v.integer (k u))) id

/-- An element `g` of `GL_n` of the completion at `u` lies in `congruenceLevel n k u` exactly when
it lies in `GL_n(O_u)` and `k * (g - 1)` has integral entries at `u`. -/
lemma mem_congruenceLevel {k : 𝔸f E'} {u : FinPlace E'} {g : GL n (LocField u)} :
    g ∈ congruenceLevel n k u ↔ g ∈ localIntGL n u ∧ ∀ i j : n, k u * (g.val - 1) i j ∈ LocInt u :=
  .rfl

/-- Let `k` be the inverse of an integral adele `m`. Then `g` lies in the level given by
`congruenceLevel n k` at the places above `S` and their conjugates exactly when `k * (g - 1)` is
integral at these places: the integrality of `g` itself follows. -/
lemma mem_localLevel_congruenceLevel {m : Ô E'} {k : 𝔸f E'} (hmk : m * k = 1)
    (S : Set (FinPlace E)) (g : Gf E' n) :
    g ∈ localLevel n (placesAbove E' S) (congruenceLevel n k) ↔
      ∀ i j : n, idem (placesAbove E' S) * k * (g.val.val - 1) i j ∈ Ô E' := by
  -- The congruence makes `g` integral (multiply by `m`), and the entries of `g⁻¹` at `u` are
  -- conjugate to those of `g` at `star u`.
  simp only [mem_congruenceLevel, mem_localLevel, mul_assoc, idem_mul_mem_Ô, finAdele_mul_apply,
    ← atPlace_sub_one_apply, forall_and, mem_intGL]
  -- What is left is integrality of `g` and `g⁻¹` and the congruence, at each place above `S`. The
  -- congruence implies the rest; it matches the right side up to the order of the quantifiers.
  have h_swap : (∀ u ∈ placesAbove E' S, ∀ i j : n, k u * ((g.atPlace u).val - 1) i j ∈ LocInt u) ↔
      ∀ i j : n, ∀ u ∈ placesAbove E' S, v (k u * ((g.atPlace u).val - 1) i j) ≤ 1 :=
    ⟨fun h i j u hu ↦ h u hu i j, fun h u hu i j ↦ h i j u hu⟩
  refine (and_iff_right_of_imp fun h_cong ↦ ?_).trans h_swap
  have h_int (u : FinPlace E') (hu : u ∈ placesAbove E' S) (i j : n) :
      (g.atPlace u).val i j ∈ LocInt u := by
    have hm_int : (m : 𝔸f E') u ∈ LocInt u := mem_Ô.1 m.prop u
    simpa [← mul_assoc, ← finAdele_mul_apply, hmk, sub_eq_add_neg, add_mem_cancel_right,
      Matrix.one_apply, ite_mem] using mul_mem hm_int (h_cong u hu i j)
  refine ⟨h_int, fun u hu i j ↦ ?_⟩
  have h_int_star : (g.atPlace (star u)).val j i ∈ LocInt (star u) :=
    h_int (star u) (star_mem_placesAbove.2 hu) j i
  rw [g.atPlace_star rfl] at h_int_star
  exact (v_locMap_le_one_iff ..).1 h_int_star

/-- The integral adeles are integrally closed in the finite adeles, as each local ring of integers
is in its field. -/
lemma isIntegrallyClosedIn_Ô : IsIntegrallyClosedIn (Ô E') (𝔸f E') := by
  refine Subring.isIntegrallyClosedIn_iff.mpr fun x hx ↦ mem_Ô.mpr fun u ↦ ?_
  exact (Valuation.integer.integers (v.comap (evalAt u))).mem_of_integral
    (hx.map_of_comp_eq (Subring.inclusion (iInf_le _ u)) 1 rfl)

variable (σ) in
include hμ in
/-- There is an integral adele `c` of `E'` fixed by `σ` such that `c - star c` is a unit. -/
lemma exists_intAdeleMap_eq_isUnit_sub_star :
    ∃ c : Ô E', intAdeleMap σ c = c ∧ IsUnit (c - star c) := by
  -- Take the image of an integral adele `z` of `E` with `z - star z` a unit.
  obtain ⟨z, hz⟩ : ∃ z : Ô E, IsUnit (z - star z) := exists_isUnit_sub_star_Ô
  let c : Ô E' := intAdeleMap (algebraMap E E') z
  have hc_sub : c - star c = intAdeleMap (algebraMap E E') (z - star z) :=
    Subtype.ext (by simp [c, intAdeleMap, adeleMap_star])
  refine ⟨c, Subtype.ext (by simp [c, intAdeleMap, mem_range_finAdeleIncl_iff.1]), ?_⟩
  simpa only [hc_sub] using hz.map (intAdeleMap (algebraMap E E'))

/-- Let `m * k = 1` with `k` fixed by `σ`. Then the level given by `congruenceLevel n k` at the
places above `S` and their conjugates is stable under `σ`. -/
lemma galoisGf_mem_localLevel_congruenceLevel_iff {m : Ô E'} {k : 𝔸f E'} (hmk : m * k = 1)
    (hk_fixed : adeleMap (σ : E' →+* E') k = k) (S : Set (FinPlace E)) (g : Gf E' n) :
    galoisGf σ g ∈ localLevel n (placesAbove E' S) (congruenceLevel n k) ↔
      g ∈ localLevel n (placesAbove E' S) (congruenceLevel n k) := by
  -- `σ` fixes `idem (placesAbove E' S) * k` and preserves integrality.
  have h_apply (i j : n) :
      (galoisGf σ g).val.val i j = adeleMap (σ : E' →+* E') (g.val.val i j) := rfl
  have h_entry (i j : n) : idem (placesAbove E' S) * k * ((galoisGf σ g).val.val - 1) i j =
      adeleMap (σ : E' →+* E') (idem (placesAbove E' S) * k * (g.val.val - 1) i j) := by
    simp [h_apply, hk_fixed, Matrix.one_apply, adeleMap_idem_placesAbove]
  simp only [mem_localLevel_congruenceLevel hmk, h_entry, adeleMap_mem_Ô]

/-- Let `m` be an integral adele fixed by `star`, with an inverse `k` fixed by `σ`. Suppose that
`σ` is tame at level `e * m` for every integral `e` that it fixes, and that `μ` kills the norms of
the unit ideles congruent to `1` modulo `m`. Then the principal congruence level of `m` above any
`S` is a matching level. -/
lemma isMatchingLevel_congruenceLevel {m : Ô E'} {k : 𝔸f E'} (hmk : m * k = 1)
    (hm_star : star m = m) (hk_fixed : adeleMap (σ : E' →+* E') k = k)
    (h_tame : ∀ e : Ô E', intAdeleMap σ e = e →
      IsTameAtLevel (intAdeleMap σ) (finrank E E') (e * m))
    (h_idele : ∀ y ∈ Ô E', ∀ d ∈ idelesUnitOff ∅,
      d.val - (m : 𝔸f E') * y = 1 → d ∈ kerCompNorm E' μ)
    (S : Set (FinPlace E)) :
    IsMatchingLevel σ μ S (localLevel n (placesAbove E' S) (congruenceLevel n k)) := by
  -- Apply `cocyclesSplit_and_isMatchingPair_of_congruence` to the ring `Ô E'`, the idempotent `e`
  -- of the places above `S` and the level `e * m`.
  let L : Subgroup (Gf E' n) := localLevel n (placesAbove E' S) (congruenceLevel n k)
  have mem_L_iff_entries (g : Gf E' n) :
      g ∈ L ↔ ∀ i j : n, idem (placesAbove E' S) * k * (g.val.val - 1) i j ∈ Ô E' :=
    mem_localLevel_congruenceLevel hmk S g
  have h_stable (g : Gf E' n) : galoisGf σ g ∈ L ↔ g ∈ L :=
    galoisGf_mem_localLevel_congruenceLevel_iff hmk hk_fixed S g
  have h_open : L.IsOpen := by
    show IsOpen {g : Gf E' n | g ∈ L}
    simp only [mem_L_iff_entries]
    exact isOpen_Ô.matrix.preimage_of_continuous
  have mem_L_iff_lift (g : Gf E' n) : g ∈ L ↔ ∃ Y : Matrix n n (Ô E'),
      Y.map (Ô E').subtype = (idem (placesAbove E' S) * k) • (g.val.val - 1) := by
    rw [mem_L_iff_entries g]
    refine ⟨fun h_int ↦ ⟨fun i j ↦ ⟨_, h_int i j⟩, rfl⟩, fun ⟨Y, hY⟩ i j ↦ ?_⟩
    exact mem_of_eq_of_mem (congr_fun₂ hY i j).symm (Y i j).prop
  -- The idempotent `e` is fixed by `σ` and `star`, and `e * k` inverts `e * m` on the `e`-part.
  let e : Ô E' := ⟨idem (placesAbove E' S), idem_mem_Ô _⟩
  have he_fixed : intAdeleMap σ e = e :=
    Subtype.ext (by simp [e, intAdeleMap, adeleMap_idem_placesAbove])
  have he_star : star e = e := Subtype.ext (by simp [e, star_idem, preimage])
  have hem_star : star (e * m) = e * m := by rw [star_mul', he_star, hm_star]
  have hem_mul_ek : (e * m).val * (e * k) = e := by
    rw [MulMemClass.coe_mul, mul_mul_mul_comm]
    simp [e, hmk, idem_mul_self]
  have he_mul_ek : (e : 𝔸f E') * (e * k) = e * k := by simp [e, ← mul_assoc, idem_mul_self]
  -- An idele that, like its inverse, is `1` modulo `m` is a unit idele, so `μ` kills its norm.
  have h_mem_ker (y y' : Ô E') (h_inv : (1 + (m * y).val) * (1 + (m * y').val) = 1) :
      .mkOfMulEqOne _ _ h_inv ∈ kerCompNorm E' μ := by
    have h_unit : Units.mkOfMulEqOne _ _ h_inv ∈ idelesUnitOff (∅ : Set (FinPlace E')) :=
      idelesUnitOff_empty.ge ((Submonoid.mem_units_iff ..).2
        ⟨(1 + m * y).prop, (1 + m * y').prop⟩)
    exact h_idele y y.prop _ h_unit (add_sub_cancel_right _ _)
  -- The inputs on `Ô E'`: `σ` is tame at level `0`, and commutes with `star` and with the
  -- inclusion into `𝔸f E'`.
  have h_tame_zero : IsTameAtLevel (intAdeleMap σ) (finrank E E') (0 : Ô E') := by
    simpa only [zero_mul] using h_tame 0 (map_zero _)
  obtain ⟨c, hc_fixed, hc_unit⟩ := exists_intAdeleMap_eq_isUnit_sub_star σ
  have h_star_comm (x : Ô E') :
      intAdeleMap (σ : E' →+* E') (star x) = star (intAdeleMap (σ : E' →+* E') x) :=
    Subtype.ext (adeleMap_star _ x.val)
  have h_starModule : StarModule (Ô E') (𝔸f E') := ⟨fun r x ↦ star_mul' r.val x⟩
  have h_algebraMap (x : Ô E') : algebraMap (Ô E') (𝔸f E') (intAdeleMap σ x) =
      adeleMap (σ : E' →+* E') (algebraMap (Ô E') (𝔸f E') x) := by
    simp [intAdeleMap, Algebra.algebraMap_ofSubring]
  obtain ⟨h_split, h_pair⟩ :=
    cocyclesSplit_and_isMatchingPair_of_congruence (M := m) (v := e * k) e isProfiniteRing_intAdeles
      h_tame_zero
      hc_fixed hc_unit hem_star (h_tame e he_fixed) h_star_comm h_starModule isIntegrallyClosedIn_Ô
      (adeleMap_star σ) rfl (fun g ↦ (h_stable g).2) h_algebraMap hem_mul_ek he_mul_ek
      mem_L_iff_lift h_mem_ker
  exact
    { isOpen := h_open
      galoisGf_mem_iff := h_stable
      cocyclesSplit := h_split
      isMatchingPairAbove_indicator := h_pair }

/-- At a place `u` of `A` the adele `adeleOneOn A x` is `1`, so the level
`congruenceLevel n (adeleOneOn A x) u` is all of `GL_n(O_u)`. -/
lemma congruenceLevel_adeleOneOn_eq_localIntGL_of_mem {A : Set (FinPlace E')} (x : 𝔸f E')
    {u : FinPlace E'} (hu : u ∈ A) : congruenceLevel n (adeleOneOn A x) u = localIntGL n u := by
  ext g
  simp +contextual [adeleOneOn, mem_congruenceLevel, mem_intGL, sub_mem, hu, Matrix.one_apply,
    ite_mem]

/-- Let `m * k = 1`, and let `H` contain every integral point `g` over `E` whose matrix over `E'` is
congruent to `1` modulo `m`. Then `H` contains every point over `E` whose base change lies in
`congruenceLevel n k u` at every place `u` of `E'`, as `g - 1 = m • k • (g - 1)`. -/
lemma comap_localLevel_congruenceLevel_le {H : Subgroup (Gf E n)} {m : Ô E'} {k : 𝔸f E'}
    (hmk : m * k = 1)
    (h_mem_of_congr : ∀ Y : Matrix n n (𝔸f E'), (∀ i j : n, Y i j ∈ Ô E') → ∀ g ∈ stdLevel E n,
      (baseChangeGf g : Gf E' n).val.val - (m : 𝔸f E') • Y = 1 → g ∈ H) :
    (localLevel n univ (congruenceLevel n k)).comap baseChangeGf ≤ H := by
  intro g hg
  have h_at (u : FinPlace E') : (baseChangeGf g : Gf E' n).atPlace u ∈ congruenceLevel n k u :=
    mem_localLevel.1 hg u (mem_univ u)
  have hg_int : g ∈ stdLevel E n := by
    rw [← baseChangeGf_mem_stdLevel (E' := E'), mem_stdLevel_iff]
    exact fun u ↦ (mem_congruenceLevel.1 (h_at u)).left
  let Y : Matrix n n (𝔸f E') := k • ((baseChangeGf g : Gf E' n).val.val - 1)
  have hY_int (i j : n) : Y i j ∈ Ô E' := by
    refine mem_Ô.2 fun u ↦ ?_
    show k u * ((baseChangeGf g : Gf E' n).val.val - 1) i j u ∈ LocInt u
    simpa only [atPlace_sub_one_apply] using (mem_congruenceLevel.1 (h_at u)).right i j
  have h_eq : (baseChangeGf g : Gf E' n).val.val - (m : 𝔸f E') • Y = 1 := by
    rw [smul_smul, hmk, one_smul, sub_sub_self]
  exact h_mem_of_congr Y hY_int g hg_int h_eq

include hσ hμ

/-- For a step `E' / E` and `σ ≠ 1` there is an integer `C ≠ 0` with the following property. Let
`m` be an integral adele of `E'` fixed by `σ` whose reduction vanishes at every place `u` of `E'`
that divides `C` and has all of `Gal(E'/E)` as inertia group (a totally ramified place). Then `σ`
acts tamely on the integral adeles at level `m` (`IsTameAtLevel`). -/
lemma exists_isTameAtLevel_intAdeleMap :
    ∃ C : ℕ, C ≠ 0 ∧ ∀ m : Ô E', intAdeleMap σ m = m →
      (∀ u : FinPlace E', (C : 𝓞 E') ∈ u.asIdeal →
        (∀ g : Gal(E'/E), g ∈ u.asIdeal.inertia Gal(E'/E)) → reduceAt u m = 0) →
      IsTameAtLevel (intAdeleMap σ) (finrank E E') m := by
  -- `C` is the absolute norm of the ideal of `σ • x - x`, for an integer `x` moved by `σ`. The main
  -- point is the last clause of `IsTameAtLevel`: a prime `P` modulo which `σ ^ i` is trivial
  -- contains `m`.
  obtain ⟨e, he⟩ : ∃ e : 𝓞 E', Algebra.trace E E' e = 1 := hμ.exists_trace_eq_one
  have h_pow : Function.Bijective fun j : Fin (finrank E E') ↦ σ ^ j.val :=
    bijective_pow_of_ne_one_of_prime_finrank hσ
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 E', σ • x ≠ x :=
    not_forall.1 ((IsGaloisGroup.faithful (𝓞 E) (B := 𝓞 E')).eq_of_smul_eq_smul.mt hσ)
  have hC : ((span {σ • x - x}).absNorm : 𝓞 E') ≠ 0 := by
    simpa [absNorm_eq_zero_iff, sub_eq_zero] using hx
  refine ⟨(span {σ • x - x}).absNorm, mod_cast hC, fun m hm h_red ↦ ⟨hm, ?_, ?_, finrank_pos, ?_⟩⟩
  · -- The powers of `σ` exhaust the Galois group, so the sum is the trace of `e`, which is `1`.
    refine ⟨algebraMap (𝓞 E') (Ô E') e, 0, Subtype.ext ?_⟩
    have h_trace : ∑ τ : Gal(E'/E), τ (e : E') = 1 := by
      rw [← trace_eq_sum_automorphisms, he, map_one]
    simpa [← h_pow.sum_comp, adeleMap_gal_pow, Finset.sum_range, sub_eq_zero] using
      congrArg (algebraMap E' (𝔸f E')) h_trace
  · -- `σ ^ finrank E E' = 1` on the finite adeles.
    ext y
    simp [adeleMap_pow_finrank_eq_one]
  -- `σ ^ i` generates the Galois group and acts trivially modulo the prime `u` of `𝓞 E'` under `P`.
  rintro i ⟨hi_pos : 0 < i, hi_lt : i < finrank E E'⟩ P _ hP
  have hi_ne : σ ^ i ≠ 1 := by
    simpa [hi_pos.ne'] using h_pow.injective.ne (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨0, finrank_pos⟩)
  have hi_mem : σ ^ i ∈ (P.under (𝓞 E')).inertia Gal(E'/E) := by
    intro y
    -- The image of `(σ ^ i) • y - y` in the integral adeles is `(σ ^ i) ȳ - ȳ` for the image `ȳ`
    -- of `y`, which is in `P`.
    have h_smul : ((σ ^ i • y : 𝓞 E') : E') = (σ ^ i) (y : E') := rfl
    have h_map : algebraMap (𝓞 E') (Ô E') ((σ ^ i) • y - y) =
        (intAdeleMap σ ^ i) (algebraMap (𝓞 E') (Ô E') y) - algebraMap (𝓞 E') (Ô E') y :=
      Subtype.ext (by simp [adeleMap_gal_pow, h_smul, -AlgEquiv.coe_pow])
    exact mem_comap.2 (mem_of_eq_of_mem h_map (hP _))
  have h_inertia : ∀ g : Gal(E'/E), g ∈ (P.under (𝓞 E')).inertia Gal(E'/E) :=
    (bijective_pow_of_ne_one_of_prime_finrank hi_ne).surjective.forall.2 fun j ↦ pow_mem hi_mem j
  -- So `u` contains `σ • x - x` and its norm `C`; in particular `u` is a place.
  have hC_mem : ((span {σ • x - x}).absNorm : 𝓞 E') ∈ P.under (𝓞 E') :=
    (span_singleton_le_iff_mem _).2 (h_inertia σ x) (absNorm_mem _)
  let u : FinPlace E' := ⟨P.under (𝓞 E'), inferInstance, fun h_bot ↦ hC (h_bot.le hC_mem)⟩
  have hm_red : m ∈ RingHom.ker (reduceAt u) := h_red u hC_mem h_inertia
  -- The kernel of reduction at `u` contains `C ≠ 0`, so it is generated by its contraction `u` to
  -- `𝓞 E'` (`map_under_Ô`), and `u` lies in `P`.
  rw [← map_under_Ô hC (I := RingHom.ker (reduceAt u)) (algebraMap_ResField_eq_zero.2 hC_mem)]
    at hm_red
  exact map_le_of_le_comap (fun _ ↦ algebraMap_ResField_eq_zero.1) hm_red

/-- Let `E'/E` be a step with character `μ` (`IsStep`): `E` contains a primitive 5040th root of
unity, and `E'` is a CM field Galois over `E` of prime degree. Let `σ ≠ 1` in `Gal(E'/E)` and let
`H` be an open subgroup of the finite adelic unitary group over `E`. Then some family `K` of
subgroups `K u` of `GL n` over the completions `E'_u` at the finite places `u` is a base change
level below `H` (`IsBaseChangeLevel σ μ H K`). -/
lemma exists_isBaseChangeLevel {H : Subgroup (Gf E n)} (hH : H.IsOpen) :
    ∃ K : (u : FinPlace E') → Subgroup (GL n (LocField u)), IsBaseChangeLevel σ μ H K := by
  -- Call `w` good if it is unramified and `w`, `star w` avoid the finite set `S₀` below. Let `A`
  -- be the places of `E'` above the good places and their conjugates, and `m` the integral adele
  -- that is `1` on `A` and a sufficiently divisible integer `N * C` off `A`. Take for `K u` the
  -- principal congruence subgroup of level `m`.
  obtain ⟨C, hC, h_tame⟩ := exists_isTameAtLevel_intAdeleMap hσ
  -- `S₀` avoids the places at which `H` is maximal (`hS₀_good`), and `H` contains the integral
  -- points that are trivial on `S₀` (`hS₀_le`).
  obtain ⟨S₀, hS₀_good, hS₀_le⟩ := exists_inf_trivialOn_le hH
  let A : Set (FinPlace E') := placesAbove E' {w | IsStepUnramifiedAt E' μ w ∧ w ∉ conjClosure S₀}
  have hA_unram (u : FinPlace E') (hu : u ∈ A) : IsStepUnramifiedPlace μ u :=
    isStepUnramifiedPlace_of_mem_placesAbove (fun w hw ↦ hw.left) hu
  have hA_off (u : FinPlace E') (hu : u ∈ A) : u.below E ∉ (S₀ : Set (FinPlace E)) := by
    rcases hu with ⟨-, h_notMem⟩ | ⟨-, h_notMem⟩
    · exact fun hS₀ ↦ h_notMem (.inl hS₀)
    · exact fun hS₀ ↦ h_notMem (.inr (by simpa using hS₀))
  -- Both congruence conditions hold at `x = N * C` for a suitable `N ≠ 0`.
  obtain ⟨N, hN, h_small⟩ := mem_nhds_zero_finAdele_iff.1
    ((eventually_mem_kerCompNorm hA_unram).and
      (eventually_mem_of_baseChangeGf_congr hH hS₀_le hA_off))
  obtain ⟨h_idele, h_group⟩ := h_small C (by simp)
  let m : Ô E' := N * C + ⟨idem A, idem_mem_Ô A⟩ * (1 - N * C)
  have hm : adeleOneOn A (N * C) = m := by simp [adeleOneOn, m]
  rw [hm] at h_idele h_group
  -- `k` is the inverse of `m` in the adeles.
  let k : 𝔸f E' := adeleOneOn A (algebraMap E' (𝔸f E') (N * C)⁻¹)
  have hmk : m * k = 1 := by
    rw [← hm]
    refine adeleOneOn_mul_adeleOneOn_of_mul_eq_one A ?_
    have h_ne : (N * C : E') ≠ 0 := by positivity
    simpa only [map_mul, map_natCast, map_one] using
      congrArg (algebraMap E' (𝔸f E')) (mul_inv_cancel₀ h_ne)
  have hm_star : star m = m := Subtype.ext (by simp [m, A, star_idem, preimage])
  have hk_fixed : adeleMap (σ : E' →+* E') k = k := by
    simp [k, A, adeleOneOn, adeleMap_idem_placesAbove]
  have hm_fixed : intAdeleMap σ m = m :=
    Subtype.ext (by simp [m, A, intAdeleMap, adeleMap_idem_placesAbove])
  -- `σ` is tame at `e * m` for every fixed `e`: a totally ramified place is off `A`, so `m = N * C`
  -- there, which vanishes modulo a place dividing `C`.
  have h_tame_m (e : Ô E') (he_fixed : intAdeleMap σ e = e) :
      IsTameAtLevel (intAdeleMap σ) (finrank E E') (e * m) := by
    refine h_tame (e * m) (by rw [map_mul, he_fixed, hm_fixed]) fun u hCu h_inertia ↦ ?_
    have huA : u ∉ A := fun hu ↦
      (hA_unram u hu).exists_notMem_inertia.elim fun τ hτ ↦ hτ (h_inertia τ)
    have hC_red : (C : ResField u) = 0 := by simpa using algebraMap_ResField_eq_zero.2 hCu
    simp [m, hC_red, huA]
  refine ⟨congruenceLevel n k,
    { le_localIntGL := fun u g hg ↦ (mem_congruenceLevel.1 hg).left
      isMatchingLevel := isMatchingLevel_congruenceLevel hmk hm_star hk_fixed h_tame_m h_idele
      comap_le := comap_localLevel_congruenceLevel_le hmk h_group
      eq_localIntGL := fun w h_unram hH_max u hu ↦ ?_ }⟩
  -- Such a place `w` is good, so above it `k u = 1` and the level is all of `GL_n(O_u)`.
  have hw_good : {w} ⊆ {w | IsStepUnramifiedAt E' μ w ∧ w ∉ conjClosure S₀} :=
    singleton_subset_iff.2 ⟨h_unram, not_or.2 (hS₀_good w hH_max)⟩
  have huA : u ∈ A := hu.imp (fun h ↦ hw_good h) fun h ↦ hw_good h
  exact congruenceLevel_adeleOneOn_eq_localIntGL_of_mem _ huA

end New

end BaseChangeLevel
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.TwistedTraceIdentity
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Twisted trace identity for a step E'/E of CM fields of prime degree

The main result is `New.twisted_trace_identity`. For a step `E'/E` (`New.IsStep`) of prime degree,
it compares a `σ`-twisted trace on forms over `E'` with a trace on forms over `E`, on the definite
unitary groups of `New.stdSpace`, for matching pairs of test functions. Both sides are expanded by
`New.Space.isSampleTotal_twisted_trace` as weighted sums over samples of pairs
(`New.IsSampleTotal`).

## Main definitions and results

* `New.IsSampleTotal`: a number `a` is a weighted sum of `F` over finitely many points, and the
  weighted number of moves from these points to each relevant point is `c`.
* `New.IsSampleTotal.mul_eq_mul_of_bijOn`: two such sums `a`, `b` with weights `c`, `d` satisfy
  `b * c = d * a` when a map between the point sets matches values and moves.
* `New.Weight.baseChange`: the weight of `E'` that has at each infinite place the data of `κ` at the
  place below.
* `New.exists_trace_mul_weightRep_eq_of_twistedNorm_eq`: the twisted character of `κ.baseChange` at
  `δ` is the character of `κ` at the norm of `δ`.

Notions from other files:
* `New.Space.forms V κ`: the forms of weight `κ` on a space `V`, smooth functions `ψ` on the finite
  adelic unitary group `Gf E n` (`U (1 : Matrix n n (𝔸f E))`; `U V.J` is the rational one) with
  `ψ (V.embFin γ * g) = ρ γ (ψ g)` for rational `γ`, where `ρ` is `V.weightRep κ.fst κ.snd` and
  `V.embFin` embeds the rational unitary group; `V.formTranslation κ` is right translation on them.
* `levelSpace π L`: the vectors fixed by `π k` for every `k ∈ L`.
* `New.IsOperatorOf π L T φ`: `T` is the Hecke operator of `φ` on the `L`-fixed vectors.
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.twistedNorm τ p δ`: the product `δ * τ δ * ⋯ * τ^[p - 1] δ`.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

/-! ## Double counting of moves between weighted samples of pairs -/

/-!
## The twisted trace of a Hecke operator as a sum over a sample

The moves from a pair `(x, γ)` to a pair `(y, δ)` are the rational `g` with `y⁻¹ * j g * x ∈ K`
and `g⁻¹ * δ * τ g = γ`, where `j` is `V.embFin`.
-/

/-!
## Base change of weights and twisted characters at the norm

A weight `κ` (`New.Weight`) is a Young diagram `κ.fst` and a power `κ.snd` of the determinant at
each infinite place, and `New.Space.weightRep` is the representation of the rational unitary
group that it defines.
-/

/-!
## The twisted trace identity for matching pairs

Conventions: `New.galoisGf σ` is the action of `σ` on `New.Gf E' n`, `New.baseChangeGf` the
inclusion of `New.Gf E n` into `New.Gf E' n`, and `New.IsMatchingPair` the matching condition
between a function `f` over `E` and a function `φ` over `E'` (on `New.Gf E' n`, written `U 1`).
-/

section TwistedTraceIdentity

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Module _root_.Matrix.Module _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New _root_.GRHReadable.New.U _root_.GRHReadable.New.Space

attribute [local implicit_reducible] stdSpace

/-- Let `C` be a class of `σ`-fixed polynomials over `E'` with norm roots `z P` (`IsNormRoot`: among
other things, the twisted norm `z * σ z * ⋯` of `z P` has root quotient `g` at each adelic `g` of
characteristic polynomial `P`). To each rational `ν` with characteristic polynomial `q ν` in `C`
belong a rational `A ν` and an adelic `B ν`, compatible with conjugation, such that for `δ` with
`δ * ω ν = ν * δ` (`ω` the action of `σ`) a root quotient `r` of `z (q ν)` at `e ν`
(`r * z(e ν)ᴴ = z(e ν)`) makes `r⁻¹ * e δ` the twisted conjugate of `e (A ν * δ)` by `B ν`; `e`
includes rational into finite adelic unitary points, and `U 1` is the rational unitary group
`U (1 : Matrix n n E')`. -/
lemma New.exists_isRootQuotient_of_isNormRoot {E E' n : Type} [Field E] [CMType E] [Field E']
  [Algebra E E']
    [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} (hσ : σ ≠ 1) {μ : (𝔸f E)ˣ →* ℂˣ} [CMTypeOver E E']
    [IsStep (E := E) E' μ] {C : E'[X] → Prop} {z : E'[X] → (𝔸f E')[X]}
    (hC : ∀ P : E'[X], C P → σ • P = P) (hz : ∀ P : E'[X], C P →
      IsNormRoot n (adeleMap σ) (finrank E E') 1 (kerCompNorm E' μ) (P.map (algebraMap E' (𝔸f E')))
        (z P)) :
    let e : U (1 : Matrix n n E') →* Gf E' n :=
      U.map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
        (map_one (algebraMap E' (𝔸f E')).mapMatrix)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    let q (δ : U (1 : Matrix n n E')) : E'[X] := (δ : Matrix n n E').charpoly
    ∃ (A : U (1 : Matrix n n E') → U (1 : Matrix n n E')) (B : U (1 : Matrix n n E') → Gf E' n),
      (∀ {ν ν' : U (1 : Matrix n n E')} (g : U (1 : Matrix n n E')), C (q ν) → SemiconjBy g ν ν' →
        C (q ν') ∧ A ν' = g * A ν * g⁻¹ ∧ B ν' = e g * B ν * (e g)⁻¹) ∧
      ∀ {ν δ : U (1 : Matrix n n E')}, C (q ν) → SemiconjBy δ (ω ν) ν → ∃ r : Gf E' n,
        IsUnit (aeval (e ν : Matrix n n (𝔸f E')) (z (q ν))) ∧
        IsRootQuotient (e ν) (z (q ν)) r ∧
        r⁻¹ * e δ = (B ν)⁻¹ * e (A ν * δ) * galoisGf σ (B ν) := by
  intro e ω q
  have e_ω (δ : U 1) : e (ω δ) = galoisGf σ (e δ) := by
    simp +zetaDelta [U.map, Gf.val_ext_iff, Units.ext_iff, ← ext_iff]
  -- `exists_isUnit_aeval_and_isRootQuotient_le` completes `z P` to `x = z₀ * σ b * z P` with `z₀`
  -- rational and `x` invertible at `e ν` when `P = q ν`. Put `A ν = z₀(ν) / z₀(ν)ᴴ` and
  -- `B ν = x(ν) / x(ν)ᴴ`, the roots (`IsRootQuotient`) for `z₀` and `x`; `B ν` is also a root for
  -- `b`.
  have h_global (P : E'[X]) (hP : ∃ δ : U 1, q δ = P ∧ C (q δ)) :
      ∃ (z₀ : E'[X]) (b : (𝔸f E')[X]), ∀ ν : U 1, q ν = P →
        let x : (𝔸f E')[X] := z₀.map (algebraMap E' (𝔸f E')) * (b.map (adeleMap ↑σ) * z P)
        IsUnit (aeval (e ν : Matrix n n (𝔸f E')) x) ∧
          IsRootQuotient (e ν) x ≤ IsRootQuotient (e ν) b := by
    obtain ⟨δ, rfl, hδ⟩ := hP
    exact New.exists_isUnit_aeval_and_isRootQuotient_le hσ (hC _ hδ) (hz _ hδ)
  choose! z₀ b hb using h_global
  replace hb {ν : U 1} (hν_C : C (q ν)) := hb (q ν) ⟨ν, rfl, hν_C⟩ ν rfl
  -- `x(e ν)` is a product of commuting matrices, so each factor is invertible.
  have h_unit {ν : U 1} (hν_C : C (q ν)) :
      IsUnit (aeval (e ν : Matrix n n (𝔸f E')) (z₀ (q ν))) ∧
        IsUnit (aeval (e ν : Matrix n n (𝔸f E')) ((b (q ν)).map (adeleMap (σ : E' →+* E')))) ∧
        IsUnit (aeval (e ν : Matrix n n (𝔸f E')) (z (q ν))) := by
    simpa using (hb hν_C).left
  have h_unit_rat {ν : U 1} (hν_C : C (q ν)) : IsUnit (aeval (ν : Matrix n n E') (z₀ (q ν))) := by
    -- `e ν` is `ν` with `algebraMap E' (𝔸f E')` applied to the entries.
    refine isUnit_of_mapMatrix (algebraMap E' (𝔸f E')) ?_
    rw [RingHom.mapMatrix_apply, map_aeval_matrix]
    simpa [e, U.map] using (h_unit hν_C).left
  -- `A ν` and `B ν` are the unique roots for `z₀` at `ν` and for `x` at `e ν`.
  choose! A hA hA_uniq using fun ν (hν_C : C (q ν)) ↦ existsUnique_isRootQuotient (h_unit_rat hν_C)
  choose! B hB hB_uniq using fun ν (hν_C : C (q ν)) ↦ existsUnique_isRootQuotient (hb hν_C).left
  refine ⟨A, B, fun {ν ν'} g hν_C hg ↦ ?_, fun {ν δ} hν_C hν ↦ ?_⟩
  · -- Conjugate elements have the same `q`, and roots are unique.
    have hq : q ν = q ν' := by simp [q, ← mul_inv_eq_of_eq_mul hg]
    have hν'_C : C (q ν') := by rwa [← hq]
    refine ⟨hν'_C, (hA_uniq _ hν'_C _ ?_).symm, (hB_uniq _ hν'_C _ ?_).symm⟩
    · simpa [← hq] using isRootQuotient_conj hg.symm (hA ν hν_C)
    · simpa [← hq] using isRootQuotient_conj (hg.map e).symm (hB ν hν_C)
  · -- Roots multiply: the roots for the three factors of `x` have product `B ν`.
    obtain ⟨-, -, h_unit_z⟩ := h_unit hν_C
    obtain ⟨r, hr, -⟩ := existsUnique_isRootQuotient h_unit_z
    have h_comm : e ν * e δ = e δ * galoisGf σ (e ν) := by
      simpa only [map_mul, e_ω] using congrArg e hν.symm
    have h_σb :
        IsRootQuotient (e ν) ((b (q ν)).map (adeleMap ↑σ)) ↑(e δ * galoisGf σ (B ν) * (e δ)⁻¹) :=
      isRootQuotient_conj h_comm (isRootQuotient_map _ ((hb hν_C).right _ (hB ν hν_C)))
    have h_prod : e (A ν) * (e δ * galoisGf σ (B ν) * (e δ)⁻¹ * r) = B ν :=
      hB_uniq _ hν_C _ ((isRootQuotient_map _ (hA ν hν_C)).mul (h_σb.mul hr))
    refine ⟨r, h_unit_z, hr, ?_⟩
    rw [map_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
    nth_rw 1 [← h_prod]
    group

section MatchingRoots

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [Algebra E E'] [Fintype n] [DecidableEq n]
  [CMTypeOver E E']

variable {σ : Gal(E'/E)} {j : U (1 : Matrix n n E) →* U (1 : Matrix n n E')}
  {ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E')} {e : U (1 : Matrix n n E') →* Gf E' n}
  {K : Subgroup (Gf E' n)} {f : Gf E n → ℂ} {φ : U (1 : Matrix n n (𝔸f E')) → ℂ}
  {Good : U (1 : Matrix n n E') → Prop} {A : U (1 : Matrix n n E') → U (1 : Matrix n n E')}
  {B : U (1 : Matrix n n E') → Gf E' n}

/-- The maps of `New.twisted_trace_identity` satisfy `IsBaseChangeMaps` for `σ ≠ 1` over a step
`E'/E`: base change `j` of rational points, the action `ω` of `σ` on rational points over `E'`, and
the inclusion `e` of rational into finite adelic points. -/
lemma New.isBaseChangeMaps (μ : (𝔸f E)ˣ →* ℂˣ) [IsStep (E := E) E' μ] (hσ : σ ≠ 1) :
    let j : U (1 : Matrix n n E) →* U (1 : Matrix n n E') :=
      U.map (algebraMap E E') (map_star_CM (algebraMap E E')) (map_one (algebraMap E E').mapMatrix)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    let e : U (1 : Matrix n n E') →* Gf E' n :=
      U.map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
        (map_one (algebraMap E' (𝔸f E')).mapMatrix)
    New.IsBaseChangeMaps σ j ω e := by
  intro j ω e
  have ⟨j_inj, e_inj, e_ω, e_j, ω_j, σ_bc⟩ :
      Injective j ∧ Injective e ∧ (∀ δ : U (1 : Matrix n n E'), e (ω δ) = galoisGf σ (e δ)) ∧
      (∀ γ : U (1 : Matrix n n E), e (j γ) = baseChangeGf ((stdSpace E n).embFin γ)) ∧
      (∀ γ : U (1 : Matrix n n E), ω (j γ) = j γ) ∧
      ∀ g : Gf E n, galoisGf σ (baseChangeGf g) = baseChangeGf g := by
    simp +zetaDelta [baseChangeGf, U.map, DFunLike.ext_iff, Gf.val_ext_iff, Units.ext_iff,
      ← ext_iff, Function.Injective, RingHom.comp]
  refine ⟨j_inj, e_inj, e_ω, e_j, ω_j, σ_bc, fun g hg ↦ ?_, fun δ hδ ↦ ?_,
    fun s u hs hN ↦ hasse_principle_coboundary hσ u hs hN⟩
  · -- Galois descent for adelic points, entry by entry.
    have h_entry (a b : n) : adeleMap (σ : E' →+* E') ((g : Matrix n n (𝔸f E')) a b) =
        (g : Matrix n n (𝔸f E')) a b :=
      congr_fun₂ (congrArg (fun h : Gf E' n ↦ (h : Matrix n n (𝔸f E'))) hg) a b
    have h_desc (a b : n) : (g : Matrix n n (𝔸f E')) a b ∈ (finAdeleIncl E E').range :=
      mem_range_finAdeleIncl_of_adeleMap_eq hσ (h_entry a b)
    choose M hM using h_desc
    obtain ⟨k, -, hk⟩ := mem_range_map (adeleMap_star (algebraMap E E')) (adeleMap_injective _)
      isUnit_one _ (M := M) (ext hM)
    exact ⟨k, hk⟩
  · -- Galois descent for rational points, entry by entry.
    have h_entry (a b : n) : σ ((δ : Matrix n n E') a b) = (δ : Matrix n n E') a b :=
      congr_fun₂ (congrArg (fun h : U (1 : Matrix n n E') ↦ (h : Matrix n n E')) hδ) a b
    have h_desc (a b : n) : (δ : Matrix n n E') a b ∈ (algebraMap E E').range :=
      mem_range_algebraMap_of_fixed_of_prime hσ (h_entry a b)
    choose M hM using h_desc
    obtain ⟨γ, -, hγ⟩ :=
      mem_range_map _ (algebraMap E E').injective isUnit_one _ (M := M) (ext hM)
    exact ⟨γ, hγ⟩

/-- For a matching pair `(f, φ)` (`IsMatchingPair`) over a step `E'/E`, with `e` the inclusion of
rational into finite adelic unitary points over `E'`, `ω` the action of `σ` on rational points
and `j` base change from `E` (`IsBaseChangeMaps`), there are a class `Good` of rational points and
root quotients `A`, `B` with the properties of `IsMatchingRoots`. -/
lemma New.exists_isMatchingRoots (hσ : σ ≠ 1) {μ : (𝔸f E)ˣ →* ℂˣ} [IsStep (E := E) E' μ]
    (h_pair : IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (kerCompNorm E' μ) baseChangeGf K f
      φ) :
    let e : U (1 : Matrix n n E') →* Gf E' n :=
      U.map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
        (map_one (algebraMap E' (𝔸f E')).mapMatrix)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    ∀ _h_maps : New.IsBaseChangeMaps σ j ω e,
      ∃ (Good : U (1 : Matrix n n E') → Prop) (A : U (1 : Matrix n n E') → U (1 : Matrix n n E'))
        (B : U (1 : Matrix n n E') → Gf E' n), New.IsMatchingRoots σ K f φ j ω e Good A B := by
  intro e ω H
  obtain ⟨h_inv, h_pair⟩ := h_pair
  -- `C P`: the rational polynomial `P` is `σ`-fixed and is one of those that `IsMatchingPair`
  -- speaks of; `q δ` is the characteristic polynomial of a rational `δ`.
  let q (δ : U (1 : Matrix n n E')) : E'[X] := (δ : Matrix n n E').charpoly
  have charpoly_e (δ : U (1 : Matrix n n E')) :
      (e δ : Matrix n n (𝔸f E')).charpoly = (q δ).map (algebraMap E' (𝔸f E')) := charpoly_map _ _
  have charpoly_conj (x : Gf E' n) (ν : U (1 : Matrix n n E')) :
      ((x⁻¹ * e ν * x : Gf E' n) : Matrix n n (𝔸f E')).charpoly =
        (q ν).map (algebraMap E' (𝔸f E')) := by simp [charpoly_e]
  let supp : Set (Gf E' n) :=
    baseChangeGf '' support f ∪ twistedNorm (galoisGf σ) (finrank E E') '' support φ
  let C (P : E'[X]) : Prop := P.map (algebraMap E' (𝔸f E')) ∈
    (fun g : Gf E' n ↦ (g : Matrix n n (𝔸f E')).charpoly) '' supp ∧ σ • P = P
  have fixed_of_C (P : E'[X]) (hP : C P) : σ • P = P := hP.right
  have h_C {ν : U (1 : Matrix n n E')} (δ : U (1 : Matrix n n E')) (hν : SemiconjBy δ (ω ν) ν)
      (x : Gf E' n) (hx : x⁻¹ * e ν * x ∈ supp) : C (q ν) :=
    ⟨⟨x⁻¹ * e ν * x, hx, charpoly_conj x ν⟩, New.smul_charpoly_eq_of_semiconjBy hν⟩
  -- `z P` is the adelic polynomial that `IsMatchingPair` gives for `P`: a norm root (`hz`) whose
  -- root quotients match the values of `f` and `φ` (`hz_match`).
  have h_fixed (P : E'[X]) (hP : C P) :
      (P.map (algebraMap E' (𝔸f E'))).map (adeleMap (σ : E' →+* E')) =
        P.map (algebraMap E' (𝔸f E')) := by
    ext i
    simpa using congrArg (fun Q : E'[X] ↦ Q.coeff i) (fixed_of_C P hP)
  choose! z hz hz_match using fun (P : E'[X]) (hP : C P) ↦ h_pair _ hP.left (h_fixed P hP)
  -- `A ν` is a rational and `B ν` an adelic root quotient at `ν`.
  obtain ⟨A, B, h_conj, h_root⟩ := exists_isRootQuotient_of_isNormRoot hσ fixed_of_C hz
  refine ⟨fun ν ↦ C (q ν), A, B,
    { apply_inv_mul_mul_galoisGf := h_inv
      good_of_apply_ne_zero := fun x γ hf ↦ ?_
      good_twistedNorm := fun x δ hφ ↦ ?_
      good_and_conj_of_semiconjBy := h_conj
      map_twistedNorm_eq := fun {ν δ} hν_C hν ↦ ?_
      exists_inv_mul_eq := fun {ν δ} hν_C hν ↦ ?_ }⟩
  · -- `j γ` is fixed by `ω`, and `e (j γ)` is conjugate to the base change of `x⁻¹ * γ * x`.
    have h_mem : (baseChangeGf x)⁻¹ * e (j γ) * baseChangeGf x ∈ supp :=
      Or.inl ⟨x⁻¹ * (stdSpace E n).embFin γ * x, hf, by simp [H.map_apply_eq_baseChangeGf]⟩
    exact h_C 1 (by simp [H.map_apply_eq_self]) (baseChangeGf x) h_mem
  · have h_mem : x⁻¹ * e (twistedNorm ω (finrank E E') δ) * x ∈ supp :=
      Or.inr ⟨x⁻¹ * e δ * galoisGf σ x, hφ, H.twistedNorm_conj x δ⟩
    exact h_C δ (H.semiconjBy_twistedNorm δ) x h_mem
  · -- `IsRootQuotient.twistedNorm_eq_mul` splits off the root `r` for `z`, which contributes `e ν`
    -- to the norm.
    obtain ⟨r, h_unit, hr, hrδ⟩ := h_root hν_C hν
    obtain ⟨-, h_norm_root⟩ := hz (q ν) hν_C
    obtain ⟨-, h_root_norm⟩ := h_norm_root (e ν) (charpoly_e ν)
    have h_pol : IsRootQuotient (e ν)
        (twistedNorm (Polynomial.map (adeleMap ↑σ)) (finrank E E') (z (q ν))) (e ν) := by
      simpa using h_root_norm
    have h_comm : e ν * e δ = e δ * galoisGf σ (e ν) := by
      rw [← H.map_apply_eq_galoisGf, (hν.map e).eq]
    rw [← H.twistedNorm_conj, ← hrδ, map_twistedNorm e H.map_apply_eq_galoisGf]
    exact IsRootQuotient.twistedNorm_eq_mul h_pol h_comm hr h_unit
  · -- What `IsMatchingPair` says at a conjugate `y⁻¹ * e ν * y`, whose root for `z` is
    -- `y⁻¹ * r * y`.
    obtain ⟨r, -, hr, hrδ⟩ := h_root hν_C hν
    refine ⟨r, hrδ, fun y ↦ ?_⟩
    have hr_conj : IsRootQuotient (y⁻¹ * e ν * y) ((1 : 𝔸f E') • z (q ν))
        ((y⁻¹ * r * y : Gf E' n) : Matrix n n (𝔸f E')) := by
      simpa only [one_smul, inv_inv] using
        isRootQuotient_conj (mul_inv_cancel_right (y⁻¹ * e ν) y) hr
    exact hz_match _ hν_C _ _ (charpoly_conj y ν) hr_conj

/-- The bijection of moves in `New.twisted_trace_identity`. Let `m` send a pair `(y, γ)` over `E`
to the pair `((B (j γ))⁻¹ * y, (A (j γ))⁻¹)` over `E'`. For a pair `(x, δ)` over `E'` with
`φ (x⁻¹ * e δ * σ x) ≠ 0` there are a pair `z` over `E` and a map `J` on rational points such that,
for every pair `p` over `E`, `J` takes the moves from `p` to `z` bijectively onto the moves from
`(x, δ)` to `m p` (onto `∅` if `j p.2` is not good). A move over `E'` from `(x₀, γ)` to `(x₁, γ₁)`
is a rational `a` with `x₁⁻¹ * a * x₀ ∈ K` and `a⁻¹ * γ₁ * τ a = γ`; `hK_split` says that every
`s ∈ K` of twisted norm one splits in `K`. -/
lemma New.IsMatchingRoots.exists_bijOn_of_ne_zero [IsGalois E E']
    (hK_split : ∀ s ∈ K,
      twistedNorm (galoisGf σ) (finrank E E') s = 1 → ∃ t ∈ K, galoisGf σ t = s⁻¹ * t)
    (H : New.IsBaseChangeMaps σ j ω e) (R : New.IsMatchingRoots σ K f φ j ω e Good A B)
    (τ : U (1 : Matrix n n E') ≃* U (1 : Matrix n n E'))
    (hτ : ∀ g : U (1 : Matrix n n E'), τ g = ω g)
    (m : Gf E n × U (1 : Matrix n n E) → Gf E' n × U (1 : Matrix n n E'))
    (hm : ∀ p : Gf E n × U (1 : Matrix n n E),
      m p = ((B (j p.snd))⁻¹ * baseChangeGf p.fst, (A (j p.snd))⁻¹))
    {x : Gf E' n} {δ : U (1 : Matrix n n E')} (hφ : φ (x⁻¹ * e δ * galoisGf σ x) ≠ 0) :
    ∃ (z : Gf E n × U (1 : Matrix n n E)) (J : U (1 : Matrix n n E) → U (1 : Matrix n n E')),
      ∀ p : Gf E n × U (1 : Matrix n n E),
        Set.BijOn J
          {a : U (1 : Matrix n n E) |
            z.fst⁻¹ * (stdSpace E n).embFin a * p.fst ∈ K.comap baseChangeGf ∧
              a⁻¹ * z.snd * a = p.snd}
          {g ∈ {g : U (1 : Matrix n n E') |
            (m p).fst⁻¹ * e g * x ∈ K ∧ g⁻¹ * (m p).snd * τ g = δ} | Good (j p.snd)} := by
  -- The twisted norm `ν` of `δ` is good, and the cocycle `A ν * δ` has twisted norm one.
  set ν : U (1 : Matrix n n E') := twistedNorm ω (finrank E E') δ with hν_def
  have hν : SemiconjBy δ (ω ν) ν := H.semiconjBy_twistedNorm δ
  have hν_good : Good ν := R.good_twistedNorm x δ hφ
  have norm_one : twistedNorm ω (finrank E E') (A ν * δ) = 1 := by
    apply H.e_injective
    simpa [inv_mul_eq_one, mul_assoc] using left_eq_mul.mp (R.map_twistedNorm_eq hν_good hν)
  -- A twisted conjugate of `A ν * δ` lies in `K`, by the matching condition at `x`.
  have mem_K : (B ν * x)⁻¹ * e (A ν * δ) * galoisGf σ (B ν * x) ∈ K := by
    obtain ⟨r, hrδ, h_match⟩ := R.exists_inv_mul_eq hν_good hν
    have h_eq : (x⁻¹ * r * x)⁻¹ * (x⁻¹ * e δ * galoisGf σ x) =
        (B ν * x)⁻¹ * e (A ν * δ) * galoisGf σ (B ν * x) :=
      calc _ = x⁻¹ * (r⁻¹ * e δ) * galoisGf σ x := by group
        _ = _ := by simp [hrδ, mul_assoc]
    simpa only [h_eq] using (h_match x).right _ (H.twistedNorm_conj x δ) hφ
  -- It splits in `K` by `hK_split`, hence adelically, hence rationally by the Hasse principle.
  obtain ⟨k, hk, hk_eq⟩ := hK_split _ mem_K <| by
    simpa [norm_one] using H.twistedNorm_conj (B ν * x) (A ν * δ)
  have h_split_ad : e (A ν * δ) = B ν * x * k * (galoisGf σ (B ν * x * k))⁻¹ := by
    rw [map_mul (galoisGf σ) (B ν * x) k, hk_eq]
    group
  obtain ⟨g, hg⟩ := H.exists_ω_eq_inv_mul (A ν * δ) (B ν * x * k) h_split_ad norm_one
  -- Twisting by `g` gives `σ`-fixed elements, which descend to a pair `(y, γ)` over `E`.
  obtain ⟨y, hy⟩ : ∃ y : Gf E n, baseChangeGf y = e g⁻¹ * B ν * x * k :=
    H.exists_baseChangeGf_eq _ (by simp [← H.map_apply_eq_galoisGf, hg, hk_eq, mul_assoc])
  obtain ⟨γ, hγ⟩ : ∃ γ : U (1 : Matrix n n E), j γ = g⁻¹ * ν * g := H.exists_j_eq _ <| by
    simp [eq_inv_mul_of_mul_eq hν, hg, ← (R.commute_inv hν_good).left_comm, mul_assoc]
  -- `a ↦ (g * j a)⁻¹` matches the moves from `p` to `(y, γ)` with those from `(x, δ)` to `m p`.
  refine ⟨(y, γ), fun a ↦ (g * j a)⁻¹, fun p ↦
    ⟨fun a ⟨ha_mem, ha_conj⟩ ↦ ?_, ?_, fun a ⟨⟨ha_mem, ha_conj⟩, hp_good⟩ ↦ ?_⟩⟩
  · -- Well defined: `(g * j a)⁻¹` conjugates `ν` to `j p.2`, and `A`, `B` follow the conjugation.
    have h_semi : SemiconjBy (g * j a)⁻¹ ν (j p.2) := by
      simp [SemiconjBy, ← ha_conj, hγ, mul_assoc]
    obtain ⟨hp_good, hA, hB⟩ := R.good_and_conj_of_semiconjBy (g * j a)⁻¹ hν_good h_semi
    refine ⟨⟨?_, ?_⟩, hp_good⟩
    · simpa [hm, hB, hy, H.map_apply_eq_baseChangeGf, mul_assoc] using inv_mem (mul_mem hk ha_mem)
    · simp [hm, hτ, hA, hg, H.map_apply_eq_self, mul_assoc]
  · simp [H.j_injective.eq_iff]
  · -- Surjective: `a` twists `(A (j p.2))⁻¹`, of twisted norm `j p.2`, to `δ`, so it conjugates
    -- `j p.2` to `ν`; then `(a * g)⁻¹` is `σ`-fixed and descends to a move `a'` over `E`.
    have ha_δ : a⁻¹ * (A (j p.2))⁻¹ * ω a = δ := by simpa only [hm, hτ] using ha_conj
    have h_semi : a⁻¹ * j p.2 = ν * a⁻¹ := H.e_injective <| by
      -- `-map_inv` with `e.map_inv a`: of the inverses under `e`, only that of `a` is pulled out.
      simp [hν_def, ← ha_δ, H.map_apply_eq_galoisGf, H.twistedNorm_conj, -map_inv, e.map_inv a,
        map_twistedNorm e H.map_apply_eq_galoisGf, R.twistedNorm_inv H hp_good]
    obtain ⟨-, hA, hB⟩ := R.good_and_conj_of_semiconjBy _ hp_good h_semi
    obtain ⟨a', ha'_j⟩ : ∃ a' : U (1 : Matrix n n E), j a' = (a * g)⁻¹ :=
      H.exists_j_eq _ (by simp [hg, ← ha_δ, hA, mul_assoc])
    refine ⟨a', ⟨?_, H.j_injective ?_⟩, by simp [ha'_j]⟩
    · simpa [hm, hB, hy, ← H.map_apply_eq_baseChangeGf, ha'_j, mul_assoc] using
        inv_mem (mul_mem ha_mem hk)
    · simp [ha'_j, hγ, ← h_semi, mul_assoc]

end MatchingRoots

end TwistedTraceIdentity
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.PrimeDegreeTransfer
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Base change in prime degree for definite U(n): a weak base change eigenform

Base change of algebraic modular forms on the definite unitary group along a step E'/E of prime
degree (`New.IsStep`), from the twisted trace identity `New.twisted_trace_identity`.

* `New.IsWeakBaseChange`: f' is a weak base change of f off a finite set of places.
* `New.IsLocalMatching`: matching test functions over E and E' above a finite set Z of places.
* `New.exists_isWeakBaseChange_of_matching`: an eigenform over E' that is a weak base change of f
  and has prescribed eigenvalues for the local operators.

Notions from other files that the statements use:
* `New.IsStep E' μ`: `E` contains a primitive 5040th root of unity, `E'` is a CM field, Galois of
  prime degree over `E`, with an integer of trace `1`, and `μ` is a character of the finite ideles
  of `E` with open kernel, trivial on `E^×`, such that `μ (z z̄) = 1` exactly when `z` is an element
  of `E^×` times the norm of a finite idele of `E'`.
* `Z.conjClosure` is `Z ∪ Z̄`, and `New.placesAbove E' Z` is the set of places of `E'` above it.
* `New.sphericalAt π w`: the vectors fixed by the integral elements supported at `w` and `w̄`.
  `New.HasHeckePolyAt f w hw P`: `f` is spherical at `w` and an eigenvector of each `New.heckeSplit`
  there, and `P` is built from the eigenvalues and the norm of `w`.
* `New.IsMatchingPairAbove σ μ Z K f φ`: `(f, φ)` is a matching pair of test functions for the
  twisted trace identity at the places above `Z`, at level `K`.
* `New.heckeFun ρ L F` is the Hecke operator `∑_{g ∈ G/L} F g • ρ g`, `New.levelSpace ρ L` is the
  `L`-fixed space, and `New.Weight.baseChange` is the weight pulled back to `E'`.

## Relation to the literature

Known result: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching). Here the lift goes from U(n) over E to U(n) over E' rather than to GL_n, with E'/E tame
and E containing enough roots of unity, and only existence is proved. Hecke polynomials match where
the place splits completely and an auxiliary character is trivial, tame types are kept, and class
sums are compared directly, without stabilisation. Source: J.-P. Labesse, Changement de base CM et
séries discrètes, in On the stabilization of the trace formula, 2011, Cor. 5.3, and Cohomologie,
stabilisation et changement de base, Astérisque 257, 1999; J. Arthur and L. Clozel, Simple algebras,
base change, and the advanced theory of the trace formula, Ann. Math. Studies 120, 1989; local
matching after P. Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013,
Prop. 2.1 (norms inverted inside O[γ]) and J.-P. Labesse, Fonctions élémentaires et lemme
fondamental pour le changement de base stable, Duke Math. J. 61, 1990.
-/

namespace New

open _root_.NumberField _root_.Filter _root_.Module _root_.Module.End _root_.GRHReadable.New.Gf _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

variable {E E' n : Type _} [Field E] [CMType E] [Field E'] [Algebra E E'] [CMTypeOver E E']
  [Fintype n] [DecidableEq n]

variable {μ : (𝔸f E)ˣ →* ℂˣ}

/-- Let `S` be a `σ`-stable set of places of `E'`. Suppose that `K` contains the elements trivial on
`S` and that its `σ`-cocycles split on `S` (`New.CocyclesSplit`: each `s ∈ K` of twisted norm
`s · σ s ⋯ σ^{q-1} s = 1` has some `t ∈ K` that is `1` off `S` with `t⁻¹ * s * σ t = 1` on `S`), and
that `N` does the same with `S` and `Sᶜ` exchanged. Then every `s ∈ K ⊓ N` of twisted norm `1` is a
coboundary: `σ t = s⁻¹ * t` for some `t ∈ K ⊓ N`. -/
lemma exists_mem_inf_galoisGf_eq_inv_mul_of_cocyclesSplit {σ : Gal(E'/E)} {S : Set (FinPlace E')}
    {K N : Subgroup (Gf E' n)}
    {q : ℕ} (S_σ : ∀ w : FinPlace E', w.comap σ ∈ S ↔ w ∈ S) (hK : trivialOn n S ≤ K)
    (hN : trivialOn n Sᶜ ≤ N) (K_coh : CocyclesSplit q (idem S) K (galoisGf σ))
    (N_coh : CocyclesSplit q (idem Sᶜ) N (galoisGf σ)) (s : Gf E' n) (hs : s ∈ K ⊓ N)
    (hs_norm : twistedNorm (galoisGf σ) q s = 1) : ∃ t ∈ K ⊓ N, galoisGf σ t = s⁻¹ * t := by
  obtain ⟨hs_K, hs_N⟩ := Subgroup.mem_inf.mp hs
  obtain ⟨t, t_mem, t_off, ht⟩ := K_coh s hs_K hs_norm
  obtain ⟨t', t'_mem, t'_off, ht'⟩ := N_coh s hs_N hs_norm
  -- Place by place: `t` is `1` off `S` and satisfies `σ t = s⁻¹ * t` on `S`; `t'` is `1` on `S`
  -- and satisfies `σ t' = s⁻¹ * t'` off `S`. So `t * t'` solves the equation everywhere.
  have t_triv : t ∈ trivialOn n Sᶜ := by rwa [← idem_compl, idem_smul_eq_iff_mem_trivialOn] at t_off
  have t'_triv : t' ∈ trivialOn n S := by
    rwa [idem_compl, sub_sub_cancel, idem_smul_eq_iff_mem_trivialOn] at t'_off
  have ht_triv : t⁻¹ * s * galoisGf σ t ∈ trivialOn n S := idem_smul_eq_iff_mem_trivialOn.mp ht
  have ht'_triv : t'⁻¹ * s * galoisGf σ t' ∈ trivialOn n Sᶜ := idem_smul_eq_iff_mem_trivialOn.mp ht'
  -- At a place where `r⁻¹ * s * σ r` is `1`, the component of `σ r` is that of `s⁻¹ * r`.
  have galoisGf_atPlace_eq (r : Gf E' n) (w : FinPlace E')
      (hr : (r⁻¹ * s * galoisGf σ r).atPlace w = 1) :
      (galoisGf σ r).atPlace w = (s.atPlace w)⁻¹ * r.atPlace w := by
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at hr
    rw [hr, ← mul_assoc, inv_mul_cancel, one_mul]
  refine ⟨t * t', mul_mem ⟨t_mem, hN t_triv⟩ ⟨hK t'_triv, t'_mem⟩, Gf.ext fun w ↦ ?_⟩
  by_cases hw : w ∈ S
  · -- `t'` is `1` at `w` and at `w.comap σ`.
    have h_t' : atPlace w t' = 1 := mem_trivialOn.mp t'_triv w hw
    have h_σt' : atPlace w (galoisGf σ t') = 1 := by
      rw [atPlace_galoisGf σ t' rfl, mem_trivialOn.mp t'_triv _ ((S_σ w).mpr hw), map_one]
    have h_σt : atPlace w (galoisGf σ t) = (atPlace w s)⁻¹ * atPlace w t :=
      galoisGf_atPlace_eq t w (mem_trivialOn.mp ht_triv w hw)
    simp only [map_mul, map_inv, h_t', h_σt', h_σt, mul_one]
  · -- `t` is `1` at `w` and at `w.comap σ`.
    have h_t : atPlace w t = 1 := mem_trivialOn.mp t_triv w hw
    have h_σt : atPlace w (galoisGf σ t) = 1 := by
      rw [atPlace_galoisGf σ t rfl, mem_trivialOn.mp t_triv _ (fun h ↦ hw ((S_σ w).mp h)), map_one]
    have h_σt' : atPlace w (galoisGf σ t') = (atPlace w s)⁻¹ * atPlace w t' :=
      galoisGf_atPlace_eq t' w (mem_trivialOn.mp ht'_triv w hw)
    simp only [map_mul, map_inv, h_t, h_σt, h_σt', one_mul]

/-- Let `t` be a linear map with `t (π g x) = π (σ g) (t x)`, and let `u` and `u.comap σ` be split.
On a vector `x` such that `t x` is spherical at `u`, `t` carries the Hecke operator `T_j` at
`u.comap σ` (`New.heckeSplit`) to the one at `u`. -/
lemma map_heckeSplit_comap {W : Type*} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (Gf E' n) W} {σ : Gal(E'/E)} {t : End ℂ W}
    (ht : ∀ (g : Gf E' n) (x : W), t (π g x) = π (galoisGf σ g) (t x)) {u : FinPlace E'}
    (hσu : (u.comap σ).IsSplit) (hu : u.IsSplit) (j : ℕ) {x : W} (hx : t x ∈ sphericalAt π u) :
    t (heckeSplit π hσu j x) = heckeSplit π hu j (t x) := by
  -- View `E'` as an extension of itself through `σ`: `u.comap σ` is the place below `u`.
  let algebra_σ : Algebra E' E' := σ.toAlgHom.toAlgebra
  refine (map_heckeSplit hσu j t fun g _hg ↦ ht g x).trans
    (heckeSplit_comp_baseChangeGf hu hσu (fun y ↦ ?_) hx fun k hk ↦ ?_)
  · -- Through `σ`, the adele `σ⁻¹ (singleAdele u y)` has component `y` at `u`.
    refine ⟨adeleMap ↑σ⁻¹ (singleAdele u y) _, ?_⟩
    have h_comp : (algebraMap E' E').comp (↑σ⁻¹ : E' →+* E') = RingHom.id E' :=
      σ.toRingEquiv.comp_symm
    have h_eval : adeleMap (algebraMap E' E') (adeleMap ↑σ⁻¹ (singleAdele u y)) u = y := by
      rw [adeleMap_adeleMap, h_comp, adeleMap_id, singleAdele_same]
    rwa [adeleMap_apply (algebraMap E' E') rfl] at h_eval
  · -- Only `u` lies above `u.comap σ` for the map `σ`, so `k = 1`.
    have only_u (v : FinPlace E') (hv_below : v.below E' = u.below E') : v = u :=
      v.ext (Ideal.comap_injective_of_surjective _ (MulAction.surjective σ)
        (congrArg (·.asIdeal) hv_below))
    have k_eq : k = 1 := eq_of_supportedOn hk (one_mem _) fun v ⟨hv_below, hv_ne⟩ ↦
      absurd (only_u v hv_below) (notMem_singleton_iff.mp hv_ne)
    simp [k_eq]

/-- Let `w` be a place of `E` off `Z ∪ Z̄`, let `M` contain the elements trivial above `Z ∪ Z̄`, and
let the local level `m u` be the maximal compact subgroup `localIntGL n u` at each place `u` above
`w` or `w̄`. Then the integral elements supported on a set `S` of such places lie in `M` and in the
level given by `m` at the places not above `Z ∪ Z̄`. -/
lemma inf_supportedOn_le_inf_localLevel {Z : Set (FinPlace E)} {M : Subgroup (Gf E' n)}
    {m : (u : FinPlace E') → Subgroup (GL n (LocField u))}
    (hM : trivialOn n (placesAbove E' Z) ≤ M) {w : FinPlace E} (hw : w ∉ Z.conjClosure)
    (hm : ∀ u ∈ placesAbove E' {w}, m u = localIntGL n u) {S : Set (FinPlace E')}
    (hS : S ⊆ placesAbove E' {w}) :
    stdLevel E' n ⊓ supportedOn n S ≤ M ⊓ localLevel n (placesAbove E' Z)ᶜ m := by
  rintro g ⟨g_int, g_supp⟩
  have g_one (u : FinPlace E') (hu : u ∉ placesAbove E' {w}) : g.atPlace u = 1 :=
    mem_supportedOn.mp g_supp u (fun h ↦ hu (hS h))
      (fun h ↦ hu (star_mem_placesAbove.mp (hS h)))
  have h_disjoint (u : FinPlace E') (huZ : u ∈ placesAbove E' Z) : u ∉ placesAbove E' {w} := by
    intro hu_w
    have h_Z : u.below E ∈ Z ∨ star (u.below E) ∈ Z := by simpa [placesAbove] using huZ
    apply hw
    obtain rfl | rfl : u.below E = w ∨ star (u.below E) = w := by simpa [placesAbove] using hu_w
    all_goals simpa [or_comm] using h_Z
  refine ⟨hM (mem_trivialOn.mpr fun u hu ↦ g_one u (h_disjoint u hu)),
    mem_localLevel.mpr fun u _ ↦ ?_⟩
  by_cases hu : u ∈ placesAbove E' {w}
  · rw [hm u hu]
    exact mem_stdLevel_iff.mp g_int u
  · simp [g_one u hu]

/-- Let `(f₁, φ₁)`, `(f₂, φ₂)`, `(f₃, φ₃)` be matching pairs above `Z`, `X`, `Y` at levels `K`, `B`,
`C`. If the places of `E'` above `X` and above `Y` are disjoint and together are the places not
above `Z` (said with their idempotents), the products form a matching pair at all places, at level
`K ⊓ (B ⊓ C)`. -/
lemma IsMatchingPairAbove.mul_mul {σ : Gal(E'/E)} {Z X Y : Set (FinPlace E)}
    {K B C : Subgroup (Gf E' n)} {f₁ f₂ f₃ : Gf E n → ℂ} {φ₁ φ₂ φ₃ : Gf E' n → ℂ}
    (pair_Z : IsMatchingPairAbove σ μ Z K f₁ φ₁) (pair_X : IsMatchingPairAbove σ μ X B f₂ φ₂)
    (pair_Y : IsMatchingPairAbove σ μ Y C f₃ φ₃)
    (idem_mul : idem (placesAbove E' X) * idem (placesAbove E' Y) = 0)
    (idem_add : idem (placesAbove E' X) + idem (placesAbove E' Y) = 1 - idem (placesAbove E' Z)) :
    IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (kerCompNorm E' μ) baseChangeGf (K ⊓ (B ⊓ C))
      (f₁ * (f₂ * f₃)) (φ₁ * (φ₂ * φ₃)) := by
  have star_idem_above (S : Set (FinPlace E)) :
      star (idem (placesAbove E' S)) = idem (placesAbove E' S) := by simp [star_idem, preimage]
  have pair_XY : IsMatchingPair (adeleMap_star σ) (finrank E E') (1 - idem (placesAbove E' Z))
      (kerCompNorm E' μ) baseChangeGf (B ⊓ C) (f₂ * f₃) (φ₂ * φ₃) := by
    rw [← idem_add]
    exact IsMatchingPair.mul pair_X pair_Y idem_mul (idem_mul_self _) (idem_mul_self _)
      (star_idem_above X) (star_idem_above Y)
  -- Split `1` as the idempotent of the places above `Z` plus its complement.
  have h_orth : idem (placesAbove E' Z) * (1 - idem (placesAbove E' Z)) = 0 := by
    simp [mul_sub, idem_mul_self]
  have h_compl_idem : (1 - idem (placesAbove E' Z)) * (1 - idem (placesAbove E' Z)) =
      1 - idem (placesAbove E' Z) := by simp [mul_sub, sub_mul, idem_mul_self]
  have h_compl_star : star (1 - idem (placesAbove E' Z)) = 1 - idem (placesAbove E' Z) := by
    simp [star_idem_above]
  rw [← add_sub_cancel (idem (placesAbove E' Z)) (1 : 𝔸f E')]
  exact IsMatchingPair.mul pair_Z pair_XY h_orth (idem_mul_self _) h_compl_idem (star_idem_above Z)
    h_compl_star

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.CuspidalTypes
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cuspidal types, multiplicity-free sums and the Hodge–Tate cocharacter

The file proves four results on unitary groups and Galois representations. Here `O_w` is the ring of
integers at a place `w` of `E` with uniformiser `ϖ`, and `χ` is the cyclotomic character.

## Main definitions and results

* `New.Variety.exists_isCuspidalType`: a character of `1 + ϖ M_N(O_w)`, trivial on
  `1 + ϖ² M_N(O_w)`, that is nontrivial on every unipotent radical. It is
  `k ↦ exp (2πi u (tr (b (k - 1))))` for an integral matrix `b` with irreducible characteristic
  polynomial modulo `w` and an additive character `u : E_w / ϖ² → ℚ/ℤ` with `u ϖ ≠ 0`.
* `New.Variety.exists_levelGU_invTransposeGL_le`: an open subgroup that contains the integral points
  trivial at a finite set `S` of places contains a principal level `𝔑` (up to inverse transpose).
  The primes of `𝔑` are those of a given `N` and of a set `B` meeting each pair `w, w̄` of `S`.
* `New.GaloisRep.exists_rep_span_diagonal`: Galois representations `ρ τ`, one for each embedding `τ`
  of `E` in `ℂ`, combine into one representation `r`. This `r` is multiplicity free (the span of its
  image contains the diagonal matrices) and has the prescribed integers among its Hodge–Tate jumps
  at every `τ`. It is built from the semisimplification of the sum of the `ρ τ`, keeping each
  irreducible constituent once.
* `New.Period.aeval_cocharacter_eq_zero`: let `x i ∈ ℂ_p` and integers `κ i` be given. A polynomial
  over `ℂ_p` that vanishes at `(χ(g) ^ (-κ i) g(x i))_i` for all `g ∈ G_p` near `1` also vanishes at
  `(T ^ (κ i) x i)_i`, with `T` the variable of the Laurent polynomials over `ℂ_p`.

Notions from other files:
* `New.localCongruence n w m`: the subgroup of `GL_n(E_w)` of integral matrices congruent to `1`
  modulo `ϖ ^ (m + 1)`; so `m = 0` gives `1 + ϖ M_n(O_w)` and `m = 1` gives `1 + ϖ² M_n(O_w)`.
* `New.stdLevel E n`: the integral points of the finite adelic unitary group, the stabiliser of
  `Ô ^ n`.
* `New.Variety.IsCuspidalType`: for every idempotent matrix ε ≠ 0, 1, the character is nontrivial on
  the elements of its group that lie in 1 + εM_n(1 − ε).
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1;
  `New.Gf.trivialOn n S` is the subgroup of elements with component 1 at every place of `S`.
* `New.Period.hodgeTateMaps`: The γ-semilinear maps f : T → ℂ_ℓ with f(gx) = χ(g)^(−u)·g f(x) for g
  near 1; their dimension is the multiplicity `New.Period.jump` of the jump u at γ.

## Relation to the literature

Known result: The Hodge-Tate cocharacter lies in the algebraic monodromy group. It is stated on
coordinates in C_p as the fact that a polynomial that vanishes at the cyclotomically twisted Galois
translates of a point, near the identity, vanishes along the one-parameter torus. No algebraic
groups or Tannakian categories are used. Source: Serre, Groupes algébriques associés aux modules de
Hodge-Tate, Astérisque 65 (1979), §1; Sen, Ann. of Math. 97 (1973).

See also `Lib.GaloisRep.WeightCongruence`, `Lib.Adelic.Unitary.CongruenceLevels` and
`Lib.GaloisRep.Main.OddRank`.
-/

/-! ## Existence of a cuspidal type and of a principal level -/

/-!
## Multiplicity-free sums of irreducible constituents with all jumps

`New.GaloisRep.IsSphericalAbove r R J w P` says three things at every place over `w`. The
representation `r` is unramified (crystalline above `ℓ`). `R` relates the multiplicity of each
integer in `J τ` to its multiplicity as a jump at `τ`. `P` kills geometric Frobenius. With
`R = OccursIn` the middle condition reads: every element of `J τ` occurs as a jump.
-/

section MultiplicityFreeSum

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New _root_.GRHReadable.New.Period _root_.Metric _root_.Filter _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial

/-- Let `f` and `f'` be algebra maps from a product of matrix algebras `∏ M_{d i}(k)` to matrix
algebras, with `k` algebraically closed of characteristic `0`. If `f` kills no block unit
`piMatrixUnit i` (the matrix unit `E₀₀` in factor `i`, zero in the other factors) and every
`f' (piMatrixUnit i)` has trace `1`, then `f'` is a retract of `f`: some `B` with a left inverse `C`
satisfies `f z * B = B * f' z` for all `z`. -/
lemma New.exists_retract_of_trace_map_piMatrixUnit_eq_one {k N n : Type} [Field k] [CharZero k]
    [IsAlgClosed k] [Fintype N] [DecidableEq N] [Fintype n] [DecidableEq n] {b : ℕ}
    {d : Fin b → ℕ} [∀ i : Fin b, NeZero (d i)] (f : PiMatrix k d →ₐ[k] Matrix N N k)
    (f' : PiMatrix k d →ₐ[k] Matrix n n k) (f_ne : ∀ i : Fin b, f (piMatrixUnit i) ≠ 0)
    (f'_trace : ∀ i : Fin b, (f' (piMatrixUnit i)).trace = 1) :
    ∃ (B : Matrix N n k) (C : Matrix n N k), C * B = 1 ∧ ∀ z : PiMatrix k d,
      f z * B = B * f' z := by
  -- The rank of an idempotent is its trace, so each block has rank `1` under `f'` and positive
  -- rank under `f`.
  refine exists_piMatrix_retract f f' fun i ↦ ?_
  -- `trace_of_idempotent`: the trace of an idempotent is its rank, and is `0` only for `0`.
  obtain ⟨h_trace', -⟩ := trace_of_idempotent (isIdempotentElem_map_piMatrixUnit f' i)
  obtain ⟨h_trace, h_zero_iff⟩ := trace_of_idempotent (isIdempotentElem_map_piMatrixUnit f i)
  have rank_one : (f' (piMatrixUnit i)).rank = 1 := mod_cast h_trace'.symm.trans (f'_trace i)
  have rank_ne_zero : (f (piMatrixUnit i)).rank ≠ 0 := fun h_rank ↦
    f_ne i (by rw [h_zero_iff, h_trace, h_rank, Nat.cast_zero])
  omega

/-- Let `s` be a homomorphism from `Gal(Ω/E)` to a product `∏ᵢ M_{d i}(ℚ̄_ℓ)` of matrix algebras,
and let `f` and `f'` be `ℚ̄_ℓ`-algebra maps out of this product with `σ = f ∘ s`, where `f'` lands
in square matrices of size `∑ i, d i`. Suppose each `f' (piMatrixUnit i)` has trace `1`, where
`piMatrixUnit i` is the matrix unit `E₀₀` in factor `i` and zero elsewhere. If `u` is not a
Hodge–Tate jump at `γ` of the representation `f' ∘ s` restricted to the decomposition group of `A`,
then it is not a jump at `γ` of `σ` restricted to that group. -/
lemma New.GaloisRep.jump_eq_zero_of_jump_eq_zero_of_trace_eq_one {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {E m : Type} [Field E] [EmbeddedNumberField E] [Fintype m] [DecidableEq m] {b : ℕ}
    {d : Fin b → ℕ} [∀ i : Fin b, NeZero (d i)] {σ : GalRep ℓ E m}
    {s : Gal(Ω/E) →* PiMatrix (PadicAlgCl ℓ) d}
    (f : PiMatrix (PadicAlgCl ℓ) d →ₐ[PadicAlgCl ℓ] Matrix m m (PadicAlgCl ℓ))
    (f' : PiMatrix (PadicAlgCl ℓ) d →ₐ[PadicAlgCl ℓ]
      Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) (PadicAlgCl ℓ))
    (hf : ∀ g : Gal(Ω/E), f (s g) = (σ g).val)
    (f'_trace : ∀ i : Fin b, (f' (piMatrixUnit i)).trace = 1) {A : ClosurePlace}
    [PadicPlaceEmbedding E A ℓ] {γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]} {u : ℤ}
    (h_jump : jump (decompRep (.toHomUnits (.comp f' s) : GalRep ℓ E (Fin (∑ i, d i))) A) γ u = 0) :
    jump (decompRep σ A) γ u = 0 := by
  -- Let `r = f' ∘ s`. As `r` has no jump `u`, a period map `ψ` of `σ` vanishes on the images of all
  -- intertwiners from `r` to `σ`, and these images span.
  let r : GalRep ℓ E (Fin (∑ i, d i)) := .toHomUnits (.comp f' s)
  rw [jump_eq_zero_iff] at h_jump ⊢
  intro ψ hψ
  refine ψ.ext fun v ↦ ?_
  let I (i : Fin b) (c : Fin (d i)) (x : Fin (∑ i, d i)) :
      Matrix _ (Fin (∑ i, d i)) (PadicAlgCl ℓ) :=
    intertwiner f f' fun _ ↦ vecMulVec (f (piMatrixUnit i 0 c) *ᵥ v) (Pi.single x 1)
  have I_equiv (i : Fin b) (c : Fin (d i)) (x : Fin (∑ i, d i)) :
      ∀ᶠ g in nearOne (decompGroup Gal(Ω/E) A), ∀ y : Fin (∑ i, d i) → PadicAlgCl ℓ,
        (I i c x).toLin' (decompRep r A g y) = decompRep σ A g ((I i c x).toLin' y) := by
    simp [I, r, ← hf, ← mul_intertwiner]
  -- `ψ` after an intertwiner `I i c x` from `r` to `σ` is a period map of `r`, hence `0`.
  have ψ_I (i : Fin b) (c : Fin (d i)) (x : Fin (∑ i, d i)) (y : Fin (∑ i, d i) → PadicAlgCl ℓ) :
      ψ (I i c x *ᵥ y) = 0 :=
    LinearMap.congr_fun
      (h_jump _ (hodgeTateMaps.pull (I i c x).toLin' (I_equiv i c x) ⟨ψ, hψ⟩).prop) y
  have v_eq : ∑ i, ∑ c, ∑ x, I i c x *ᵥ f' (piMatrixUnit i c) *ᵥ Pi.single x 1 = v := by
    -- Each term is `f' (piMatrixUnit i) x x • f (piMatrixUnit i c c) *ᵥ v`. The sum over `x` is the
    -- trace `1`, and the units `piMatrixUnit i c c` add up to `1`.
    have term_eq (i : Fin b) (c : Fin (d i)) (x : Fin (∑ i, d i)) :
        I i c x *ᵥ f' (piMatrixUnit i c) *ᵥ Pi.single x 1 =
          f' (piMatrixUnit i) x x • f (piMatrixUnit i c c) *ᵥ v := by
      simp [I, -mulVec_single, intertwiner_mul_piMatrixUnit, mul_vecMulVec, vecMulVec_mul,
        vecMulVec_mulVec, ← map_mul, ← Pi.single_mul]
    simp [-mulVec_single, term_eq, ← Finset.sum_smul,
      fun i ↦ show ∑ x, f' (piMatrixUnit i) x x = 1 from f'_trace i, ← sum_mulVec, ← map_sum,
      sum_piMatrixUnit]
  simp only [← v_eq, map_sum, ψ_I, Finset.sum_const_zero, LinearMap.zero_apply]

end MultiplicityFreeSum

/-! ## The Hodge–Tate cocharacter and the Zariski closure of the image -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.TraceFormula.MarkedDefiniteSums
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# For a function with a cuspidal type at one place, marked and definite orbit sums agree

* `New.Variety.finsum_orbits_eq_zero_of_free_of_blocks`: a sum over orbits vanishes if it vanishes
  on each block of a partition that the group permutes, with finite support there, and the
  stabiliser of each point where it is non-zero is trivial.
* `New.Variety.finsum_markedTerm_eq_finsum_definiteTerm`: the marked and the definite sums agree for
  every weight; `New.Variety.finsum_countTerm_marked_eq_definite` says this in terms of `countTerm`.

Idea: both sums run over the classes of triples `(xK, y, μ)` under `GL n E`. Classes with
irreducible characteristic polynomial are matched by a change of signs. For a reducible one, an
idempotent at the split place gives a unipotent group, whose orbits cut the triples into blocks;
translation along it multiplies the terms by a value of the character that is not 1, so they sum to
zero on each block.

Notions from other files:
* `New.Variety.MarkedTriple`: triples `(xK, y, μ)` of an adelic coset, an element `y` of `GL n E`
  and an index `μ` of an eigenvalue of `y`.
* `New.Variety.countTerm`: the term `f(x⁻¹ y⁻¹ x K) * u(charpoly y, μ)` of the class of
  `(xK, y, μ)` if `IsSignedFrame x (eigenReflection ε y μ)` holds (the sign condition), else `0`;
  `ε = True` gives the marked count and `ε = False` the definite count.
* `New.Variety.conjAtSplit`: places an element of `GL n` over the completion at a split place `w₀`
  in the adelic similitude group; `New.Variety.dualComponent` is a left inverse.
* `New.Variety.IsRegularHecke`: `f(x⁻¹ y⁻¹ x K) ≠ 0` forces the characteristic polynomial of `y` to
  be separable.
* `New.Variety.IsCuspidalType`: for every idempotent matrix `e ≠ 0, 1`, the character `χ` is
  non-trivial on the elements of `J` in the unipotent group `1 + e M_n (1 - e)`.

## Relation to the literature

Known result: Simple trace formula on a definite group, with vanishing non-elliptic terms. This
file proves the comparison of orbit sums that is used, for unitary similitudes at a neat level, with
Haar integrals replaced by finite sums over cosets. The non-elliptic terms cancel for a regular test
function with a cuspidal type at one split place; the elliptic terms match for n odd.
Source: Dummigan, A simple trace formula for algebraic modular forms, Exp. Math. 22 (2013); Arthur
and Clozel, Simple algebras, base change and the advanced theory of the trace formula (1989), ch. 1
§2, after Deligne and Kazhdan.
-/

open _root_.GRHReadable.Function _root_.Function _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.MulAction _root_.Pointwise _root_.Multiplicative

noncomputable section

namespace New.Variety

/-! ### Sums over blocks and cosets -/

section Orbits

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-- Let `Γ` permute the blocks `π p` of a partition of `X`. If the stabiliser of `p` is trivial,
the points of its block that lie in its orbit are as many as the elements of the stabiliser of
the block. -/
lemma card_block_inter_orbit {π : X → Set X} (h_block : ∀ p q : X, p ∈ π q ↔ π p = π q)
    (h_smul : ∀ (z : Γ) (p : X), π (z • p) = z • π p) {p : X} (hp : stabilizer Γ p = ⊥) :
    Nat.card {s ∈ π p | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} = Nat.card (stabilizer Γ (π p)) := by
  have h_inj : Injective fun z : Γ ↦ z • p := fun a b (hab : a • p = b • p) ↦ by
    have h_mem : a⁻¹ * b ∈ stabilizer Γ p := by simp [mul_smul, ← hab]
    rwa [hp, Subgroup.mem_bot, inv_mul_eq_one] at h_mem
  have h_image : (fun z : Γ ↦ z • p) '' stabilizer Γ (π p) =
      {s ∈ π p | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} := by
    refine subset_antisymm ?_ fun s ⟨hs, h_orbit⟩ ↦ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(h_block _ p).2 ((h_smul z p).trans hz), orbit_mk_smul z p⟩
    · obtain ⟨z, rfl⟩ : s ∈ orbit Γ p := Quotient.exact h_orbit
      exact ⟨z, (h_smul z p).symm.trans ((h_block _ p).1 hs), rfl⟩
  rw [← h_image, Nat.card_image_of_injective h_inj, SetLike.coe_sort_coe]

end Orbits

/-! ### An idempotent that is a polynomial in the element, and its radical -/

/-! ### The blocks of triples -/

/-! ### The classes with reducible polynomial -/

/-! ### The classes with irreducible polynomial -/

/-! ### The comparison -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SeedRepresentation
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Seed representations: odd rank, a cuspidal type and free jumps

The Galois representation of a form `f` of odd rank on the definite unitary group, under two extra
local hypotheses: a cuspidal type at a split place and free jumps.

* `New.GaloisRep.exists_rep_of_cuspidal_type`: under these hypotheses, there is a continuous
  representation with the characteristic polynomials of Frobenius given by the Hecke polynomials of
  `f`, spherical at a further split place outside the ramification.

The proof transfers `f` to a form on the definite frames on which the centre acts by a character
(`New.GaloisRep.exists_central_eigenform`), realizes its Hecke eigenvalues in the cohomology of a
PEL model for each complex embedding of `E`, and joins the representations so obtained into one of
rank `a` (`New.GaloisRep.exists_galRep_charpoly_eq_of_forall_embedding`).

Notions from other files:
* `New.jumps κ N σ`: the multiset {j − 1 − λ_j} if σ is in the CM type, else {λ_j + N − j},
  1 ≤ j ≤ N, with λ the highest weight of κ at the place v of σ: λ_j = `κ.2 v` + Σ_{j ≤ h < N}
  `κ.1 v h`.
* `New.Variety.definiteForms 𝔑 ξ`: the functions `φ` on `GL n (𝔸f E)` with `φ (y x) = ξ y (φ x)` for
  rational `y`, zero off the definite frames, and right invariant under the level `levelGU n 𝔑`.
* `New.Variety.IsSafe 𝔑 w`: the place of `QuadField d` below `w` satisfies `IsSplitPrimeToDisc`, and
  `𝔑` lies neither in `w` nor in any place above the conjugate of that place.
* `New.GaloisRep.IsSphericalAbove r R J w P`: at every place above `w`, `r` is unramified or
  crystalline, its jumps are related to the multisets `J` by `R` (`OccursIn`: each member of `J` is
  among its jumps; `Eq`: they are exactly its jumps), and `P` kills its geometric Frobenius
  elements.
* `New.HasNoSmallRelations e`: two families of natural numbers with the same sum, at most
  `(n + 1) ^ 2`, and the same sum weighted by the `e i`, are equal.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` for sources.
-/

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New _root_.GRHReadable.New.Variety _root_.GRHReadable.New.Period _root_.IsLocalization _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Gf

/-- `conjAtSplit w g` is the inverse transpose of the unitary element `ofSplitPlace w g`. -/
lemma New.GaloisRep.invTransposeGL_ofSplitPlace_eq_conjAtSplit {E : Type} [Field E]
    [CMBase E] {n : Type} [Fintype n] [DecidableEq n] {w : SplitFinPlace E}
    (g : GL n (LocField (w : FinPlace E))) :
    invTransposeGL (ofSplitPlace w.prop g).val = conjAtSplit w g :=
  rfl

/-- Moving a coset representative at a split place. Let the cosets modulo the level `levelGU n 𝔑`
of `toFinGL y₀ * invTransposeGL u₀` and of `x` agree, and let `𝔑 ∉ star w` for the split place `w`.
Then for some `c` at `w` and all `y : GL n E` and `g` at `w`, the cosets of
`toFinGL (y * y₀) * invTransposeGL (u₀ * ofSplitPlace w (c * g))` and of
`toFinGL y * (x * conjAtSplit w g)` agree. -/
lemma New.GaloisRep.exists_forall_mk_eq_mk_mul_conjAtSplit {E : Type} [Field E] [CMBase E]
    {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {𝔑 : 𝓞 E} {y₀ : GL n E} {u₀ : Gf E n}
    {x : GL n (𝔸f E)}
    (h_coset : (⟦toFinGL y₀ * invTransposeGL u₀.val⟧ : GL n (𝔸f E) ⧸ levelGU n 𝔑) = ⟦x⟧)
    {w : SplitFinPlace E} (hw : 𝔑 ∉ (star w.val).asIdeal) :
    ∃ c : GL n (LocField (w : FinPlace E)),
      ∀ (y : GL n E) (g : GL n (LocField (w : FinPlace E))),
        (⟦toFinGL (y * y₀) * invTransposeGL (u₀ * ofSplitPlace w.prop (c * g)).val⟧ :
            GL n (𝔸f E) ⧸ levelGU n 𝔑) =
          ⟦toFinGL y * (x * conjAtSplit w g)⟧ := by
  set κ : GL n (𝔸f E) := (toFinGL y₀ * invTransposeGL u₀.val)⁻¹ * x
  have h_mem : κ ∈ levelGU n 𝔑 := QuotientGroup.eq.mp h_coset
  -- This level element is its component `conjAtSplit w c` at `w`, `star w`, itself in the level,
  -- times an element that commutes with every `conjAtSplit w g`.
  obtain ⟨h_loc, h_comm⟩ := conjAtSplit_dualComponent hw h_mem
  set c : GL n (LocField (w : FinPlace E)) := dualComponent w κ
  refine ⟨c, fun y g ↦ QuotientGroup.eq.mpr ?_⟩
  have h_elt : (toFinGL (y * y₀) * invTransposeGL (u₀ * ofSplitPlace w.prop (c * g)).val)⁻¹ *
      (toFinGL y * (x * conjAtSplit w g)) = (conjAtSplit w c)⁻¹ * κ := by
    simpa [mul_assoc, κ, invTransposeGL_ofSplitPlace_eq_conjAtSplit] using
      (h_comm g).symm.inv_mul_cancel
  rw [h_elt]
  exact mul_mem (inv_mem h_loc) h_mem

/-- Extension of a function `f` on `Gf E n`, on which rational unitary matrices act through `ξ`
(`h_rat`) and which is invariant at level `𝔑` (`h_level`), to a function `φ` on `GL n (𝔸f E)`. `φ`
agrees with `f` on `Gf E n` embedded by `invTransposeGL`, is right invariant under `levelGU n 𝔑`,
and vanishes off the definite frames (`IsSignedFrame x 1`: frames of totally positive definite
rational forms). At each split place `w` with `𝔑 ∉ star w` and each `x`,
`φ (y * x * conjAtSplit w g)` is `ξ y` of one linear map `L` applied to the translate of `f` by
`ofSplitPlace w g`. -/
lemma New.GaloisRep.exists_frame_extension {E : Type} [Field E] [CMBase E] {n W : Type} [Fintype n]
    [DecidableEq n] [Nonempty n] [AddCommGroup W] [Module ℂ W] (ξ : Representation ℂ (GL n E) W)
    {f : Gf E n → W} {𝔑 : 𝓞 E}
    (h_rat : ∀ y ∈ U (1 : Matrix n n E), ∃ c : Gf E n,
      (∀ u : Gf E n, f (c * u) = ξ y (f u)) ∧ invTransposeGL c.val = toFinGL y)
    (h_level : ∀ u : Gf E n, invTransposeGL u.val ∈ levelGU n 𝔑 → u ∈ rightStabilizer f) :
    ∃ φ : GL n (𝔸f E) → W,
      (∀ g : Gf E n, φ (invTransposeGL g.val) = f g) ∧
      (∀ x : GL n (𝔸f E), ∀ k ∈ levelGU n 𝔑, φ (x * k) = φ x) ∧
      (∀ x : GL n (𝔸f E), ¬IsSignedFrame x 1 → φ x = 0) ∧
      ∀ w : SplitFinPlace E, 𝔑 ∉ (star w.val).asIdeal → ∀ x : GL n (𝔸f E),
        ∃ L : (Gf E n → W) →ₗ[ℂ] W, ∀ (y : GL n E) (g : GL n (LocField (w : FinPlace E))),
        φ (toFinGL y * (x * conjAtSplit w g)) =
          ξ y (L (rightRegular ℂ (Gf E n) W (ofSplitPlace w.2 g) f)) := by
  have h_frame (u : Gf E n) : IsSignedFrameFor (invTransposeGL u.val) 1 1 :=
    isSignedFrameFor_one (entryConj u)
  let Q (p : GL n E × Gf E n) : GL n (𝔸f E) ⧸ levelGU n 𝔑 := ⟦toFinGL p.1 * invTransposeGL p.2.val⟧
  let φ (x : GL n (𝔸f E)) : W := Q.extend (fun p ↦ ξ p.1 (f p.2)) 0 ⟦x⟧
  -- Well defined: if `(z * y, u)` and `(z, t)` give the same coset, then `y` is unitary, since
  -- `u` and `t` both give definite frames for the form `1`.
  have h_factors : (fun p : GL n E × Gf E n ↦ ξ p.1 (f p.2)).FactorsThrough Q := by
    rintro ⟨z, t⟩ ⟨z', u⟩ h_eq
    obtain ⟨y, rfl⟩ : ∃ a : GL n E, z * a = z' := mul_left_surjective z z'
    have h_mem : (invTransposeGL t.val)⁻¹ * (toFinGL y * invTransposeGL u.val) ∈ levelGU n 𝔑 := by
      simpa [mul_assoc] using QuotientGroup.eq.mp h_eq
    have h_scalar :
        IsScalarFrame ((invTransposeGL t.val)⁻¹ * toFinGL y * invTransposeGL u.val)⁻¹ 1 := by
      simpa [mul_assoc] using levelGU.isScalarFrame_inv_one h_mem
    have hy : y ∈ U (1 : Matrix n n E) :=
      ((h_frame u).conjTranspose_mul_mul_eq_smul (h_frame t) h_scalar).trans (by simp)
    obtain ⟨c, hc_f, hc⟩ := h_rat y hy
    have h_stab : t⁻¹ * c * u ∈ rightStabilizer f :=
      h_level _ (by simpa [← hc, mul_assoc] using h_mem)
    have h_fix : f (t * (t⁻¹ * c * u)) = f t := h_stab t
    have h_ft : f t = ξ y (f u) := by simpa [← hc_f u, mul_assoc] using h_fix.symm
    simp [h_ft]
  have hφ {p : GL n E × Gf E n} {x : GL n (𝔸f E)} (h : Q p = ⟦x⟧) : φ x = ξ p.1 (f p.2) := by
    simp [φ, ← h, h_factors.extend_apply]
  have hφ_zero {x : GL n (𝔸f E)} (h : ¬∃ p : GL n E × Gf E n, Q p = ⟦x⟧) : φ x = 0 :=
    Q.extend_apply' (fun p : GL n E × Gf E n ↦ ξ p.1 (f p.2)) 0 ⟦x⟧ h
  have h_move {p : GL n E × Gf E n} {x : GL n (𝔸f E)} (h : Q p = ⟦x⟧) {w : SplitFinPlace E}
      (hw : 𝔑 ∉ (star w.val).asIdeal) :
      ∃ c : GL n (LocField (w : FinPlace E)),
        ∀ (y : GL n E) (g : GL n (LocField (w : FinPlace E))),
          Q (y * p.1, p.2 * ofSplitPlace w.prop (c * g)) = ⟦toFinGL y * (x * conjAtSplit w g)⟧ :=
    exists_forall_mk_eq_mk_mul_conjAtSplit h hw
  refine ⟨φ, fun g ↦ ?_, fun x k hk ↦ ?_, fun x hx ↦ ?_, fun w hw x ↦ ?_⟩
  · simpa using hφ (p := (1, g)) (by simp [Q])
  · simp [φ, hk]
  · -- A coset of `toFinGL y * invTransposeGL u` consists of definite frames.
    refine hφ_zero fun ⟨⟨y, u⟩, hp⟩ ↦ hx ?_
    simpa [ratConj, mul_assoc] using
      IsSignedFrame.mul ⟨1, h_frame u⟩ y (QuotientGroup.eq.mp hp).left
  · -- The linear map at `x`: evaluate a translate at `p.2` and apply `ξ p.1`, or `0` off the
    -- cosets.
    by_cases hx : ∃ p : GL n E × Gf E n, Q p = ⟦x⟧
    · obtain ⟨p, hp⟩ := hx
      obtain ⟨c, hc⟩ := h_move hp hw
      refine ⟨ξ p.1 ∘ₗ LinearMap.proj p.2 ∘ₗ rightRegular ℂ (Gf E n) W (ofSplitPlace w.prop c),
        fun y g ↦ ?_⟩
      simpa [mul_assoc] using hφ (hc y g)
    · refine ⟨0, fun y g ↦ ?_⟩
      have h_none : ¬∃ p : GL n E × Gf E n, Q p = ⟦toFinGL y * (x * conjAtSplit w g)⟧ := by
        -- Otherwise, moving back by `y⁻¹` and `g⁻¹` puts `x` on one of the cosets.
        rintro ⟨p, hp⟩
        obtain ⟨c, hc⟩ := h_move hp hw
        exact hx ⟨_, (hc y⁻¹ g⁻¹).trans (by simp [mul_assoc])⟩
      simp [hφ_zero h_none]

/-- Let `f ≠ 0` on `Gf E n` take values in a finite-dimensional `W`, let rational unitary matrices
act on `f` through `ξ`, let `f` be invariant at the neat level `𝔑`, and let some split place `w₀`
have `𝔑 ∉ star w₀`. Then some nonzero `ψ` in `definiteForms 𝔑 ξ` exists. This means `ψ` is left
`ξ`-equivariant under `GL n E`, zero off the definite frames, and right `levelGU n 𝔑`-invariant. It
has a central character `ω` (the finite ideles of `QuadField d` act through `centralScalar` by `ω`),
and at each split `w` with `𝔑 ∉ star w`, its translates are the images of those of `f` under one
linear map `L`. -/
lemma New.GaloisRep.exists_central_eigenform {E : Type} [Field E] [CMBase E] {d : ℕ}
    [HasQuadSubfield d E] {n W : Type} [Fintype n] [DecidableEq n] [Nonempty n] [AddCommGroup W]
    [Module ℂ W] [Module.Finite ℂ W] (ξ : Representation ℂ (GL n E) W) {f : Gf E n → W} (hf : f ≠ 0)
    {𝔑 : 𝓞 E} (h_neat : IsNeat n 𝔑) (w₀ : SplitFinPlace E) (hw₀ : 𝔑 ∉ (star w₀.val).asIdeal)
    (h_rat : ∀ y ∈ U (1 : Matrix n n E), ∃ c : Gf E n,
      (∀ u : Gf E n, f (c * u) = ξ y (f u)) ∧ invTransposeGL c.val = toFinGL y)
    (h_level : ∀ u : Gf E n, invTransposeGL u.val ∈ levelGU n 𝔑 → u ∈ rightStabilizer f) :
    ∃ ψ ∈ Variety.definiteForms 𝔑 ξ,
      ψ ≠ 0 ∧
      (∃ ω : (𝔸f (QuadField d))ˣ →* ℂ, ∀ x : (𝔸f (QuadField d))ˣ,
        rightRegular ℂ (GL n (𝔸f E)) W (centralScalar x) ψ = ω x • ψ) ∧
      ∀ w : SplitFinPlace E, 𝔑 ∉ (star w.val).asIdeal → ∃ L : (Gf E n → W) →ₗ[ℂ] GL n (𝔸f E) → W,
        ∀ g : GL n (LocField (w : FinPlace E)),
        rightRegular ℂ (GL n (𝔸f E)) W (conjAtSplit w g) ψ =
          L (rightRegular ℂ (Gf E n) W (ofSplitPlace w.2 g) f) := by
  obtain ⟨φ, hφ, hφ_level, hφ_zero, hφ_loc⟩ := exists_frame_extension ξ h_rat h_level
  choose L hL using hφ_loc
  let s : (𝔸f (QuadField d))ˣ →* GL n (𝔸f E) := centralScalar
  let ρ : (𝔸f (QuadField d))ˣ →* (GL n (𝔸f E) → W) →ₗ[ℂ] GL n (𝔸f E) → W :=
    (rightRegular ℂ (GL n (𝔸f E)) W).comp s
  have h_central (x : (𝔸f (QuadField d))ˣ) (g : GL n (𝔸f E)) : g * s x = s x * g :=
    commute_scalar_GL ..
  have hL_one (w : SplitFinPlace E) (hw : 𝔑 ∉ (star (w : FinPlace E)).asIdeal) (x : GL n (𝔸f E))
      (g : GL n (LocField (w : FinPlace E))) :
      φ (x * conjAtSplit w g) = L w hw x (rightRegular ℂ (Gf E n) W (ofSplitPlace w.prop g) f) := by
    simpa using hL w hw x 1 g
  have hφ_rat (x : GL n (𝔸f E)) (y : GL n E) : φ (toFinGL y * x) = ξ y (φ x) := by
    have h_x : φ x = L w₀ hw₀ x f := by simpa using hL_one w₀ hw₀ x 1
    simpa [h_x] using hL w₀ hw₀ x y 1
  -- The central translates of `φ` span a nonzero subspace of the finite-dimensional space of forms.
  have h_le : cyclicSpan ρ φ ≤ Variety.definiteForms 𝔑 ξ := by
    -- Each central translate `ρ x φ` is equivariant, vanishes off the definite frames and is
    -- invariant under the level.
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun x ↦ ⟨⟨?_, ?_⟩, ?_⟩)
    · intro y z
      simp [ρ, hφ_rat, mul_assoc]
    · refine fun z hz ↦ hφ_zero _ fun h_frame ↦ hz ?_
      simpa [s, ratConj] using h_frame.mul 1 (inv_mem (centralScalar_mem_GU x).left)
    · simp +contextual [ρ, funext_iff, h_central, ← mul_assoc, hφ_level]
  have : Module.Finite ℂ (Variety.definiteForms 𝔑 ξ) := finite_definiteForms ξ h_neat
  have : Module.Finite ℂ (cyclicSpan ρ φ) := .of_fg (.of_le .of_finite h_le)
  have hφ_ne : φ ≠ 0 := fun h_zero ↦ hf (funext fun g ↦ by simp [← hφ g, h_zero])
  have h_ne : ¬cyclicSpan ρ φ ≤ ⊥ := fun h_bot ↦ hφ_ne (h_bot self_mem_cyclicSpan)
  obtain ⟨ω, ψ, hψ_mem, hψ_ne, hω⟩ := exists_eigencharacter ρ apply_mem_cyclicSpan h_ne
  refine ⟨ψ, h_le hψ_mem, hψ_ne, ⟨ω, hω⟩, fun w hw ↦ ?_⟩
  -- `ψ` is a combination of central translates of `φ`; the same combination of the `L w hw` works.
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hψ_mem
  refine ⟨c.sum fun x r ↦ r • LinearMap.pi fun y ↦ L w hw (s x * y), fun g ↦ ?_⟩
  simp [ρ, funext_iff, Finsupp.sum, ← mul_assoc, h_central, hL_one w hw]

/-- A place `w` of `E` whose residue field has prime order and which does not contain `d` lies above
a place of `QuadField d` with `IsSplitPrimeToDisc`: that place contains `betaK d - b` for an integer
`b`, and this element is coprime to its conjugate. -/
lemma New.GaloisRep.isSplitPrimeToDisc_below_of_prime_norm {E : Type} [Field E] [NumberField E]
    {d : ℕ}
    [HasQuadSubfield d E] {w : FinPlace E} (hq_prime : w.q.Prime) (hd_notMem : ↑d ∉ w.asIdeal) :
    IsSplitPrimeToDisc (w.below (QuadField d)) := by
  -- The residue field at `w` has prime order and the class of `d` is nonzero, so it generates the
  -- additive group: `betaK d ≡ c * d` modulo `w` for an integer `c`.
  obtain ⟨c, hc⟩ :
      Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 (QuadField d)) (𝓞 E) (QuadField.betaK d)) ∈
        AddSubgroup.zmultiples (Ideal.Quotient.mk w.asIdeal (d : 𝓞 E)) :=
    mem_zmultiples_of_prime_card (hp := ⟨hq_prime⟩) rfl
      (mt Ideal.Quotient.eq_zero_iff_mem.mp hd_notMem)
  have hx_mem :
      QuadField.betaK d - ((c * d : ℤ) : 𝓞 (QuadField d)) ∈ (w.below (QuadField d)).asIdeal :=
    Ideal.mem_comap.mpr (by simpa using Ideal.Quotient.eq.mp hc.symm)
  refine ⟨c * d, hx_mem, 1 - 2 * c * QuadField.sqrtNegDInt d,
    2 * c * QuadField.sqrtNegDInt d + 1, ?_⟩
  -- A Bézout relation, from `star (betaK d) = 1 - betaK d` and `(2 * betaK d - 1) ^ 2 = -d`.
  have h_sq : (2 * QuadField.betaK d - 1) ^ 2 = -(d : 𝓞 (QuadField d)) := QuadField.sqrtNegDInt_sq d
  simp only [star_sub, QuadField.star_betaK, QuadField.sqrtNegDInt, Int.cast_mul, Int.cast_natCast,
    star_mul', star_intCast, star_natCast]
  linear_combination (-2 * (c : 𝓞 (QuadField d))) * h_sq

/-- Rank and characteristic polynomials from a Hodge–Tate frame: if the image of `r` spans the
diagonal matrices, `P w`, monic of degree `a`, kills `r` along `mostFrobenii E`, and `r` is
good at the place of `ε` with the free jumps `e i` of `κ` among its jumps, then `r` has rank `a` and
characteristic polynomials `P w` along `mostFrobenii E`: near `1` the cocharacter of the frame lies
in the Zariski closure of the image of `r`, and `card_eq_and_charpoly_eq` applies. -/
lemma New.GaloisRep.card_eq_and_eventually_charpoly_eq_of_hasNoSmallRelations {ℓ : ℕ}
    {E : Type} {a b : ℕ} [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E]
    [NeZero a] (κ : Weight E) {P : FinPlace E → Polynomial (PadicAlgCl ℓ)} (r : GalRep ℓ E (Fin b))
    (hr : Continuous r)
    (h_diag : ∀ v : Fin b → PadicAlgCl ℓ,
      diagonal v ∈ Submodule.span (PadicAlgCl ℓ) (Set.range fun g : Gal(Ω/E) ↦ (r g).val))
    (h_kill : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (P y.place).aeval (r y.frob).val = 0 ∧ (P y.place).IsMonicOfDegree a)
    {ε : Ω →+* PadicAlgCl ℓ} {e : Fin a → ℤ} (he_free : HasNoSmallRelations e)
    (he_jumps : ∀ i : Fin a, e i ∈ jumps κ a (RingHom.comp ιℓ.symm (ε.comp (algebraMap E Ω))))
    (h_good : IsGoodAt r ((intQpBar ℓ).comap ε))
    (h_jump : JumpsRelAt r ((intQpBar ℓ).comap ε) OccursIn (jumps κ a)) :
    Fintype.card (Fin b) = a ∧
      ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, (r y.frob).val.charpoly = P y.place := by
  -- A Hodge–Tate frame `T` at the place `A` of `ε`; its weights `k` include the `e i`.
  let A : ValuationSubring Ω := (intQpBar ℓ).comap ε
  obtain ⟨j, h_induces, hj_open, hj_range⟩ := exists_inducesPlace E Gal(Ω/E) (ι := ε) rfl
  -- The embedding `ε` and the open embedding `j` of the decomposition group, bundled.
  let chart : PadicPlaceEmbedding E A ℓ :=
    .mk (toOverGp := ⟨_, ⟨hj_open.isOpen_range⟩⟩) _ ⟨h_induces, hj_open, hj_range⟩
  obtain ⟨-, h_crys⟩ := h_good
  obtain ⟨T, k, hT, hk, -⟩ :=
    h_crys.isPotentiallyCrystalline.exists_isHodgeTateFrame (Pi.basisFun ..)
      (IsScalarTower.toAlgHom ..)
  -- Each `e i` is a jump of `κ` at `ε`, hence a jump of `r` at `A`: a weight `k`.
  have h_weights (i : Fin a) : e i ∈ Set.range k := by
    have h_jump_ne :
        jump (decompRep r A) (IsScalarTower.toAlgHom ℤ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]) (e i) ≠ 0 := by
      refine h_jump (L := chart) (g := 1) (fun _ ↦ rfl) (e i) ?_
      -- The embedding that `chart` induces through `g = 1` is the one of `ε`.
      convert Multiset.count_ne_zero.mpr (he_jumps i)
      ext x
      simp [chart]
      rfl -- `chart.e` is `ε` by definition
    rw [hk (e i), Multiset.count_ne_zero] at h_jump_ne
    simpa using h_jump_ne
  -- Near `1` the entries of `T⁻¹ * r g` are twisted translates of the entries of `T⁻¹`.
  have h_entries : ∀ᶠ g : decompGroup Gal(Ω/E) A in nearOne (decompGroup Gal(Ω/E) A),
      (T⁻¹.val * (r g).val.map (algebraMap ..)).uncurry = fun i : Fin b × Fin b ↦
        (cyclotomicGp (j g) ^ (-k i.1)).val • j g • T⁻¹.val.uncurry i := by
    refine hT.mono fun g hg ↦ funext fun i ↦ ?_
    -- `erw`: `Function.uncurry` here takes a matrix, read as a function of two indices
    erw [← inv_mul_apply_of_isHodgeTateFrame hg]
    simp [Matrix.mul_apply, Function.uncurry]
  -- So the cocharacter with weights `k` lies in the Zariski closure of the image of `r`, and
  -- `card_eq_and_charpoly_eq` gives the rank of `r` and its characteristic polynomials.
  refine card_eq_and_charpoly_eq r hr h_diag h_kill T⁻¹ k he_free h_weights fun G hG ↦ ?_
  -- `G` vanishes at `T⁻¹ * r g` near `1`, so at the translates, so at the cocharacter.
  have h_near : ∀ᶠ g : decompGroup Gal(Ω/E) A in nearOne (decompGroup Gal(Ω/E) A),
      G.aeval (T⁻¹.val * (r g).val.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])).uncurry = 0 := by
    rw [nearOne_eq_nhds_one hj_open]
    exact continuousAt_subtype_val (x := (1 : decompGroup Gal(Ω/E) A)) hG
  have h_twisted : ∀ᶠ g : decompGroup Gal(Ω/E) A in nearOne (decompGroup Gal(Ω/E) A),
      G.aeval (fun i : Fin b × Fin b ↦
        (cyclotomicGp (j g) ^ (-k i.1)).val • j g • T⁻¹.val.uncurry i) = 0 := by
    filter_upwards [h_entries, h_near] with g h_eq h_zero using by rwa [← h_eq]
  -- `convert`: the entries of the cocharacter matrix `diagonal (LaurentPolynomial.T ∘ k)` times
  -- `T⁻¹` appear only after the matrix product is expanded inside `aeval`.
  convert aeval_cocharacter_eq_zero (fun i : Fin b × Fin b ↦ k i.1) T⁻¹.val.uncurry G
    (nhds_one_le_map_nearOne _ h_twisted)
  simp [Function.uncurry]

/-- Let `ψ ≠ 0` lie in `definiteForms 𝔑 ξ`, with `𝔑 ≠ 0`, and let the ideles `x` of `QuadField d`
act on `ψ` through the central scalars by `ω x` (`hψ_cen`). Let the scalar matrix of `x̄`, for `x`
in `(QuadField d)ˣ`, act in `ξ` by `∏ s, s x ^ (-A s)` (`hξ_centre`). Then `(ω, A)` is an algebraic
Hecke character of `QuadField d` (a member of `algHeckeChars`), and its base change to `E` is
unramified at every place `w` with `IsSafe 𝔑 w`. -/
lemma New.GaloisRep.centralChar_mem_algHeckeChars_and_charUnramifiedAt {E : Type} [Field E]
    [CMBase E]
    [EmbeddedNumberField E] {d : ℕ} [HasQuadSubfield d E] {n W : Type} [Fintype n] [DecidableEq n]
    [Nonempty n] [AddCommGroup W] [Module ℂ W] {ξ : Representation ℂ (GL n E) W} {𝔑 : 𝓞 E}
    (h𝔑 : 𝔑 ≠ 0) {ψ : GL n (𝔸f E) → W} (hψ_mem : ψ ∈ Variety.definiteForms 𝔑 ξ) (hψ_ne : ψ ≠ 0)
    {ω : (𝔸f (QuadField d))ˣ →* ℂ}
    (hψ_cen : ∀ x : (𝔸f (QuadField d))ˣ,
      rightRegular ℂ (GL n (𝔸f E)) W (centralScalar x) ψ = ω x • ψ)
    {A : (QuadField d →+* ℂ) → ℤ}
    (hξ_centre : ∀ x : (QuadField d)ˣ,
      ξ (GeneralLinearGroup.scalar n (star (x.map (algebraMap (QuadField d) E)))) =
        (∏ s : QuadField d →+* ℂ, s x ^ (-A s)) • 1) :
    ∃ hω : (ω.toHomUnits, Multiplicative.ofAdd A) ∈ algHeckeChars (QuadField d), ∀ w : FinPlace E,
      IsSafe 𝔑 w →
      New.CharUnramifiedAt (AlgHeckeChar.baseChange (E := E)
        ⟨(ω.toHomUnits, Multiplicative.ofAdd A), hω⟩).val.1 w := by
  have hω_eq {x : (𝔸f (QuadField d))ˣ} {c : ℂ}
      (h : rightRegular ℂ (GL n (𝔸f E)) W (centralScalar x) ψ = c • ψ) : ω x = c :=
    smul_left_injective ℂ hψ_ne ((hψ_cen x).symm.trans h)
  obtain ⟨⟨hψ_rat, -⟩, hψ_level⟩ := hψ_mem
  have hω_level (x : (𝔸f (QuadField d))ˣ) (hx : centralScalar x ∈ levelGU n 𝔑) :
      ω.toHomUnits x = 1 := Units.ext (hω_eq (hψ_level ⟨centralScalar x, hx⟩))
  refine ⟨⟨?_, fun x ↦ hω_eq (funext fun y ↦ ?_)⟩, fun w hw x hx ↦ hω_level _ ?_⟩
  · -- The kernel contains the ideles whose central scalar has level `𝔑`, an open subgroup.
    refine isOpen_mono (fun x hx ↦ hω_level x ⟨(centralScalar_mem_GU x).left, mem_comap.mp hx⟩)
      ((Variety.isOpen_congruenceGL_span h𝔑).preimage (.of_coeHom_comp <| .matrix_diagonal ?_))
    simp [starRingEnd_apply]
    fun_prop
  · -- On `(QuadField d)ˣ` the central scalar is rational, so it acts through `ξ`.
    let z : GL n E := .scalar n (star (x.map (algebraMap (QuadField d) E)))
    have hz : centralScalar (principalIdele x) = toFinGL z := by
      simp [z, Units.ext_iff, starRingEnd_apply]
    calc ψ (y * centralScalar (principalIdele x))
        = ψ (centralScalar (principalIdele x) * y) := congrArg ψ (commute_scalar_GL ..)
      _ = ξ z (ψ y) := by rw [hz, hψ_rat z y]
      _ = _ := by simp [z, hξ_centre]
  · -- The norm of a local unit at `w` gives an integral scalar, trivial at the places of `𝔑`.
    obtain ⟨-, -, hw_conj⟩ := hw
    refine mem_levelGU_of_map_evalAt_eq (centralScalar_mem_GU _).left ?_ fun u hu ↦
      ⟨1, by simpa using evalAt_centralScalar_of_ne (hw_conj u · hu) x⟩
    have h_unit : locIdele w x ∈ (Ô E).units :=
      idelesUnitOff_empty.le (locIdele_mem_idelesUnitOff hx)
    simpa [mem_intGL, ← map_inv, ite_mem, diagonal, star_eq_adeleMap, starRingEnd_apply] using
      h_unit.imp adeleNorm_mem_Ô adeleNorm_mem_Ô
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.WeightCongruence
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# ℓ-adic models of algebraic forms and congruences that change the weight

A prime `l` and an isomorphism `ιℓ` from `ℂ` to the algebraic closure of `ℚ_[l]` are fixed. Twisting
an algebraic modular form by its weight, evaluated at the components of `g` above `l`, gives its
`l`-adic model. An ultrametric Stone–Weierstrass theorem is proved. It shows that combinations of
matrix coefficients of free weights are uniformly dense among continuous `l`-adic functions that
factor through general linear groups over one finite extension of `ℚ_[l]`.

## Main definitions and results

* `New.padicComponents`: the continuous homomorphism sending `g` to its components at the places
  above `l` induced by the embeddings `New.weightEmbedding`, one for each infinite place.
* `New.padicModel`: the `ιℓ`-semilinear map `f ↦ (g ↦ M ρ_κ'(z g)⁻¹ ιℓ(f g))`, where `ρ` is
  `New.weylRep` and `z` is `New.padicComponents`.
* `New.stoneWeierstrass_ultrametric`: a function that agrees with an element of `N` on each fibre of
  the family of all multipliers lies in the closure of `N`.
* `New.mem_uniformClosure_weylRep_coeff`: a continuous function that factors through
  `z : X → ∏ GL_N(k)`, whose entries lie in one finite extension of `ℚ_[l]`, is a uniform limit
  (`New.uniformClosure`) of combinations of matrix coefficients of free weights.
* `New.GaloisRep.exists_padicModel_hecke_contraction`: a Hecke operator at a split place, acting on
  `l`-adic functions without increasing the sup norm. It acts on the model of an eigenform by a
  fixed multiple of a coefficient of the Hecke polynomial.
* `New.padicModel_mem_uniformClosure`: the model of a form `f` is a uniform limit from the span of
  models of forms of level `K` and character `θ` whose weights are free (`New.HasNoSmallRelations`)
  at a chosen set `T` of places, if the elements of `K` trivial over `T` fix `f` and have `θ = 1`.

Notions from other files:
* `New.Space.forms`: Algebraic modular forms of weight κ on a definite space V: functions f on G_f
  with open right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `New.Space.weightRep`.
* `New.Weight`: for `κ : Weight E` and an infinite place `v` of `E`, `κ.1 v h` is the number of
  columns of height `h` of a Young diagram, and `κ.2 v` is an integer exponent of the determinant.
* `New.weylRep`: The monoid homomorphism from ∏_τ GL(n_τ,R) to square matrices sending g to ∏_τ
  det(g_τ)^{e_τ} times the Schur matrix of g, for integers e_τ; its rows and columns are indexed by
  `WeylIndex`/`WeylIndexFamily`, the coordinates of vectors of weight κ.
* `New.HasHeckePolyAt`: At the split place w, f is fixed by K_w, each Hecke operator T_{w,j} acts on
  f by a scalar t_j, and P = Σ(−1)^j q_w^{j(j−1)/2} t_j X^{n−j}.
* `New.ofSplitPlace`: For a split place w, the homomorphism GL_n(E_w) → G_f sending g to the unitary
  element with component g at w and 1 off w, w̄.

## Relation to the literature

Known result: Non-archimedean Stone–Weierstrass theorem for modules (localisation form). The result
concerns scalar-valued functions on a compact space over an ultrametric normed field. A continuous
function that agrees with some member of a subspace on each level set of the subspace's multipliers
lies in the closure of that subspace. Source: Dieudonné 1944; Kaplansky, The Weierstrass theorem in
fields with valuations (1950); module form as in Prolla, Approximation of Vector Valued Functions
(1977) and Topics in Functional Analysis over Valued Division Rings (1982).

Known result: Density of algebraic vectors, congruences to supercuspidal types, and limits of
eigensystems. For definite unitary groups, a form is an l-adic uniform limit of forms with very
different weight gaps at some embeddings and a prescribed character on the level, such as a wild
type. No completed cohomology or congruences modulo powers of l are used. Source: M. Emerton, V.
Paškūnas, On the density of supercuspidal points of fixed regular weight, J. Éc. polytech. Math. 7
(2020); J. Fintzen, S. W. Shin, Congruences of algebraic automorphic forms and supercuspidal
representations, Camb. J. Math. 9 (2021); Kaplansky, Proc. AMS 1 (1950).
-/

noncomputable section

/-!
## The ℓ-adic model of an algebraic form

* `New.comp_weightRep_eq_weylRep_mulVec`: on a rational point the weight acts, after `ιℓ`, through
  `New.padicComponents`.
-/

section EllAdicModel

open _root_.GRHReadable.Matrix _root_.Matrix _root_.RingHomClass _root_.IntermediateField

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {l : ℕ} [Fact l.Prime] [PadicIso l] (κ κ' : Weight E)

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- The ι-semilinear map sending f to the l-adic function g ↦ M ρ_{κ'}(z(g))⁻¹ ι(f(g)), with
z = `New.padicComponents`, viewed as a function of g and a coordinate. -/
def padicModel (M : Matrix (WeylIndex n κ.1) (WeylIndexFamily (fun _ ↦ n) κ'.1) (PadicAlgCl l)) :
    (Gf E n → WeylIndexFamily (fun _ ↦ n) κ'.1 → ℂ) →ₛₗ[toRingHom ιℓ]
      Gf E n × WeylIndex n κ.1 → PadicAlgCl l where
  toFun f x := (M *ᵥ weylRep κ'.1 κ'.2 (padicComponents x.1)⁻¹ *ᵥ ιℓ ∘ f x.1) x.2
  map_add' f g := funext fun x ↦ by
    have h_add : ιℓ ∘ (f + g) x.1 = ιℓ ∘ f x.1 + ιℓ ∘ g x.1 := funext fun i ↦ map_add ιℓ _ _
    simp [mulVec_add]
  map_smul' c f := funext fun x ↦ by
    have h_smul : ιℓ ∘ (c • f) x.1 = ιℓ c • ιℓ ∘ f x.1 := funext fun i ↦ map_mul ιℓ c (f x.1 i)
    rw [h_smul, mulVec_smul, mulVec_smul]
    rfl

/-- For a rational point `γ`, applying `ιℓ` turns the action of `γ` on vectors of weight `κ` into
multiplication by the matrix `weylRep` at `padicComponents` of the finite adelic image of `γ`. -/
lemma comp_weightRep_eq_weylRep_mulVec (γ : U (stdSpace E n).J) (x : WeylIndex n κ.1 → ℂ) :
    ιℓ ∘ (stdSpace E n).weightRep κ.1 κ.2 γ x =
      weylRep κ.1 κ.2 (padicComponents (stdEmbFin γ)) *ᵥ ιℓ ∘ x := by
  -- At a rational point `γ`, the component `v` of `padicComponents` is the image of `γ` under
  -- `weightEmbedding ιℓ v`.
  have h_comp : padicComponents (stdEmbFin γ) =
      fun v ↦ GeneralLinearGroup.map (weightEmbedding (toRingHom ιℓ) v) γ := by
    ext
    -- `using!` is needed: the component is `adeleExtension` only after unfolding the chosen
    -- extension of the place, which plain `simpa` does not do
    simpa [padicComponents_toFun, Gf.atPlace] using! adeleExtension_algebraMap ..
  rw [h_comp]
  exact map_weightRep (toRingHom ιℓ) ..

end New

end EllAdicModel

/-!
## Density of matrix coefficients of weights

A Stone–Weierstrass theorem over an ultrametric field `k`, applied to matrix coefficients of general
linear groups. For a submodule `N` of `C(X, k)`, `N / N` is the set of its multipliers.
-/

section FreeWeightDensity

open _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.IsUltrametricDist _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.Submodule _root_.Fintype _root_.ContinuousMap

variable {X k : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X] [NormedField k]
  [IsUltrametricDist k]

/-- An ultrametric Stone–Weierstrass theorem. Suppose that for each point `a` some `d ∈ N` equals
`φ` at all points where every multiplier `u ∈ N / N` takes the same value as at `a`. Then `φ` lies
in the closure of `N`. -/
lemma New.stoneWeierstrass_ultrametric (N : Submodule k C(X, k)) (φ : C(X, k))
    (h_fibre : ∀ a : X, ∃ d ∈ N, ∀ x : X, (∀ u ∈ N / N, u x = u a) → φ x = d x) :
    ∀ ε > (0 : ℝ), ∃ g ∈ N, ‖φ - g‖ ≤ ε := by
  -- Suppose `φ` is at distance more than `ε` from every element of `N`. A maximal ideal `m` of the
  -- ring of bounded multipliers cuts out a set `Z` on which all multipliers are constant, so some
  -- `d ∈ N` agrees with `φ` on `Z`, and a multiplier outside `m` makes `φ - d` small everywhere.
  by_contra! ⟨ε, hε, h_far⟩
  -- `B` is the ring of the multipliers of norm at most one.
  let A : Subalgebra k C(X, k) := (N / N).toSubalgebra (by simp) fun x y hx hy z hz ↦ by
    simpa [mul_assoc] using hx _ (hy _ hz)
  let B := A.toSubring ⊓ {closedBall_openAddSubgroup _ one_pos, Submonoid.unitClosedBall _ with}
  have norm_le_one (c : B) : ‖(c : C(X, k))‖ ≤ 1 := mem_closedBall_zero_iff.mp c.property.2
  have mul_mem_N (c : B) {d : C(X, k)} (hd : d ∈ N) : (c : C(X, k)) * d ∈ N := c.property.1 d hd
  -- The `w` with `w * φ` within `ε` of `N` form a proper ideal of `B`; a maximal ideal holds it.
  obtain ⟨m, _, h_near⟩ : ∃ m : Ideal B, m.IsMaximal ∧
      ∀ w : B, ∀ g ∈ N, ‖w.1 * φ - g‖ ≤ ε → w ∈ m := by
    let N' : Submodule B C(X, k) :=
      { N.toAddSubmonoid with smul_mem' := fun c _ hd ↦ mul_mem_N c hd }
    let ball : Submodule B C(X, k) := ⟨(closedBall_openAddSubgroup _ hε).1.1,
      fun c _ ↦ by simpa using! norm_mul_le_of_le (norm_le_one c)⟩
    -- `1` is not in it, as `φ` is far from `N`
    have h_ne_top : (N' ⊔ ball).comap (LinearMap.toSpanSingleton B C(X, k) φ) ≠ ⊤ := by
      simpa [N', ball, Ideal.eq_top_iff_one, Submodule.mem_sup, ← eq_sub_iff_add_eq',
        closedBall_openAddSubgroup] using h_far
    obtain ⟨m, hm, h_le⟩ := Ideal.exists_le_maximal _ h_ne_top
    exact ⟨m, hm, fun w g hg h ↦
      h_le (mem_sup.2 ⟨g, hg, _, by simpa [ball] using! h, add_sub_cancel ..⟩)⟩
  let P := m.primeCompl
  have : Nonempty P := ⟨1⟩
  let Z : Set X := {x | ∀ f : P, 1 ≤ ‖(f : C(X, k)) x‖}
  -- By compactness, a bound for `g` on `Z` holds for `f * g` everywhere, for some `f ∉ m`.
  have h_small (g : C(X, k)) {r : ℝ} (hr : 0 < r) (hg : ∀ x ∈ Z, ‖g x‖ ≤ r) :
      ∃ f : P, ‖(f : C(X, k)) * g‖ ≤ r := by
    let U (f : P) : Set X := ((f : C(X, k)) * g) ⁻¹' Metric.closedBall 0 r
    have h_cover (x : X) : ∃ f : P, x ∈ U f := by
      by_cases hx : x ∈ Z
      · exact ⟨1, by simpa [U] using hg x hx⟩
      -- Off `Z` some `f` has size less than one, and a power of it serves.
      obtain ⟨f, hf⟩ : ∃ f : P, ‖(f : C(X, k)) x‖ < 1 := by simpa [Z] using hx
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < r / (‖g x‖ + 1) by positivity) hf
      use f ^ n
      suffices h_le : ‖(f : C(X, k)) x‖ ^ n * ‖g x‖ ≤ r by simpa [U] using h_le
      calc ‖(f : C(X, k)) x‖ ^ n * ‖g x‖ ≤ r / (‖g x‖ + 1) * ‖g x‖ := by grw [hn]
        _ ≤ r := by simp [field]
    have h_mono (e f : P) : U f ⊆ U (e * f) := fun x hx ↦ by
      simp [U, mul_assoc] at hx ⊢
      grw [norm_coe_le_norm, norm_le_one, one_mul, hx]
    have h_open (f : P) : IsOpen (U f) :=
      (isOpen_closedBall 0 hr.ne').preimage ((f : C(X, k)) * g).continuous
    have h_directed : Directed (· ⊆ ·) U := fun e f ↦
      ⟨e * f, by simpa [mul_comm] using h_mono f e, h_mono e f⟩
    obtain ⟨f, hf⟩ : ∃ f : P, Set.univ ⊆ U f := isCompact_univ.elim_directed_cover U h_open
      (fun x _ ↦ Set.mem_iUnion.2 (h_cover x)) h_directed
    exact ⟨f, by simpa [U, norm_le, hr.le, Set.subset_def] using hf⟩
  have h_const (u : C(X, k)) (hu : u ∈ N / N) (x : X) (hx : x ∈ Z) (a : X) (ha : a ∈ Z) :
      u x = u a := by
    -- On `Z`, `v` vanishes at `a` and is largest at some `y`. Suppose `v y ≠ 0`.
    let v : C(X, k) := u - .const X (u a)
    have hZ : IsClosed Z := isClosed_le (f := 1) (g := fun x (f : P) ↦ ‖(f : C(X, k)) x‖)
      (by fun_prop) (by fun_prop)
    obtain ⟨y, hy, h_max⟩ : ∃ y ∈ Z, IsMaxOn (fun x : X ↦ ‖v x‖) Z y :=
      hZ.isCompact.exists_isMaxOn ⟨x, hx⟩ (by fun_prop)
    refine eq_of_norm_sub_le_zero ((h_max hx).trans (not_lt.1 fun h_pos ↦ ?_))
    obtain ⟨f, hf⟩ := h_small v h_pos h_max
    -- `w = f * v / v y` vanishes at `a` and `f - w` at `y`, so both lie in `m`, while `f` does not.
    let w : B := ⟨(v y)⁻¹ • (f * v),
      A.smul_mem (mul_mem f.1.2.1 (sub_mem hu (algebraMap_mem ..))) _, by
        simpa [norm_smul, field, closedBall_openAddSubgroup]⟩
    have w_mem : w ∈ m := by_contra fun hw ↦ (ha ⟨w, hw⟩).not_gt (by simp [w, v])
    have diff_mem : f - w ∈ m := by_contra fun hw ↦
      (hy ⟨_, hw⟩).not_gt (by simp [w, mul_comm, norm_pos_iff.1 h_pos])
    exact f.property ((m.sub_mem_iff_left w_mem).mp diff_mem)
  -- Take `d` for a point of `Z` (any point if `Z` is empty).
  obtain ⟨d, hd, hφd⟩ := h_fibre (Classical.epsilon fun x ↦ x ∈ Z)
  -- On `Z` all multipliers are constant, so `φ = d` there.
  have h_bound : ∀ x ∈ Z, ‖(φ - d) x‖ ≤ ε := fun x hx ↦ by
    simp [hφd x fun u hu ↦ h_const u hu x hx _ (Classical.epsilon_spec ⟨x, hx⟩), hε.le]
  obtain ⟨f, hf⟩ := h_small (φ - d) hε h_bound
  have h_near_f : ‖(f : C(X, k)) * φ - (f : C(X, k)) * d‖ ≤ ε := by rwa [← mul_sub]
  exact f.property (h_near f _ (mul_mem_N f hd) h_near_f)

/-- An algebraically closed extension of `ℚ_[l]` has infinite degree over every finite extension. -/
lemma New.natCast_le_rank_of_isAlgClosed {l : ℕ} [Fact l.Prime] {K : Type*} [Field K]
    [Algebra ℚ_[l] K] [IsAlgClosed K] (L : IntermediateField ℚ_[l] K) [Module.Finite ℚ_[l] L]
    (N : ℕ) : N ≤ Module.rank L K := by
  by_contra! rank_lt
  have : Module.Finite L K :=
    rank_lt_aleph0_iff.mp (rank_lt.trans (Cardinal.natCast_lt_aleph0 (n := N)))
  have : Module.Finite ℚ_[l] K := .trans L K
  -- With `n` the degree, take an `(n + 1)`-th root `β` of `l`. The valuations of the norms give
  -- `(n + 1) ∣ n`.
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (l : K) (finrank ℚ_[l] K).succ_pos
  have val_eq : (finrank ℚ_[l] K + 1) * (Algebra.norm ℚ_[l] β).valuation = finrank ℚ_[l] K := by
    simpa [Algebra.norm_natCast] using congrArg (fun x ↦ (Algebra.norm ℚ_[l] x).valuation) hβ
  have h_le : (finrank ℚ_[l] K + 1 : ℤ) ≤ finrank ℚ_[l] K :=
    Int.le_of_dvd (mod_cast finrank_pos) ⟨_, val_eq.symm⟩
  lia

/-- Natural numbers `y 0, …, y (n - 1)` in which each `y j` is below `y i / (n + 1) ^ 2` for all
`i < j` give free integers `-y i` (`New.HasNoSmallRelations`: a short sum of them, with its number
of terms, determines how often each occurs). -/
lemma New.hasNoSmallRelations_of_lacunary {n : ℕ} (y : Fin n → ℕ)
    (h_gap : ∀ i : Fin n, ∀ j > i, y j < y i / (n + 1) ^ 2) :
    HasNoSmallRelations fun i : Fin n ↦ -(y i : ℤ) := by
  -- On the vectors `α` of a fixed total `d ≤ (n + 1) ^ 2`, the sum `∑ i, α i * y i` is strictly
  -- increasing for the lexicographic order.
  refine fun d hd ↦ StrictAntiOn.injOn (α := Lex _) ?_
  rintro (α : Fin n →₀ ℕ) (hα : Finsupp.degree α = d) (β : Fin n →₀ ℕ) (hβ : Finsupp.degree β = d)
    (⟨j, h_eq, h_lt⟩ : α.Lex _ _ β)
  -- Compare term by term: `α i = β i` for `i < j`, at `i = j` we gain `y j + 1`, and for `j < i`
  -- each of the `α i` summands `y i + 1` is at most `y j / (n + 1) ^ 2`.
  have h_term (i : Fin n) : α i * y i + α i + (if i = j then y j + 1 else 0) ≤
      β i * y i + β i + α i * (y j / (n + 1) ^ 2) := by
    grind [mt (Nat.mul_le_mul_left (α i) ∘ h_gap j i), mul_le_mul_left h_lt (y j)]
  have h_sum : ∑ i : Fin n, α i * y i + d + (y j + 1) ≤
      ∑ i : Fin n, β i * y i + d + d * (y j / (n + 1) ^ 2) := by
    have hα_sum : ∑ i, α i = d := by simpa [Finsupp.degree_eq_sum] using hα
    have hβ_sum : ∑ i, β i = d := by simpa [Finsupp.degree_eq_sum] using hβ
    simpa [← sum_mul, hα_sum, hβ_sum, sum_add_distrib] using sum_mono h_term
  -- The loss is at most `y j`, since `d ≤ (n + 1) ^ 2`.
  have h_loss : d * (y j / (n + 1) ^ 2) ≤ y j := by grw [hd, Nat.mul_div_le]
  simpa [Finsupp.weight_eq_sum] using
    Int.ofNat_lt.mpr (show ∑ i, α i * y i < ∑ i, β i * y i by lia)

/-- Column multiplicities `κ h` that equal `(N + 1) ^ (4 * (N - h))` for `h ≥ 2` and are at least
that for `h = 1` give a weight whose shifted entries `-∑_{j < h < N} (κ h + 1)`, `j < N`, are free
(`New.HasNoSmallRelations`). -/
lemma New.hasNoSmallRelations_of_rapid_decrease {N : ℕ} {κ : ℕ → ℕ}
    (hκ_one : (N + 1) ^ (4 * (N - 1)) ≤ κ 1)
    (hκ : ∀ h ≥ (2 : ℕ), κ h = (N + 1) ^ (4 * (N - h))) :
    HasNoSmallRelations fun j : Fin N ↦ -∑ h ∈ Ioo (j : ℕ) N, (κ h + 1) := by
  let y (j : Fin N) : ℕ := ∑ h ∈ Ioo j.val N, (κ h + 1)
  refine hasNoSmallRelations_of_lacunary y fun i j hij ↦ ?_
  -- The sum `y j` has at most `N` terms, all small against the term `κ j` of `y i`.
  have term_le (a : ℕ) (ha : a ∈ Ioo j.val N) : κ a + 1 ≤ (N + 1) ^ (4 * (N - j) - 3) := by
    rw [hκ a (by grind), Nat.succ_le_iff]
    gcongr <;> grind -- `1 < N + 1` as there is a `j : Fin N`, and `j < a`
  calc
    y j < (N + 1) * (N + 1) ^ (4 * (N - j) - 3) :=
      (sum_le_card_nsmul _ _ _ term_le).trans_lt
        (Nat.mul_lt_mul_of_pos_right (by grind [Nat.card_Ioo]) (by simp))
    _ = (N + 1) ^ (4 * (N - j)) / (N + 1) ^ 2 := by
      rw [Nat.pow_div (by grind) (by simp), ← pow_succ']
      grind
    _ ≤ (κ j + 1) / (N + 1) ^ 2 := Nat.div_le_div_right (by grind)
    _ ≤ y i / (N + 1) ^ 2 :=
      Nat.div_le_div_right (single_le_sum (f := fun h ↦ κ h + 1) (by simp) (by grind))

/-- Let `k` be an algebraically closed ultrametric normed field over `ℚ_[l]`, `X` compact, and `z` a
continuous family, over a finite set `Φ`, of invertible `N × N` matrices with entries in one finite
extension `L` of `ℚ_[l]`. A continuous `φ` factoring through `z` is a uniform limit of sums of
matrix coefficients `γ ↦ β ⬝ᵥ weylRep κ e (z γ) *ᵥ ξ` (any `e`) of weights `(κ, e)` satisfying a
freeness condition at every `τ`. The condition is that the integers
`e_j = -∑_{j < h < N} (κ τ h + 1)`, `j < N`, have no small relations (`New.HasNoSmallRelations`): if
`α`, `β` are vectors of natural numbers with `∑ α j = ∑ β j ≤ (N + 1) ^ 2` and
`∑ α j e_j = ∑ β j e_j`, then `α = β` (these `e_j`, `α`, `β` are not the `e`, `β` of the matrix
coefficients). -/
lemma New.mem_uniformClosure_weylRep_coeff {l N : ℕ} {Φ : Type} [Fact l.Prime] [Algebra ℚ_[l] k]
    [IsAlgClosed k] [Fintype Φ] [DecidableEq Φ] (z : C(X, Φ → GL (Fin N) k))
    (L : IntermediateField ℚ_[l] k) [Module.Finite ℚ_[l] L]
    (hL : ∀ (γ : X) (τ : Φ) (i j : Fin N), z γ τ i j ∈ L) {φ : X → k} (hφ : Continuous φ)
    (h_factors : φ.FactorsThrough z) :
    φ ∈ uniformClosure
        {ψ : X → k |
          ∃ (κ : Φ → ℕ → ℕ) (e : Φ → ℤ), ∃ β ξ : WeylIndex (Fin N) κ → k,
            (∀ τ : Φ, HasNoSmallRelations fun j : Fin N ↦ -∑ h ∈ Ioo ↑j N, (κ τ h + 1)) ∧
            ψ = fun γ : X ↦ β ⬝ᵥ weylRep κ e (z γ) *ᵥ ξ} := by
  -- Evaluate semi-invariant polynomials `F` at `z γ * y` for a fixed triangular `y`. The functions
  -- so obtained from the weights `κ d` span a space `S` of matrix coefficients. The first-column
  -- entries multiply `S` into itself and determine `z γ`, so `stoneWeierstrass_ultrametric`
  -- applies.
  obtain ⟨v, hv⟩ : ∃ v : Fin N → k, LinearIndependent L v :=
    exists_linearIndependent_of_le_rank (natCast_le_rank_of_isAlgClosed L N)
  let y (x : (Σ _ : Φ, Fin N) × ℕ) : k := if x.2 ≤ x.1.2 then v x.1.2 else 0
  let κ (d : Φ → ℕ) (τ : Φ) (h : ℕ) : ℕ := (N + 1) ^ (4 * (N - h)) + if h = 1 then d τ else 0
  let E (F : MatrixPoly (Σ _ : Φ, Fin N) k) : C(X, k) :=
    ⟨fun γ ↦ (rowSubst (fun τ ↦ (z γ τ).1) F).eval y, by
      simp [rowSubst, eval₂_eq, hom_bind₁]
      fun_prop⟩
  let S : Submodule k C(X, k) :=
    span k {E F | (d) (F ∈ nabla k Sigma.fst (diagramWeight (fun _ ↦ N + 1) (κ d)))}
  -- Multiplying by a variable of the first column raises `d τ` by one.
  have h_mul (τ : Φ) (a : Fin N) : E (.X (⟨τ, a⟩, 0)) ∈ S / S := by
    refine mapsTo_span (f := .mulLeft ..) ?_
    rintro _ ⟨d, F, hF, rfl⟩
    refine ⟨d + Pi.single τ 1, minor k ![⟨τ, a⟩] * F, ?_, ext (by simp [E, minor])⟩
    -- the minor adds one box in column `τ` of height one, which is `κ (d + Pi.single τ 1)`
    have h_weight : diagramWeight (fun _ ↦ N + 1) (κ (d + Pi.single τ 1)) =
        (∑ i ∈ range 1, Finsupp.single ((![⟨τ, a⟩] 0 : Σ _ : Φ, Fin N).fst, i) 1) +
          diagramWeight (fun _ ↦ N + 1) (κ d) := by
      ext ⟨σ, i⟩
      simp [diagramWeight_apply, κ, Pi.single_apply, sum_add_distrib]
      grind [a.isLt]
    rw [h_weight]
    exact SetLike.mul_mem_graded (minor_mem_nabla (Fin.forall_fin_one.2 rfl)) hF
  -- That multiplier is `∑ b, z γ τ a b * v b` at `γ`, and `v` is independent over `L`.
  have z_eq (γ δ : X) (h : ∀ u ∈ S / S, u δ = u γ) : z δ = z γ := by
    ext τ a b
    -- the multiplier of `h_mul τ a` takes the value `∑ b, z γ τ a b * v b` at `γ`
    have h_sum_L : ∑ b, (⟨_, hL δ τ a b⟩ : L) • v b = ∑ b, (⟨_, hL γ τ a b⟩ : L) • v b := by
      simpa [E, rowSubst, y, Algebra.smul_def] using h _ (h_mul τ a)
    exact Subtype.mk.inj (linearIndependent_iffₛ.mp hv _ _ h_sum_L b)
  -- The product `w` of leading minors does not vanish at `y`. Translating it by `(z γ)⁻¹` and
  -- scaling gives an element of `S` equal to `φ` on the fibre of `z` through `γ`.
  let w : MatrixPoly (Σ _ : Φ, Fin N) k :=
    ∏ τ, tableauPoly (N := N + 1) (k := κ 0 τ) k (Sigma.mk τ) fun h _ ↦ Fin.castLE h.is_le
  have w_ne : w.eval y ≠ 0 := by
    simp [w, y, tableauPoly, prod_eq_zero_iff, BlockTriangular, hv.ne_zero,
      det_of_isLowerTriangular, minor, RingHom.map_det]
  have h_local (γ : X) : ∃ b ∈ S, ∀ δ : X, (∀ u ∈ S / S, u δ = u γ) → φ δ = b δ := by
    refine ⟨E ((φ γ / w.eval y) • rowSubst (fun τ ↦ (z γ τ).1⁻¹) w), subset_span
      ⟨0, _, smul_mem _ _ (rowSubst_mem_nabla _ prod_tableauPoly_mem_nabla), rfl⟩, fun δ h ↦ ?_⟩
    simp [E, z_eq γ δ h, h_factors (z_eq γ δ h), rowSubst_rowSubst, w_ne]
  refine mem_uniformClosure.2 fun ε hε ↦ ?_
  obtain ⟨g, hg, h_near⟩ := stoneWeierstrass_ultrametric S ⟨φ, hφ⟩ h_local ε hε
  refine ⟨g, mapsTo_span (f := coeFnLinearMap k) ?_ hg, (norm_le _ hε.le).mp h_near⟩
  -- Each generator is a matrix coefficient: expand `F` in the family `b` of the basis products of
  -- minors times the power of the determinant that the columns of height `N` contribute.
  rintro _ ⟨d, F, hF, rfl⟩
  let b (i : WeylIndex (Fin N) (κ d)) :=
    nablaBasis k _ (κ d) i * detPow k (fun _ ↦ Fin N) fun τ ↦ κ d τ N
  obtain ⟨β, hβ⟩ : F ∈ (Fintype.linearCombination k b).range :=
    nabla_le_span_nablaBasis_mul_detPow _
      (by simpa [diagramWeight, sum_range_succ, sum_add_distrib] using hF)
  refine ⟨κ d, fun τ ↦ κ d τ N, β, fun i ↦ (b i).eval y,
    fun τ ↦ hasNoSmallRelations_of_rapid_decrease (by simp [κ]) (by grind), funext ?_⟩
  -- Substituting `z γ` acts on the family `b` by the matrix
  -- `weylRep (κ d) (fun τ ↦ κ d τ N) (z γ)`.
  simp [E, b, ← hβ, weylRep, mulVec, dotProduct, mul_sum, Units.smul_def, sum_mul, mul_assoc,
    linearCombination_apply]

end FreeWeightDensity

/-! ## Approximation by forms with weights free at chosen places -/

section WeightCongruence

open _root_.NumberField _root_.NumberField.IsCMField _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Submodule _root_.IsUltrametricDist _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.GRHReadable.RingHom _root_.RingHom

namespace New

variable {E : Type} [Field E] [CMType E]
  {N l : ℕ} [Fact l.Prime] [PadicIso l]
  (κ : Weight E) (w : FinPlace E) (hw : star w ≠ w) (g : GL (Fin N) (LocField w))

attribute [local fun_prop] Continuous.if_const

/-- A linear map that is bounded for the uniform norms and sends `S` into the span of `D` sends
uniform limits from the span of `S` to uniform limits from the span of `D`. -/
lemma map_mem_uniformClosure_of_bound {X Y k : Type} [NormedField k] {S : Set (X → k)}
    {D : Set (Y → k)} (L : (X → k) →ₗ[k] Y → k) {C : ℝ} (hC : 0 < C)
    (h_bound : ∀ (φ : X → k) (δ : ℝ), 0 < δ → (∀ x : X, ‖φ x‖ ≤ δ) → ∀ y : Y, ‖L φ y‖ ≤ C * δ)
    (hS : ∀ φ ∈ S, L φ ∈ span k D) {φ : X → k} (hφ : φ ∈ uniformClosure S) :
    L φ ∈ uniformClosure D := by
  refine mem_uniformClosure.mpr fun ε hε ↦ ?_
  obtain ⟨ψ, hψ, h_near⟩ : ∃ g ∈ span k S, ∀ x : X, ‖φ x - g x‖ ≤ ε / C :=
    mem_uniformClosure.mp hφ (ε / C) (div_pos hε hC)
  refine ⟨L ψ, (map_span_le ..).mpr hS ⟨ψ, hψ, rfl⟩, fun y ↦ ?_⟩
  calc ‖L φ y - L ψ y‖ = ‖L (φ - ψ) y‖ := by simp
    _ ≤ C * (ε / C) := h_bound _ _ (div_pos hε hC) h_near y
    _ = ε := by field

open scoped _root_.Classical in
omit [PadicIso l] in
/-- Splitting the places into `T` and its complement writes `weylRep` as a Kronecker product, up to
a reindexing `σ` of rows and columns; `p` is the pair of the restrictions of the weight `μ` to `T`
and to its complement, and the exponents `η` are split in the same way. -/
lemma exists_weylRep_eq_submatrix_kronecker (T : Set (InfinitePlace E))
    (μ : InfinitePlace E → ℕ → ℕ) {p : ({ x // x ∈ T } → ℕ → ℕ) × ({ x // x ∉ T } → ℕ → ℕ)}
    (hp : Equiv.piEquivPiSubtypeProd (fun τ : InfinitePlace E ↦ τ ∈ T) _ μ = p) :
    ∃ σ : WeylIndex (Fin N) μ ≃ WeylIndex (Fin N) p.1 × WeylIndex (Fin N) p.2,
      ∀ (η : InfinitePlace E → ℤ) (x : InfinitePlace E → GL (Fin N) (PadicAlgCl l)),
      weylRep μ η x =
        (weylRep p.1 (Equiv.piEquivPiSubtypeProd (fun τ : InfinitePlace E ↦ τ ∈ T) _ η).1
          (fun τ : { x // x ∈ T } ↦ x τ) ⊗ₖ
          weylRep p.2 (Equiv.piEquivPiSubtypeProd (fun τ : InfinitePlace E ↦ τ ∈ T) _ η).2
            (fun τ : { x // x ∉ T } ↦ x τ)).submatrix
            σ σ := by
  subst hp
  use Equiv.piEquivPiSubtypeProd (fun τ ↦ τ ∈ T) _
  simp [← ext_iff, weylRep, schur_apply_eq_prod (Φ := Subtype.{1} _), schur_apply_eq_prod (κ := μ),
    ← Fintype.prod_subtype_mul_prod_subtype (fun τ ↦ τ ∈ T), mul_smul_mul_comm]
  tauto

/-- For a character `θ` of `K` that is `1` near `1`, a form `f` of weight `κ` and `c` in
`Gf E (Fin N)`, the function `k ↦ (ιℓ (θ k), ιℓ (θ k⁻¹) • ιℓ ∘ f (c * k))` on `K` is continuous.
It is locally constant, since `f` has an open right stabiliser and `θ` is `1` near `1`. -/
lemma continuous_character_smul_form {K : Subgroup (Gf E (Fin N))} {θ : K →* ℂ}
    (hθ : θ =ᶠ[nhds 1] 1) (f : (stdSpace E (Fin N)).forms κ) (c : Gf E (Fin N)) :
    Continuous fun k : K ↦ (ιℓ (θ k), ιℓ (θ k⁻¹) • ιℓ ∘ f.1 (c * k)) := by
  obtain ⟨hf_open, -⟩ := f.2
  have h_nhds := hθ.and (IsOpen.mem_nhds (.preimage_val hf_open) (by simp))
  exact (isLocallyConstant_of_eventually_mul
    (h_nhds.mono (by simp +contextual [← mul_assoc]))).continuous

/-- The entries of the component over `τ ∈ T` of `padicComponents x` lie in the compositum, over the
places of `T`, of the fields generated over `ℚ_[l]` by the images of `E` under `weightEmbedding`. -/
lemma padicComponents_apply_mem_iSup_adjoin (T : Set (InfinitePlace E)) (x : Gf E (Fin N))
    (τ : T) (i j : Fin N) :
    padicComponents (l := l) x τ i j ∈
      (⨆ τ : T, .adjoin ℚ_[l] (.range (weightEmbedding ιℓ.toRingHom τ.1)) :
        IntermediateField ℚ_[l] (PadicAlgCl l)) := by
  obtain ⟨-, -, h_image, -⟩ :=
    (exists_placeOfEmb_extension (weightEmbedding ιℓ.toRingHom τ.1)).choose_spec
  exact mem_of_le_of_mem (le_iSup _ τ) (h_image _)

end New

end WeightCongruence

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SplitCase
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Attached Galois representations in odd rank: the split case

This file proves that eigenforms on the definite space `New.stdSpace` of odd rank have attached
Galois representations in the split case. Here `E` is a CM field containing a primitive 5040th
root of unity and `ℚ(√−D)`, with `D ≡ 3 mod 4`. The spherical place `u` and the places above `ℓ`
lie over split primes of `ℚ(√−D)`. The proof is an ℓ-adic limit argument. For it, the file
constructs places apart from given places and levels of a given type at a split place.

## Main definitions and results

* `New.GaloisRep.sphericalCompat_of_split`: in odd rank, eigenforms have attached Galois
  representations compatible at a spherical place `u`, when `u` and the places above `ℓ` lie over
  split primes of `ℚ(√−D)`. The eigenvalues of f are ℓ-adic limits of combinations of eigenvalues
  of forms that satisfy the hypotheses of `New.GaloisRep.exists_rep_of_cuspidal_type`. The limit of
  the traces of their representations is the trace of a representation attached to f
  (`New.GaloisRep.Attached`), and the local properties at `u` pass to the limit.
* `New.GaloisRep.exists_isTypeLevel`: Let `v` and `x` be split places with `v` apart from `x` and
  its conjugate, `H` an open subgroup, and `ϑ` a character of the matrices `≡ 1` modulo `v` that is
  trivial on those `≡ 1` modulo `v ^ 2`. Then there is a level of type `ϑ` at `v` that lies in `H`
  away from `v` and `x`.

Notions from other files:
* `New.IsEigenform`: f ≠ 0, and almost all places w of prime norm are split and f has the Hecke
  polynomial P w at w.
* `New.GaloisRep.Attached` P r i: r is continuous with non-degenerate trace form, i (by default the
  identity) is an open map to Gal(Ω/E), and at most Frobenius elements the characteristic
  polynomials of r are ℓ-adically close to those given by P.
* `New.InducesPlacePair` w τ: the place of E that the ℓ-adic embedding belonging to the infinite
  place τ induces is w or its conjugate.
* `New.GaloisRep.IsSplitPrimeToDisc` u: the place u of ℚ(√−D) contains some (1 + √−D)/2 − b
  (b an integer) that is coprime to its conjugate; in particular u is split.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` for sources.
-/

section OddRank

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.Metric _root_.GRHReadable.Nat _root_.Nat _root_.Filter.Nat _root_.Finset.Nat _root_.GRHReadable.New.Gf

/-- If `ιℓ` takes the values of a nonzero `f` into a field `L`, it does so with the coefficient
`a - 1` of a Hecke polynomial `Q` of `f`: the eigenvalues are sums of values divided by a
nonzero value. -/
lemma New.HasHeckePolyAt.coeff_pred_mem {ℓ : ℕ} {E : Type} {a : ℕ} {M : Type} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] {f : Gf E (Fin a) → M → ℂ} {w : FinPlace E} {hw : star w ≠ w}
    {Q : ℂ[X]} (h_hecke : HasHeckePolyAt f w hw Q) {L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)}
    (hL : ∀ (g : Gf E (Fin a)) (i : M), ιℓ (f g i) ∈ L) {g₀ : Gf E (Fin a)} {i₀ : M}
    (hf₀ : f g₀ i₀ ≠ 0) :
    ιℓ (Q.coeff (a - 1)) ∈ L := by
  obtain ⟨f_sph, c, rfl, hc⟩ := h_hecke
  have c_mem (j : ℕ) : ιℓ (c j) ∈ L := by
    have h_value : c j * f g₀ i₀ =
        heckeSplit (rightRegular ℂ (Gf E (Fin a)) (M → ℂ)) hw j f g₀ i₀ := by simp [hc j]
    rw [eq_div_of_mul_eq hf₀ h_value, map_div₀]
    refine div_mem ?_ (hL g₀ i₀)
    simp [heckeSplit, heckeGL_eq_sum ((mem_sphericalAt_iff hw).mp f_sph), sum_mem, hL]
  -- The coefficient is an integer multiple of an eigenvalue.
  rw [coeff_heckePoly, map_mul]
  exact mul_mem (by simp [-Int.cast_mul]) (c_mem _)

/-- Let the continuous `r i` have characteristic polynomials `Q i` at most Frobenius elements. Let
the monoid `N` of an approximation (`New.IsApproximatingMonoid`: on it the first component is the
uniform limit of the combinations, with coefficients `t`, of the others) contain the pairs formed
by the coefficients of `P` and of the `Q i`, with the sign changed. If `P` is monic of degree `a`
and these coefficients of `P` in degree `a - 1` lie in a complete set, some `R` is attached to `P`,
and the pairs of the traces of `R` and of the `r i` lie in `N`. -/
lemma New.GaloisRep.exists_attached_of_isApproximatingMonoid {ℓ : ℕ} {E : Type} {a : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [NeZero a] {s : Set.Ioi (0 : ℝ) → ℕ}
    {t : (η : Set.Ioi 0) → Fin (s η) → PadicAlgCl ℓ}
    {N : Submonoid (PadicAlgCl ℓ × ((η : Set.Ioi 0) × Fin (s η) → PadicAlgCl ℓ))}
    (apx : IsApproximatingMonoid s t N)
    {r : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → GalRep ℓ E (Fin a)}
    {Q : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → FinPlace E → ℂ[X]}
    (r_cont : ∀ i : (η : Set.Ioi 0) × Fin (s η), Continuous (r i))
    (r_frob : ∀ i : (η : Set.Ioi 0) × Fin (s η), ∀ᶠ p : FrobeniusDatum E in mostFrobenii E,
      (r i p.frob).val.charpoly = (Q i p.place).map ιℓ)
    {L : Set (PadicAlgCl ℓ)} (hL : IsComplete L) (d : FrobeniusDatum E → ℕ → N)
    {P : FinPlace E → ℂ[X]}
    (hd : ∀ᶠ p : FrobeniusDatum E in mostFrobenii E,
      (P p.place).IsMonicOfDegree a ∧
      -ιℓ ((P p.place).coeff (a - 1)) ∈ L ∧
      ∀ j : ℕ,
        (d p j).val =
          (-ιℓ ((P p.place).coeff j), fun i : (η : Set.Ioi 0) × Fin (s η) ↦
            -ιℓ ((Q i p.place).coeff j))) :
    ∃ R : GalRep ℓ E (Fin a),
      Attached P R ∧
      ∀ g : Gal(Ω/E),
        ((R g).val.trace, fun i : (η : Set.Ioi 0) × Fin (s η) ↦ (r i g).val.trace) ∈ N := by
  -- The trace of a matrix is minus the coefficient `a - 1` of its characteristic polynomial.
  have trace_eq (i : (η : Set.Ioi 0) × Fin (s η)) : ∀ᶠ p : FrobeniusDatum E in mostFrobenii E,
      (r i p.frob).val.trace = (d p (a - 1)).val.snd i := by
    filter_upwards [r_frob i, hd] with p h_char ⟨_, _, h_pair⟩
    simp [trace_eq_neg_charpoly_coeff, h_char, h_pair]
  have fst_mem : ∀ᶠ p : FrobeniusDatum E in mostFrobenii E, (d p (a - 1)).val.fst ∈ L :=
    hd.mono fun p ⟨_, h_mem, h_pair⟩ ↦ by rwa [h_pair]
  have trace_tendsto (g : Gal(Ω/E)) (i : (η : Set.Ioi 0) × Fin (s η)) :
      (mostFrobeniiAt E g).Tendsto (fun p : FrobeniusDatum E ↦ (d p (a - 1)).val.snd i)
        (nhds (r i g).val.trace) :=
    (tendsto_mostFrobeniiAt fun g ↦ (r i g).val.trace).congr' (mem_inf_of_left (trace_eq i))
  obtain ⟨R, R_cont, R_nondeg, R_mem⟩ :=
    exists_continuous_isTraceNondeg_of_tendsto_trace apx
      (fun g ↦ (mostFrobeniiAt E g).map fun p ↦ d p (a - 1)) hL
      (fun _ ↦ mem_inf_of_left fst_mem) r_cont fun g i ↦ tendsto_map' (trace_tendsto g i)
  let tr (g : Gal(Ω/E)) : N := ⟨_, R_mem g⟩
  -- By Newton's identities the coefficient `i` of a characteristic polynomial is a polynomial in
  -- the traces of the powers. Add `d p i`: for each `r i` the sum is `0` at most Frobenius
  -- elements, and for `R` and `P` it is the difference to bound.
  refine ⟨R, ⟨R_cont, R_nondeg, .id, fun η hη ↦ ?_⟩, R_mem⟩
  let B (i : ℕ) : MvPolynomial ℕ (PadicAlgCl ℓ) :=
    .C ((-1) ^ (a - i) / (a - i)!) * newtonPoly (a - i) 1
  have tends (i : ℕ) : TendstoUniformly
      (fun (ε : Set.Ioi (0 : ℝ)) (p : FrobeniusDatum E) ↦
        ∑ j : Fin (s ε), t ε j * (B i).eval (fun m : ℕ ↦ (r ⟨ε, j⟩ (p.frob ^ m)).val.trace) +
          ∑ j : Fin (s ε), t ε j * (d p i).val.snd ⟨ε, j⟩)
      (fun p : FrobeniusDatum E ↦
        (B i).eval (fun m : ℕ ↦ (R (p.frob ^ m)).val.trace) + (d p i).val.fst) atBot :=
    (apx.tendstoUniformly_eval (B i) fun (p : FrobeniusDatum E) m ↦ tr (p.frob ^ m)).add
      (apx.tendstoUniformly.comp fun p ↦ d p i)
  obtain ⟨ε, close⟩ :=
    ((Iic a).eventually_all.mpr fun i _ ↦ tendstoUniformly_iff.mp (tends i) η hη).exists
  filter_upwards [eventually_all.mpr fun i ↦ r_frob ⟨ε, i⟩, hd] with p h_char ⟨h_monic, _, h_pair⟩
  refine forall_eq.mpr fun i ↦ ?_
  obtain hi | hi := le_or_gt i a
  · -- Newton's identities give the coefficient `i` from the traces of the powers.
    have eval_B (G : GalRep ℓ E (Fin a)) :
        (B i).eval (fun m : ℕ ↦ ((G p.frob).val ^ m).trace) = (G p.frob).val.charpoly.coeff i := by
      simp [B, hi, eval_newtonPoly, trace_pow_eq_sum_roots, charpoly_monic,
        coeff_eq_esymm_roots_of_splits, IsAlgClosed.splits, ← mul_assoc]
    simpa [eval_B, h_char, h_pair, sub_eq_add_neg] using (close i (mem_Iic.2 hi) p).le
  · simp [hi, hη.le, coeff_eq_zero_of_natDegree_lt, h_monic.natDegree_eq]

/-- The `ℓ`-adic model `padicModel κ κ 1 f` of a nonzero `f` (from weight `κ` to itself, with matrix
`1`; applying `weylRep κ` at the `ℓ`-adic components of `g` to it gives back `ιℓ ∘ f g`) is
nonzero. -/
lemma New.padicModel_one_ne_zero {ℓ : ℕ} {E : Type} {a : ℕ} [ThePrime ℓ] [PadicIso ℓ] [Field E]
    [CMType E] {κ : Weight E} {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ} (hf : f ≠ 0) :
    padicModel (l := ℓ) κ κ 1 f ≠ 0 := by
  intro h_zero
  refine hf (funext fun g ↦ funext fun i ↦ ?_)
  -- Applying the weight representation at `padicComponents g` to the model gives back `ιℓ (f g i)`.
  have h_apply :
      (weylRep κ.1 κ.2 (padicComponents g) *ᵥ
        fun j : WeylIndex (Fin a) κ.1 ↦ padicModel (l := ℓ) κ κ 1 f ⟨g, j⟩) i = ιℓ (f g i) := by
    simp [padicModel, ← map_mul]
  simpa [h_zero, ← Pi.zero_def] using h_apply.symm

/-- Let `v` be a split place, `V` an open subgroup, and `ϑ` a character of the matrices `≡ 1`
modulo `v` that is trivial on those `≡ 1` modulo `v ^ 2`. There are a level `K` and a character
`χ` of `K`, trivial near `1`, such that an integral point that is `1` at `v` lies in `K` exactly
when it lies in `V`, and is then killed by `χ`, while the matrices `≡ 1` modulo `v`, placed at `v`,
lie in `K` and `χ` is `ϑ` on them. -/
lemma New.GaloisRep.exists_isLevel_of_localCongruence_hom {E : Type} {a : ℕ} [Field E] [CMType E]
    {v : FinPlace E} (v_split : v.IsSplit) (V : OpenSubgroup (Gf E (Fin a)))
    {ϑ : localCongruence (Fin a) v 0 →* ℂ}
    (ϑ_one : ∀ k : localCongruence (Fin a) v 0, k.val ∈ localCongruence (Fin a) v 1 → ϑ k = 1) :
    ∃ (K : Subgroup (Gf E (Fin a))) (χ : K →* ℂ),
      IsLevel K ∧
      χ =ᶠ[nhds 1] 1 ∧
      (∀ k ∈ stdLevel E (Fin a), atPlace v k = 1 → (k ∈ K ↔ k ∈ V)) ∧
      (∀ k : K, atPlace v k.val = 1 → χ k = 1) ∧
      ∀ j : localCongruence (Fin a) v 0, ∃ k : K,
        k.val = ofSplitPlace v_split j.val ∧ χ k = ϑ j := by
  -- `K`: the integral points that are `≡ 1` modulo `v` and whose part off `v` lies in `V`;
  -- `χ` is `ϑ` read at `v`
  let K : OpenSubgroup (Gf E (Fin a)) :=
    .comap (atPlace v) (continuous_atPlace v)
        ⟨localCongruence (Fin a) v 0, isOpen_localCongruence⟩ ⊓
      offPartComap v_split V ⊓ ⟨stdLevel E (Fin a), isOpen_stdLevel⟩
  have mem_K (k : Gf E (Fin a)) : k ∈ K.1 ↔ atPlace v k ∈ localCongruence (Fin a) v 0 ∧
      k * (ofSplitPlace v_split (atPlace v k))⁻¹ ∈ V ∧ k ∈ stdLevel E (Fin a) := by
    simp [K, offPartComap, and_assoc]
  let χ : K.1 →* ℂ :=
    ϑ.comp (.mk' (fun k ↦ ⟨atPlace v k, ((mem_K k).1 k.2).left⟩) (by simp))
  have χ_near : χ =ᶠ[nhds 1] 1 :=
    .mono (isOpen_localCongruence.preimage_of_continuous.mem_nhds (by simp)) fun _ ↦ ϑ_one _
  have K_off (k : Gf E (Fin a)) (k_int : k ∈ stdLevel E (Fin a)) (k_v : atPlace v k = 1) :
      k ∈ K.1 ↔ k ∈ V := by simp [mem_K, k_v, k_int]
  have χ_off (k : K.1) (k_v : atPlace v k.val = 1) : χ k = 1 := by simp [χ, k_v, ϑ_one]
  have j_mem (j : localCongruence (Fin a) v 0) : ofSplitPlace v_split j.val ∈ K.1 := by
    have j_int : j.val ∈ localIntGL (Fin a) v := j.prop.1
    simpa [mem_K] using j_int
  exact ⟨K.1, χ, ⟨inf_le_right, K.2⟩, χ_near, K_off, χ_off,
    fun j ↦ ⟨⟨_, j_mem j⟩, rfl, by simp [χ]⟩⟩

/-- Let `x` be a split place and `H` an open subgroup. There is a finite set `S` of places such that
the integral points trivial at `S` have their part off `x` (the point times the inverse of its
component at `x`, placed at `x`) in `H`. It avoids `x` and its conjugate, and also `w` and its
conjugate when `w` is apart from them and `H` contains `maxCompactAt _ w`. -/
lemma New.GaloisRep.exists_inf_trivialOn_le_offPartComap {E : Type} {a : ℕ} [Field E]
    [CMType E] {x : FinPlace E} (x_split : x.IsSplit) (H : OpenSubgroup (Gf E (Fin a))) :
    ∃ S : Finset (FinPlace E),
      x ∉ S ∧
      star x ∉ S ∧
      (∀ w : FinPlace E, x ≠ w → star x ≠ w → maxCompactAt (Fin a) w ≤ H.1 → w ∉ S ∧ star w ∉ S) ∧
      stdLevel E (Fin a) ⊓ trivialOn (Fin a) S ≤ (offPartComap x_split H).1 := by
  obtain ⟨S, S_min, S_level⟩ : ∃ S : Finset (FinPlace E),
      (∀ w : FinPlace E, maxCompactAt (Fin a) w ≤ (offPartComap x_split H).1 → w ∉ S ∧ star w ∉ S) ∧
      stdLevel E (Fin a) ⊓ trivialOn (Fin a) S ≤ (offPartComap x_split H).1 :=
    exists_inf_trivialOn_le (offPartComap x_split H).2
  -- A point supported at `x` and its conjugate has trivial part off `x`.
  have x_le : maxCompactAt (Fin a) x ≤ (offPartComap x_split H).1 :=
    inf_le_of_right_le (by simp [LE.le, ← range_ofSplitPlace x_split, offPartComap])
  obtain ⟨x_off, star_off⟩ := S_min x x_le
  refine ⟨S, x_off, star_off, fun w x_ne star_ne le_H ↦ S_min w fun g hg ↦ ?_, S_level⟩
  -- A point supported at `w` and its conjugate is `1` at `x`, so it is its own part off `x`.
  have g_x : atPlace x g = 1 := by simp [mem_supportedOn.1 hg.2 x, x_ne, star_ne]
  simpa [g_x, offPartComap] using le_H hg

/-- The level `K` with its character `χ` has the type `ϑ` at the split place `v`, lies in `H` away
from `v` and `x`, and is spherical off the finite set `U`, which contains `v` and avoids `x`. -/
structure New.GaloisRep.IsTypeLevel {E : Type} {a : ℕ} [Field E] [CMType E]
    {v : FinPlace E} (v_split : v.IsSplit) (ϑ : localCongruence (Fin a) v 0 →* ℂ) (x : FinPlace E)
    (H : Subgroup (Gf E (Fin a))) (K : Subgroup (Gf E (Fin a))) (χ : K →* ℂ)
    (U : Finset (FinPlace E)) : Prop where
  /-- The subgroup `K` is open and consists of integral points. -/
  isLevel : IsLevel K
  /-- The character `χ` is trivial near `1`. -/
  eventuallyEq_one : χ =ᶠ[nhds 1] 1
  /-- The matrices `≡ 1` modulo `v`, placed at `v`, lie in `K`, and `χ` is `ϑ` on them. -/
  exists_eq_ofSplitPlace (j : localCongruence (Fin a) v 0) :
    ∃ k : K, k.val = ofSplitPlace v_split j.val ∧ χ k = ϑ j
  /-- An element of `K` that is `1` at `v` and at `x` lies in `H` and is killed by `χ`. -/
  mem_of_atPlace_eq_one (k : K) (k_v : atPlace v k.val = 1) (k_x : atPlace x k.val = 1) :
    k.val ∈ H ∧ χ k = 1
  /-- The integral points trivial at `U` lie in `K` and are killed by `χ`. -/
  exists_mem_of_trivialOn (k : Gf E (Fin a)) (hk : k ∈ stdLevel E (Fin a) ⊓ trivialOn (Fin a) U) :
    ∃ k_mem : k ∈ K, χ ⟨k, k_mem⟩ = 1
  /-- The place `v` is in `U`. -/
  mem : v ∈ U
  /-- The place `x` is not in `U`. -/
  notMem : x ∉ U
  /-- The conjugate of `x` is not in `U`. -/
  star_notMem : star x ∉ U
  /-- A place `w` apart from `v`, `x` and their conjugates, at which `H` contains the integral
  points, is off `U` with its conjugate. -/
  notMem_of_maxCompactAt_le (w : FinPlace E) (v_ne : v ≠ w) (star_v_ne : star v ≠ w)
    (x_ne : x ≠ w) (star_x_ne : star x ≠ w) (le_H : maxCompactAt (Fin a) w ≤ H) :
    w ∉ U ∧ star w ∉ U

/-- Let `v` and `x` be split places with `v` apart from `x` and its conjugate, `H` an open subgroup,
and `ϑ` a character of the matrices `≡ 1` modulo `v` that is trivial on those `≡ 1` modulo `v ^ 2`.
Then there is a level of type `ϑ` at `v` that lies in `H` away from `v` and `x`. -/
lemma New.GaloisRep.exists_isTypeLevel {E : Type} {a : ℕ} [Field E] [CMType E]
    {v x : FinPlace E} (v_split : v.IsSplit) (x_split : x.IsSplit) (x_ne : x ≠ v)
    (star_x_ne : star x ≠ v) (H : OpenSubgroup (Gf E (Fin a)))
    {ϑ : localCongruence (Fin a) v 0 →* ℂ}
    (ϑ_one : ∀ k : localCongruence (Fin a) v 0, k.val ∈ localCongruence (Fin a) v 1 → ϑ k = 1) :
    ∃ (K : Subgroup (Gf E (Fin a))) (χ : K →* ℂ) (U : Finset (FinPlace E)),
      IsTypeLevel v_split ϑ x H.1 K χ U := by
  classical
  -- Off `v` the level is the group of integral points whose part off `x` lies in `H`.
  obtain ⟨S, x_off, star_x_off, S_min, S_level⟩ := exists_inf_trivialOn_le_offPartComap x_split H
  obtain ⟨K, χ, K_level, χ_near, K_off, χ_off, K_at⟩ :=
    exists_isLevel_of_localCongruence_hom v_split (offPartComap x_split H) ϑ_one
  refine ⟨K, χ, insert v S, K_level, χ_near, K_at, fun k k_v k_x ↦ ⟨?_, χ_off k k_v⟩, ?_,
    mem_insert_self v S, by simp [x_off, x_ne], by simp [star_x_off, star_x_ne], ?_⟩
  · have k_mem : k.val ∈ offPartComap x_split H := (K_off k (K_level.le k.prop) k_v).1 k.prop
    simpa [k_x, offPartComap] using k_mem
  · rintro k ⟨k_int, k_off⟩
    obtain ⟨k_v, k_S⟩ : atPlace v k = 1 ∧ ∀ w ∈ S, atPlace w k = 1 := by simpa using k_off
    have k_mem : k ∈ K := (K_off k k_int k_v).2 (S_level ⟨k_int, mem_trivialOn.2 k_S⟩)
    exact ⟨k_mem, χ_off ⟨k, k_mem⟩ k_v⟩
  · intro w v_ne star_v_ne x_ne_w star_x_ne_w le_H
    obtain ⟨w_off, star_w_off⟩ := S_min w x_ne_w star_x_ne_w le_H
    have star_w_ne : star w ≠ v := fun h ↦ star_v_ne (star_eq_iff_star_eq.mp h)
    exact ⟨by simp [w_off, v_ne.symm], by simp [star_w_off, star_w_ne]⟩

end OddRank
end GRHReadable
end


