-- Prove2me | Definitions.hex_ca.hex_57.Def_GRHReadableT177
-- name    : GRHReadableT177
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:55:06.766063+00:00
-- url     : https://prove2.me/theorems/ca576565-5aa9-5fee-884d-c9fc6f20ef60
-- title:
--   Definitions bundle GRHReadableT177 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 38 declarations of that development: 7 definitions, 1 inductive type or structure and 30 theorems. The definitions and types are `GRHReadable.New.Data.IsAuxiliaryForm`, `GRHReadable.New.Data.compositeLift`, `GRHReadable.New.Data.restrictToYOfEq`, `GRHReadable.New.Data.restrictedChain`, `GRHReadable.New.Rows.firstFactor`, `GRHReadable.New.Rows.firstFactorScale`, `GRHReadable.New.Rows.glue`, `GRHReadable.New.Rows.glueLattice`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `New.Derivatives.Vacuum.JetIntegrality`, `New.Determinant.Twist.LongForms`, `New.OneLift.ComparisonOperator.FirstFactors`, `New.OneLift.ComparisonOperator.GluingMaps`, `New.OneLift.ComparisonOperator.ThreeExchanges`, `New.UpperBound.Divisibility.ChainDatumExpansion`, `New.UpperBound.Divisibility.LocalDivisibility`, `New.UpperBound.Divisibility.ValuationAtNonSplitPrimes`, `New.UpperBound.Kernels.DefiniteKernelSize`, `New.UpperBound.Kernels.ThetaLiftGauge`, `New.UpperBound.Objects.Columns`, `New.UpperBound.Objects.LiftChains`.
--
--   **Imports.** It imports the bundles `GRHReadableT168`, `GRHReadableT169` and `GRHReadableT170` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT186`, `GRHReadableT187`, `GRHReadableT188`, `GRHReadableT200`, `GRHReadableT201`, `GRHReadableT203`, `GRHReadableT204`, `GRHReadableT205`, `GRHReadableT206`, `GRHReadableT207`, `GRHReadableT208`, `GRHReadableT209`, `GRHReadableT210`, `GRHReadableT211`, `GRHReadableT212`, `GRHReadableT213`, `GRHReadableT214`, `GRHReadableT215`, `GRHReadableT216`, `GRHReadableT217`, `GRHReadableT218`, `GRHReadableT219`, `GRHReadableT220`, `GRHReadableT221`, `GRHReadableT222`, `GRHReadableT223`, `GRHReadableT224` and `GRHReadableT225`; the statements `GRHReadable.New.Data.exists_span_isAuxiliaryForm_eq_top` and `GRHReadable.New.Data.weylNormSq_compositeLift_le`; the proofs of `GRHReadable.New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio`, `GRHReadable.New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div`, `GRHReadable.New.Data.exists_span_isAuxiliaryForm_eq_top`, `GRHReadable.New.Data.heightLe_chainDeterminant_one_div`, `GRHReadable.New.Data.integral_forms_long`, `GRHReadable.New.Data.mul_completion_cost_le`, `GRHReadable.New.Data.range_goodLift_le_range_inf_ker`, `GRHReadable.New.Data.weylNormSq_compositeLift_le`, `GRHReadable.New.Rows.hyperplaneSum_apply_eq_zero`, `GRHReadable.New.eventually_exists_data_scales` and `mathlib_riemannHypothesis`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8a.hex_99.Def_GRHReadableT168
import Definitions.hex_b4.hex_4e.Def_GRHReadableT169
import Definitions.hex_91.hex_dd.Def_GRHReadableT170

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.JetIntegrality
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasLogBound_add _root_.GRHReadable.New.Data.hasLogBound_deltaE _root_.GRHReadable.New.Data.hasLogBound_f _root_.GRHReadable.New.Data.hasLogBound_mul _root_.GRHReadable.New.Data.hasLogBound_natCast _root_.GRHReadable.New.Data.hasLogBound_rootDisc _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeMFoldTwistTwist _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealAHAddLogBLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHReadable.New.Data.instHasLogBoundCastRealCeilIteEqBoolTrueOfHasLogUpperHAddAbsOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealHAddNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHMulNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHPowNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundCastRealLevelPrimeHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHMulIteEqBoolTrueOfNatLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealNMHAddHMulOfScientificTrueLogXIteEqBoolOfNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealNatBLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealOffWeightHAddHSubLogBLogX₁LogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTowerDegTowerExpHAddHMulOfNatLogXIteEqBoolTrueHDivLogLogB _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundExp _root_.GRHReadable.New.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatOfNatTowerExp _root_.GRHReadable.New.Data.instHasLogBoundLogBLog _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundLogX₁Log _root_.GRHReadable.New.Data.instHasLogBoundOfNatReal _root_.GRHReadable.New.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundPiIteRealEqBoolTrueOfNat _root_.GRHReadable.New.Data.instHasLogBoundSqrtHDivRealOfNat _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHReadable.New.Data.instHasLogUpperAbsReal _root_.GRHReadable.New.Data.instHasLogUpperCastRealCardΦOfF _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperCastRealLiftWeightOfNatNatHAddLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealTowerExpLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperConstantBoundLogLogB _root_.GRHReadable.New.Data.instHasLogUpperHSubRealHAddMaxOfNat _root_.GRHReadable.New.Data.instHasLogUpperInvRealNegOfHasLogLower _root_.GRHReadable.New.Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX _root_.GRHReadable.New.Data.instHasLogUpperLogHAddRealMaxOfNatLogBHSubNegHMul _root_.GRHReadable.New.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHReadable.New.Data.instHasLogUpperLogHPowRealNatOfHMulCast _root_.GRHReadable.New.Data.instHasLogUpperSumRealHAddOfCastCard _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.instOneMFoldTwist _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.k_pos _root_.GRHReadable.New.Data.piMBar_ne_zero _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integrality of jets of theta products and stability of standard data

This file proves two facts. Let `μ_i` be linear forms that are `d` times integral forms, and let `y`
be the parameter described below. Then the derivatives at `0` of a product of series `θ(μ_i z)`,
times an integral series in the `y(μ_i z)`, are integral.
Standard data of level `δ` are stable under the Heisenberg operators of finite points that `δ`
makes integral above `p`, and under the Weil operators of finite points that are integral above
`p`. An element of `ℂ_[p]` is integral if its norm is at most `1`.

* `New.jet`: the pairing `(Q(∂) F)(0)` of a polynomial `Q` with a power series `F`.
* `New.taylorVia ιₚ C.θ`: the Taylor series at `0` of the function `θ` of the CM lattice `C`, with
  coefficients sent to `ℂ_[p]` by `ιₚ`; and `New.linearSeries c`, the linear form `∑ c_x z_x`.
* `New.CMLattice.multiSeriesRing`: the integral power series in the `y(μ_i z)`, where the parameter
  `y` is the Taylor series of `C.translatedY`.
* `New.Parameters.integralAfter δ S`: the finite adelic vectors `x` with `δ x` integral at the
  places in `S`.
* `New.Parameters.standardData V δ`: the module over `New.embValRing` spanned by the translates of
  the integral vacuum by the points that `δ` makes integral above `p`.

## Main definitions and results

* `New.CMLattice.jetRing`: the ring generated by the integral series in the `y(μ_i z)` and by the
  `θ(μ_i z)` and `(-log θ)'(μ_i z)`.
* `New.Parameters.finHeisenbergOp_mem_standardData`: standard data of level `δ` are stable under the
  Heisenberg operators of finite points that `δ` makes integral above `p`.
* `New.Parameters.omega_mem_standardData`: they are stable under the Weil operators of finite
  points integral above `p`.
-/

/-!
## Integrality of the derivatives of products of copies of `θ`

The series of `New.CMLattice.norm_jet_thetaProd_pow_mul_le_one` lies in the ring
`New.CMLattice.jetRing`.
-/

/-! ## Stability of standard data -/

namespace New.Parameters

open _root_.GRHReadable.Finset _root_.Finset _root_.Complex _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.Submodule _root_.NumberField

variable {P : Parameters} {s : ℕ} {n : Type} {δ : 𝓞 P.K}

variable [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} {p : ℕ} [Fact p.Prime]
  [PadicPlace p] {f : 𝒮 V}

/-- The standard data `standardData V δ` are the span of the translates of the integral vacuum by
the points that `δ` makes integral above `p`. The integral vacuum is the vacuum of `𝒮 V` times
`vacuumScale ^ card n`. These data are stable under the Heisenberg operator `V.finHeisenbergOp x` of
a finite adelic vector `x` such that `δ x` is integral at the places above `p`. -/
lemma finHeisenbergOp_mem_standardData {x : n → 𝔸f (P.E s)}
    (hx : x ∈ integralAfter δ fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal)
    (hf : f ∈ standardData V δ) : V.finHeisenbergOp x f ∈ standardData V δ := by
  induction hf using span_induction with
  | mem _ h_gen =>
    -- The operators of `x` and `y` compose to that of `x + y` up to a root of unity.
    obtain ⟨y, hy, rfl⟩ := h_gen
    rw [finHeisenbergOp_finHeisenbergOp]
    exact smul_mem_standardData_of_norm_le_one (norm_map_selfDualAddChar ιₚ _).le
      (finHeisenbergOp_intVacuum_mem_standardData (add_mem hx hy))
  | zero => simp
  | add f f' _ _ hf hf' => simpa using add_mem hf hf'
  | smul c f _ hf => simpa using smul_mem _ c hf

/-- Standard data of level `δ` are stable under the Weil operator `ω(1, g)` of a finite unitary
point `g` in `integralAbove n p`. -/
lemma omega_mem_standardData {g : Gf (P.E s) n} (hg : g ∈ integralAbove n p)
    (hf : f ∈ standardData V δ) : V.ω (1, g) f ∈ standardData V δ := by
  induction hf using span_induction with
  | mem _ h_gen =>
    obtain ⟨x, hx, rfl⟩ := h_gen
    -- The image is a multiple of the translate by `g x` of a sum of translates of the vacuum by the
    -- `g y`, with `y` integral. The factor is a unit, as `g⁻¹` is integral above `p` too.
    have h_unit : ‖ιₚ (finMultiplier g⁻¹)⁻¹‖ = 1 := by
      simp [norm_finMultiplier_eq_one (inv_mem hg)]
    rw [omega_finHeisenbergOp_intVacuum]
    refine smul_mem_standardData_of_norm_le_one h_unit.le
      (finHeisenbergOp_mem_standardData (mulVec_mem_integralAfter hg hx) ?_)
    exact finsum_induction (· ∈ standardData V δ) (zero_mem _) (fun _ _ ↦ add_mem) fun y ↦
      finHeisenbergOp_intVacuum_mem_standardData
        (mulVec_mem_integralAfter hg (integralAfter.stdLattice_le y.out.property))
  | zero => simp
  | add f f' _ _ hf hf' => simpa using add_mem hf hf'
  | smul c f _ hf => simpa using smul_mem _ c hf

end New.Parameters
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.LiftChains
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Chains of theta lifts, jointly invariant combinations, and free levels

This file treats chains of theta lifts and their jointly invariant combinations for a general
tower of finite adelic unitary groups joined by theta kernels. It shows that, in bounded rank, the
levels that reduce to `1` at the chosen places are free, that is, that they have trivial
stabilisers `New.classAut`. The chosen places of `E = D.E` are the prime divisors of
`New.Data.piM`; `D.f` is the number of infinite places of `E`. For every integral level in bounded
rank, the orders of the stabilisers divide `New.Data.chosenGroupOrder`.

## Main definitions and results

* `New.chain`: the composite of the first `j` lifts. It is equivariant (`New.chain_equivariant`),
  and its values are linear in the pure tensor of the data
  (`New.exists_linearMap_chain_eq_apply_pure`).
* `New.IsJointlyInvariant.sum_chain_mem_nsmul`: at free levels, a jointly invariant combination of
  chains is a sum with one term for each tuple of double cosets, with no denominators.
* `New.Data.principalLevel_le_chosenLevel`, `New.Data.classAut_eq_bot_of_le_chosenLevel`: in bounded
  rank, levels that reduce to `1` at the chosen places are free.
* `New.Data.card_classAut_dvd_chosenGroupOrder`: in rank at most `2 * D.n D.m` and for every
  integral level the stabilisers have order dividing `chosenGroupOrder`.

Notions from other files:
* `New.TensorChain`: The complex tensor product S_{j−1} ⊗ ⋯ ⊗ S_0, equal to ℂ for j = 0.
* `New.classAut`: `classAut Γ K g` is Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK; here
  Γ = `stdRatPoints` is the rational unitary group of the standard definite space `New.stdSpace`,
  inside the finite adelic group.
* `New.Data.n`: The rank 𝗇_j = k + j(t + 1) of X_j.
-/

noncomputable section

/-!
## Chains of theta lifts and jointly invariant combinations

A tower of finite adelic unitary groups `Gf E (n j)` is joined by theta kernels `k j`
(`New.Kernel`). Each kernel lifts forms on `Gf E (n j)` to forms on `Gf E (n (j + 1))`
(`New.Kernel.lift`). The forms of stage `j` take values in the Weyl module
`WeylIndex (n j) κ → ℂ` of weight `(κ, e j)`. The kernel `k j` has a space of data `S j`, an action
`ω` of the pair of groups on `S j`, and a map `jetMap` that sends a datum to a linear map from the
Weyl module of stage `j` to that of stage `j + 1`.

For a set `A`, `n • A` is the set of sums of `n` elements of `A`.
-/

/-!
## Chosen places, the chosen group order and free levels

These are facts on the places of `E` that the data single out: the places above the level prime
`D.N`, and the chosen places, with `D.ChosenPlace i` the chosen places above the prime
p_i = `D.levelPrime i`. The map `D.chosenPlace` sends a pair `(i, w)` to the place `w`.

* `New.Data.chosenGroupOrder`: the order of the product of the groups `GL (r t)` over the residue
  fields at the chosen places.
* `New.Data.card_pi_GL_chosenPlace`, `New.Data.log_chosenGroupOrder_le`: the order of such a product
  in terms of the primes p_i, and the bound `log chosenGroupOrder ≤ D.x ^ 32`.
-/

namespace New.Data

open _root_.GRHReadable.New.Parameters _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.Embedding _root_.Function.Embedding

variable {P : Parameters} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-! ### Places above the level and chosen places -/

/-! ### The principal level and the orders of stabilisers -/

variable {K : Subgroup (Gf D.E n)}

/-- For the standard definite hermitian space on an index set `n` with at most `2 * D.n D.m`
elements, a subgroup K of the stabiliser of the standard lattice and any finite adelic g, the
stabiliser of gK in the rational unitary group has order dividing `New.Data.chosenGroupOrder`.

A consequence of a unitary variant of Minkowski's lemma on integral matrices of finite order. -/
lemma card_classAut_dvd_chosenGroupOrder (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hK : K ≤ stdLevel D.E n) (g : Gf D.E n) :
    Nat.card (classAut stdRatPoints K g) ∣ D.chosenGroupOrder := by
  -- Conjugate by `g⁻¹` into `K ≤ stdLevel`, then reduce at the chosen places.
  let conj : Gf D.E n →* Gf D.E n := (MulAut.conj g⁻¹).toMonoidHom
  have h_le : classAut stdRatPoints K g ≤ (stdLevel D.E n).comap conj :=
    inf_le_right.trans (comap_mono hK)
  let red : classAut stdRatPoints K g →*
      ∀ x : (i : Fin 2) × D.ChosenPlace i, GL n (ResField (D.chosenPlace x)) :=
    (stdLevel.reduceFamily D.chosenPlace).comp
      ((conj.subgroupComap (stdLevel D.E n)).comp (inclusion h_le))
  -- The kernel lies in the stabiliser for `D.chosenLevel`, which is trivial.
  have h_inj : Injective red := (injective_iff_map_eq_one red).2 fun ⟨γ, hγ_rat, hγ_K⟩ h_red ↦ by
    have h_mem : γ ∈ classAut stdRatPoints D.chosenLevel g :=
      ⟨hγ_rat, mem_levelOf.2 ⟨hK hγ_K, h_red⟩⟩
    exact Subtype.ext (by simpa [D.classAut_eq_bot_of_le_chosenLevel le_rfl hn g] using h_mem)
  have h_rank : 2 * D.n D.m ≤ D.r * D.t := D.nat_le_of_hasLogBound
  exact (card_dvd_of_injective _ h_inj).trans (D.card_GL_dvd_chosenGroupOrder (hn.trans h_rank))

/-! ### The residue characters, and size bounds -/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Columns
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isClosed_unipotentRadical
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Levels of the chain, chain data, and the composite lift

The map `New.Data.compositeLift` on source forms is built from chains of `m` theta lifts
`X_0 → X_1 → ⋯ → X_m` between definite unitary groups, followed by restriction to the block `Y_m` of
one rank less. Here `X_j` is an index set of `𝗇_j = k + j(t + 1)` elements. The weight at stage `j`
is given by the column numbers `New.Data.columnCount` and the determinant exponents
`New.Data.lastEntry`. This file defines the levels and spaces of forms of the stages, the
restriction from `X_m` to `Y_m`, the kernels of the lifts, the glued datum at `N` in the
Schrödinger model, and chain data.

## Main definitions and results

* `New.Data.restrictedChain`: ∑_x Ψ(x) · (chain with the data of x), then `New.Data.restrictToY`.
* `New.Data.IsChainDatum`, `New.Data.compositeLift`: chain data, and the same map for the data glued
  above `N` in each double lift.

Notions from other files:
* `New.classAut`: `classAut Γ K g` is Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK; here
  Γ = `stdRatPoints` is the rational unitary group of the standard definite space `New.stdSpace`,
  inside the finite adelic group.
* `New.Data.n`: The rank 𝗇_j = k + j(t + 1) of X_j.
* `New.Data.columnCount`: The number of columns of height h < 𝗇_j at the infinite place τ in the
  weight on X_j; it does not depend on j. For h = 1 it is `D.a` at the places in `New.Data.aPlaces`
  and 0 elsewhere; for h = k ≠ 1 it is κ_1(τ) − ⌊𝗇_1 / 2⌋, with κ_j = `D.liftWeight j`; for h > k
  with h ≡ k mod t + 1 it is `D.gap` − (t + 1); otherwise it is 0.
* `New.chain` (in `New.UpperBound.Objects.LiftChains`): the composite of the first `j` theta lifts.
* `New.Data.chosenLevel` (in `New.UpperBound.Objects.LiftChains`): the integral elements that
  reduce to `1` at every chosen place, that is, at every prime divisor of `D.piM`.

## Relation to the literature

This file sets up the objects of the upper bound. Related work is listed with the results on them,
in `New.UpperBound.Divisibility.LocalDivisibility`, `New.UpperBound.Seesaw.SeesawIdentity` and
`New.UpperBound.Divisibility.ValuationAtLevel`.
-/

noncomputable section

/-!
## The glued datum at `N` in the Schrödinger model

For a set `P` with one place of each conjugate pair above `N`, functions of matrices at `P` define
operators on finite data (`IsSplitLevel.schrodingerOpAt`). For a double lift, the seesaw produces
the sum of translates `doubleLiftGluing`; read in the model at any such `P`, this sum is the glued
datum, with no constant.
-/

/-!
## Levels, spaces of forms and branching along the chain

* `New.Data.IsBranchingMap`: the properties of an integral branching matrix from `X_m` to `Y_m`.
  It intertwines the actions up to the character with exponents `New.Data.branchExponent`. Its
  operator norm is bounded, and over `ℂ` it spans the equivariant maps.

A weight is a pair `(κ, e)`: `κ τ h` counts the columns of height `h` of the diagram at `τ`, and
`e τ` is the power of the determinant (`New.weylRep`).
-/

namespace New.Data

/-!
## Kernels of the lifts of source forms, translated data and combinations of chains

* `New.Data.liftKernel`: the kernel of lift j + 1, built from `New.thetaKernel`.
* `New.Data.Translations`, `New.Data.translateDatum`: tuples of translations, and the translated
  vacua they define.
* `New.Data.restrictedChain`: a combination of chains with such data, restricted to `Y_m`.
-/

section LiftKernelDefs

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

/-- The combination `Ψ` of the chains of `m` lifts whose data are translates of the integral vacuum,
followed by the restriction to `Y_m`. The composite lift of a chain datum has this form, with `Ψ`
obtained by expanding its glued tensor (`IsChainDatum.exists_isWeakChainDatum_compositeLift_eq`). -/
def restrictedChain (Ψ : D.Translations →₀ ℂ) :
    D.SourceForm →ₗ[ℂ] AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  D.restrictToY ∘ₗ chainCombination ϑ Ψ D.translateDatum D.m ∘ₗ D.SourceForm.subtype

end LiftKernelDefs

/-!
## Chain data

A chain datum is a finitely supported function `Ψ` on tuples of translations, with conditions on
denominators, integrality and size, whose glued tensor `Glue φ♭` is jointly invariant. Here `φ♭` is
the combination `Ψ` of translates of the integral vacuum, and `Glue` applies to each double lift a
sum of translates with simple poles above `N` (`gluedDoubleLiftDatum`).
-/

section GoodDatumDefs

open _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space
open scoped _root_.GRHReadable.TensorProduct _root_.TensorProduct

variable {P : Parameters} {D : Data P} (ϑ : D.Twist)

/-- The restriction map `restrictToY` on forms on `X_l`, for a number `l` equal to `m`. -/
noncomputable def restrictToYOfEq {l : ℕ} (hl : D.m = l) :
    D.FormX l →ₗ[ℂ] AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) := by
  subst hl
  exact D.restrictToY

/-- At `F l` with `l = m`, the map `restrictToYOfEq` takes the value `restrictToY (F m)`. -/
lemma restrictToYOfEq_apply {l : ℕ} (hl : D.m = l) (F : ∀ j : ℕ, D.FormX j) :
    restrictToYOfEq hl (F l) = D.restrictToY (F D.m) := by
  subst hl
  rfl

/-- The composite lift: the chain of double lifts with the glued tensor of `Ψ` as data, followed by
the restriction of forms from `X_m` to `Y_m`. -/
noncomputable def compositeLift (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ) (φ : D.SourceForm) :
    AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  restrictToYOfEq D.m_eq_two_mul_varrho_add_two (chainOfTensor ϑ φ (gluedTensor Ψ))

end GoodDatumDefs

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Kernels.ThetaLiftGauge
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeMFoldTwistTwist _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperCastRealLiftWeightOfNatNatHAddLogB _root_.GRHReadable.New.Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.instOneMFoldTwist _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Kernel end GRHReadable.New.Kernel
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic gauge bounds for one theta lift and data from functions modulo an ideal

This file derives `p`-adic bounds for one theta lift between the definite spaces with index types
`n` and `n'` from bounds on jets. A function `Ψ` on `n' × n` matrices modulo a modulus `𝔪`, put at
the places dividing `𝔪` with the integral vacuum elsewhere, gives a datum. If the values of `Ψ` are
integral away from `q`, an integer multiple of this datum is a standard datum at the primes not
dividing `q`.

## Main definitions and results

* `New.Kernel.raises`: the additive monoid of data that multiply gauges by at most `max c 0`.
* `New.Parameters.omega_mem_raises_of_schurJet_le`: a standard datum translated by `(1, x * d * y)`,
  with `d` diagonal at the places above `p` that define the gauge and `x`, `y` integral above `p`,
  raises gauges by at most `max B 0` for any bound `B` on the weighted entries of the jet matrices.
* `New.Parameters.mem_raises_of_standardData`: an explicit bound for a standard datum itself.
* `New.Parameters.smul_mem_raises_of_dvd`: if a multiple of a datum is standard and the scale is
  `p`-integral, an explicit larger multiple of the datum does not increase the gauges.
* `New.Parameters.smul_vacuumDatum_mem_standardData`: if `q * N` lies in `𝔪` and the values of `Ψ`
  are integral away from `q`, an explicit integer multiple of the datum is a standard datum at every
  prime `l` prime to `q`.
* `New.Parameters.isVacuumCombination_vacuumDatum`: the datum is a combination of translates of the
  scaled vacuum by finite adelic vectors, with coefficients of controlled size.

Notions from other files:
* `New.Kernel`: an abstract theta kernel, that is, a representation `ω` of the finite points of the
  two unitary groups on data and an equivariant map `jetMap` from data to linear maps.
* `New.thetaKernel`: the theta kernel of the definite pair `stdSpace E n`, `stdSpace E n'`; its jet
  matrix is `schurJet κ (jetSeries _ c f)`, with derivatives scaled by `c`.
* `New.weylGauge`: the `p`-adic sup norm of `g⁻¹` applied to `ιₚ ∘ ξ`, where `ιₚ : ℂ →+* ℂ_[p]` is
  the chosen `p`-adic place.
* `New.Parameters.standardData`: the span, over the ring of the complex `z` with `‖ιₚ z‖ ≤ 1`, of
  the translates of the integral vacuum `intVacuum V = vacuumScale ^ card n • V.vacElem` by the
  vectors that `δ` makes integral above `p`.
* `New.Seesaw.IsAdmissibleCombination`: a finite linear combination with conditions on the support,
  the denominators and the size of the conjugates of its coefficients.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` and
`New.UpperBound.Kernels.JetConjugatesAndBounds` for related work.
-/

/-! ## Standard data and the p-adic gauge of a theta kernel -/

section OneLift

open _root_.GRHReadable.New _root_.GRHReadable.New.G _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Kernel _root_.Fintype _root_.NeZero _root_.GRHReadable.New.Parameters _root_.IsUltrametricDist

variable {P : Parameters} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {κ : NumberField.InfinitePlace (P.E s) → ℕ → ℕ} {e ea eb : NumberField.InfinitePlace (P.E s) → ℤ}

namespace New.Parameters

/-- Let `a`, `b` be automorphic characters of the CM field `E = P.E s` with exponents `ea`, `eb` at
the infinite places and tame parts `ψ`, `ψ'` at the finite ones (`AutChar.HasWeight`). The standard
data for `δ` on the space of maps between the standard definite hermitian spaces `stdSpace E n`,
`stdSpace E n'` are the combinations, with coefficients `z` such that `‖ιₚ z‖ ≤ 1`, of the
translates of the integral vacuum (`intVacuum`) by the vectors that `δ` makes integral above `p`.
The Weil action `New.pairWeil` of a pair `(g, h)` of finite adelic points integral above `p`
preserves these data. Here `(1, g)` is the adelic point with trivial infinite part and finite part
`g`. -/
lemma pairWeil_mem_standardData {a b : AutChar (E P s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : NumberField.RingOfIntegers P.K}
    {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))} (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ')
    (hf : f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ) {g : Gf (P.E s) n}
    {h : Gf (P.E s) n'} (hg : g ∈ integralAbove n p) (hh : h ∈ integralAbove n' p) :
    pairWeil (stdSpace (E P s) n) (stdSpace (E P s) n') a b ((1, g), 1, h) f ∈
      standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ := by
  -- `pairWeil` is `ω` at a point that is finite (`onHom_fin`) and integral above `p`, times values
  -- of the characters `a` and `b`, which are `p`-adic units.
  have h_char :
      ‖ιₚ (pairChar a b (((1, g), 1, h) : G (P.E s) (1 : n → ℤˣ) × G (P.E s) 1))‖ ≤ 1 := by
    simp [ha.norm_apply_detFin_eq_one hh, hb.norm_apply_detFin_eq_one hg]
  have h_int : (onHom (((1, g), 1, h) : G (P.E s) (1 : n → ℤˣ) × G (P.E s) (1 : n' → ℤˣ))).2 ∈
      integralAbove (n' × n) p := by
    simp_all [localLevel]
  change (⟨pairChar a b ((1, g), 1, h), h_char⟩ : embValRing) •
    ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).ω (onHom ((1, g), 1, h)) f ∈ _
  refine Submodule.smul_mem _ _ ?_
  rw [onHom_fin g h]
  exact omega_mem_standardData h_int hf

/-- Let `E = P.E s` (a CM field) and `Gf` its finite adelic unitary group. Take the theta kernel
(`thetaKernel`) of scale `c` and level `K`, for the standard definite spaces of ranks `n`, `n'` over
`E`. Its characters `a`, `b` have exponents `ea`, `eb`, and its weight `(κ, e)` has `κ τ h` columns
of height `h` at `τ` and lifts from rank `n` to `n'` (`IsLiftWeight`). Let `Ψ`, in the span
`finitePart` of vacuum translates, be standard for `δ`: a `p`-integral combination of translates of
the integral vacuum by points that `δ` makes integral above `p`. Let `x`, `y` in `Gf` be integral
above `p`. Suppose that, for each infinite place `τ`, the embedding `z ↦ ιₚ (Φ_τ (conj z))` of `E`
(`weightEmbedding`), extended to finite adeles (`adeleExtension`) and applied entrywise, sends `d`
to the diagonal matrix `u τ`, and that for every standard `f` and entry `(i', i)` of its jet matrix,
`‖ιₚ entry‖` times `diagonalWeight ea u i'` is at most `B`.

Then the translate `ω (1, x * d * y) Ψ` lies in `raises 1 1 B`: for all finite points `g`, `h`,
applying it after translation by `(g, h)` to a vector `ξ` gives a vector of gauge at `h` at most
`max B 0` times the gauge of `ξ` at `g`. -/
lemma omega_mem_raises_of_schurJet_le {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {Ψ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    {δ : NumberField.RingOfIntegers P.K}
    (hΨ : Ψ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ)
    {x d y : Gf (P.E s) n'} (hx : x ∈ integralAbove n' p) (hy : y ∈ integralAbove n' p)
    {u : NumberField.InfinitePlace (E P s) → n' → ℂ_[p]}
    (hu : ∀ τ : NumberField.InfinitePlace (P.E s),
      (d : GL n' (𝔸f (P.E s))).val.map (adeleExtension (weightEmbedding ιₚ τ)) = diagonal (u τ))
    {B : ℝ}
    (h_bound : ∀ f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ,
      ∀ (i' : WeylIndex n' κ) (i : WeylIndex n κ),
      diagonalWeight ea u i' *
        ‖ιₚ
          (schurJet κ (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries c f) i' i)‖ ≤ B) :
    (thetaKernel hκ c ha hb K).ω (1, x * d * y) Ψ ∈ (thetaKernel hκ c ha hb K).raises 1 1 B := by
  -- Gauges do not change under rational points acting on both the point and the vector, nor under
  -- points integral above `p` on the right. This moves the two gauges to `d⁻¹` and `1`, where the
  -- claim is an entrywise bound.
  let V : Space (P.E s) (n' × n) (homSigns 1 1) := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  let k : Kernel n n' κ e ea K V.finitePart := thetaKernel hκ c ha hb K
  intro g g' ξ
  -- Weak approximation: `g₀ = γ * g`, `g₁ = ε * (g' * x * d)` and `d * g₁ * d⁻¹` are integral
  -- above `p` for suitable rational `γ`, `ε`.
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p g 1
  obtain ⟨ε, hε, hεd⟩ := exists_mul_mem_integralAbove p (g' * x * d) d
  set g₀ : Gf (P.E s) n := (stdSpace (P.E s) n).embFin γ * g with hg₀
  set g₁ : Gf (P.E s) n' := (stdSpace (P.E s) n').embFin ε * (g' * x * d) with hg₁
  set Ψ' : V.finitePart := k.ω (g₀, g₁ * y) Ψ with hΨ'
  have h_std : Ψ'.val ∈ standardData V δ := pairWeil_mem_standardData ha hb hΨ hγ (mul_mem hε hy)
  set η : WeylIndex n κ → ℂ := (stdSpace (P.E s) n).weightRep κ e γ ξ
  -- At `weightEmbedding ιₚ τ` the point `d` acts by a diagonal matrix, so the operator from the
  -- gauge at `1` to the gauge at `d⁻¹` is the jet matrix with its rows scaled by the weights.
  let A : Matrix (WeylIndex n' κ) (WeylIndex n κ) ℂ_[p] :=
    (∏ τ : NumberField.InfinitePlace (P.E s), (∏ b : n', u τ b) ^ ea τ) •
      (diagonal (fun i' : WeylIndex n' κ ↦ ∏ τ, ∏ h, ∏ j, ∏ t, u τ ((i' τ).val h j t)) *
        (schurJet κ (V.jetSeries c Ψ'.val)).map ιₚ)
  have hA (i' : WeylIndex n' κ) (i : WeylIndex n κ) : ‖A i' i‖ ≤ max B 0 :=
    le_max_of_le_left <| by
      simpa [A, diagonalWeight, Finset.prod_mul_distrib, mul_assoc]
        using h_bound Ψ'.val h_std i' i
  calc weylGauge κ ea (g' * 1) (k.jetMap (k.ω (g, g') (k.ω (1, x * d * y) Ψ)) ξ)
    _ = weylGauge κ ea ((stdSpace (P.E s) n').embFin ε * g') (k.jetMap Ψ' η) := by
      rw [← weylGauge_embFin (γ := ε), ← k.equivariant γ ε]
      simp [hΨ', hg₀, hg₁, k.omega_omega, mul_assoc, η]
    _ = weylGauge κ ea d⁻¹ (k.jetMap Ψ' η) := by
      rw [← weylGauge_mul_of_mem_integralAbove (hk := div_mem hx hεd)]
      simp [hg₁, ← mul_assoc, div_eq_mul_inv]
    _ = ‖A *ᵥ ιₚ ∘ η‖ := by
      simp [A, V, k, thetaKernel, ιₚ.map_mulVec, weylGauge, comp_def, weylRep, hu, Units.smul_def,
        schur_diagonal_eq_prod]
    _ ≤ max B 0 * ‖ιₚ ∘ η‖ := norm_mulVec_le_of_nonneg (le_max_right B 0) hA _
    _ = max B 0 * weylGauge κ e 1 η := by simp [weylGauge, weylRep]
    _ = max B 0 * weylGauge κ e (g * 1) ξ := by
      rw [← weylGauge_embFin (g := g * 1) (γ := γ), ← weylGauge_mul_of_mem_integralAbove (hk := hγ),
        one_mul, mul_one]

/-- Take the theta kernel (`New.thetaKernel`) of scale `c`, at any level `K`, of the standard
definite spaces of ranks `n`, `n'` over the CM field `E = P.E s`, with characters `a`, `b` of
exponents `ea`, `eb`, and weight `(κ, e)` lifting from rank `n` to rank `n'` (`IsLiftWeight`). Let
`Ψ` be a standard datum for `δ`, and let `x`, `y` be finite points integral above `p`. Suppose that,
for each infinite place `τ`, the embedding `z ↦ ιₚ (Φ_τ (conj z))` of `E` (`weightEmbedding`) sends
`d` to the diagonal matrix `u τ`, and that for every standard `f`, every filling `i'` and all
`p`-integral `w τ col l`, the jet of the Taylor series `jetSeries c f` along the polynomial
`minorProd i' w` has norm at most `B` after multiplication by `diagonalWeight ea u i'`. This
polynomial is the product, over the places and the columns of height `h < card n'` of `κ`, of the
minors of the matrices `Z τ * w τ` on the rows listed in that column of `i'` and the columns
`l < h`. The weight is the product over `τ` of `‖det (u τ)‖ ^ ea τ` and of the `‖u τ b‖` over the
entries `b` of the filling.

Then the translate of `Ψ` by `(1, x * d * y)` multiplies the `p`-adic gauge `New.weylGauge` by at
most `max B 0`. -/
lemma omega_mem_raises_of_jet_minorProd_le {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {Ψ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    {δ : NumberField.RingOfIntegers P.K}
    (hΨ : Ψ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ)
    {x d y : Gf (P.E s) n'} (hx : x ∈ integralAbove n' p) (hy : y ∈ integralAbove n' p)
    {u : NumberField.InfinitePlace (E P s) → n' → ℂ_[p]}
    (hu : ∀ τ : NumberField.InfinitePlace (P.E s),
      (d : GL n' (𝔸f (P.E s))).val.map (adeleExtension (weightEmbedding ιₚ τ)) = diagonal (u τ))
    {B : ℝ}
    (h_bound : ∀ f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ,
      ∀ (i' : WeylIndex n' κ) (w : P.Φ s → n → ℕ → valRingCp p),
      diagonalWeight ea u i' *
        ‖jet ℂ_[p] (minorProd i' fun (τ : P.Φ s) (col : n) (l : ℕ) ↦ (w τ col l : ℂ_[p]))
          ((((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries c f).map ιₚ)‖ ≤ B) :
    (thetaKernel hκ c ha hb K).ω (1, x * d * y) Ψ ∈ (thetaKernel hκ c ha hb K).raises 1 1 B := by
  -- An entry of the jet matrix is bounded by the jet along a product of minors with the same rows.
  refine omega_mem_raises_of_schurJet_le hΨ hx hy hu fun f hf i' i ↦ ?_
  set F : MvPowerSeries (P.Φ s × n' × n) ℂ :=
    ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries c f
  obtain ⟨w, hw⟩ : ∃ w : P.Φ s → n → ℕ → valRingCp p, ‖schurJet κ (F.map ιₚ) i' i‖ ≤
      ‖jet ℂ_[p] (minorProd i' fun τ col l ↦ (w τ col l : ℂ_[p])) (F.map ιₚ)‖ :=
    exists_norm_schurJet_le_norm_jet_minorProd hκ.1 (F.map ιₚ) i' i
  rw [map_schurJet hκ]
  exact (mul_le_mul_of_nonneg_left hw (diagonalWeight_nonneg ea u i')).trans (h_bound f hf i' w)

/-- One lift at a prime `p` that is not split in `P.K = ℚ(√(-P.d))`. Take the theta kernel
(`New.thetaKernel`) of weight `(κ, e)` and scale `c * P.jetScale s`, with `c` integral at `p`, at
any level `K`. A standard datum `Φ` for `δ = 1` multiplies the `p`-adic gauge by at most
`p ^ (-(D - f * N ^ 3 * (1 + log_p (max L 1))))`, in the sense of `New.Kernel.raises`. Here
`f = card (P.Φ s)` is the number of infinite places, `N = card n'` and `L` is the number of boxes of
`κ` in columns of height below `N`.

The term `D` is `New.predictedDivisibility`. -/
lemma mem_raises_predictedDivisibility {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    (hp : chiK P.d p ≠ 1) (hc : ‖ιₚ c‖ ≤ 1)
    {Φ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    (hΦ : Φ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) :
    let N : ℕ := card n'
    Φ ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises 1 1
      (p ^ (-(predictedDivisibility P.d p (P.partner s p) κ N -
        card (P.Φ s) * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ))) : ℝ)) := by
  -- Apply `omega_mem_raises_of_jet_minorProd_le` with `x = d = y = 1`: jets along products of
  -- minors have the predicted divisibility.
  intro N
  have h_one : (thetaKernel hκ (c * P.jetScale s) ha hb K).ω (1, 1 * 1 * 1) Φ = Φ := by
    simp [Prod.mk_one_one]
  rw [← h_one]
  refine omega_mem_raises_of_jet_minorProd_le hΦ (one_mem _) (one_mem _) (d := 1) (u := 1) (by simp)
    fun f hf i' w ↦ ?_
  simpa [N, diagonalWeight_one] using norm_jet_minorProd_jetSeries_le hp hf hc i' w

end New.Parameters

end OneLift

/-! ## Functions modulo an ideal on the vacuum as combinations of translates -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Kernels.DefiniteKernelSize
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rational equivariance, integrality and size of definite theta kernels

This file studies the theta kernels `New.modKernelStdSpace` of a pair of standard definite spaces
`I_L`, `I_N`, whose real datum is determined by a polynomial `Q`. The kernels are evaluated at
finite points. Moving these points by rational elements acts through the two-sided substitutions
`New.Rows.twoSidedSubst`. Here `p` is a number whose prime divisors in `E` are the places at which
integrality is asked. The file builds the normalising constant `New.Rows.modKernelScale` and bounds
the conjugates of a polynomial `Q` homogeneous of degree `d` on polydiscs.

## Main definitions and results

* `New.Rows.modKernelStdSpace_embFin_mul`: moving the points by rational elements substitutes the
  variables of `Q` (`New.Rows.twoSidedSubst`) and multiplies by determinants.
* `New.Rows.IsModKernelScale`, `New.Rows.exists_ne_zero_isModKernelScale`: after one
  normalising constant, kernels with `p`-integral input are `p`-integral and, under bounds on the
  sizes of the input, their conjugates are bounded.

Notions from other files:
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.Gf`, `New.integralAbove`: the finite adelic unitary group, and its subgroup of points whose
  components at all primes above `p` are integral invertible matrices.
* `New.modKernelStdSpace`: the theta kernel of the datum made of a function `Ψ` on matrices modulo
  `𝔪` and the Fock vector of a polynomial `Q`, for the Weil action twisted by two characters of
  `U(1)`.
* `New.Space.jetSeries`, `New.jet`: the Taylor series of a theta function in Fock's coordinates, and
  the pairing `P(∂) F (0)` of a polynomial `P` with a power series `F`.
* `New.Rows.twoSidedSubst`: the substitution `x_τ ↦ c_τᵀ x_τ g_τᵀ` on complex polynomials in the
  entries of `N × L` matrices `x_τ`.
-/

noncomputable section

namespace New.Rows

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.Real _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.GRHReadable.New.Parameters _root_.GRHReadable.RingHom _root_.RingHom _root_.Real.RingHom _root_.NeZero
open _root_.NumberField (InfinitePlace)

variable {E L N : Type} [Field E] [CMType E] [WeilData E] [Fintype L] [DecidableEq L] [Fintype N]
  [DecidableEq N]

omit [WeilData E]

/-- Let the automorphic characters `a`, `b` of `U(1)` have exponents `ea`, `eb` at the infinite
places and residue characters `ψ`, `ψ'`, let `𝔪` contain `q * D.M ^ 2`, let the values of `Ψ` be
integral at all primes coprime to `q`, and let `Q` be homogeneous of degree `d`. Let `p` be a prime
coprime to `q`; the instance `PadicPlace p` chooses an embedding `ιₚ : ℂ → ℂ_p`, with valuation ring
`embValRing ⊆ ℂ`. If the finite adelic points `g`, `h` are integral above `p` and `Q` has
coefficients in `embValRing`, then the kernel times `modKernelScale L N D d` has `p`-adic norm at
most `1`. -/
lemma norm_modKernelScale_mul_modKernelStdSpace_le_one {P : Parameters} {D : Data P} {d : ℕ}
    {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {q : ℕ} (hq : ↑(q * D.M ^ 2) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix N L 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q) (hQ : Q.IsHomogeneous d)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q) {g : Gf D.E L} {h : Gf D.E N}
    (hg : g ∈ integralAbove L p) (hh : h ∈ integralAbove N p)
    (hQ_int : Q ∈ (MvPolynomial.map embValRing.subtype).range) :
    ‖ιₚ (modKernelScale L N D d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ 1 := by
  -- Once its denominator `δ ^ denomExp` is cleared, the datum is standard at `p`, and the action
  -- of `g`, `h` keeps it so. The normalised kernel is a jet of its Taylor series.
  obtain ⟨Q₀, hQ₀ : Q₀.map embValRing.subtype = Q⟩ := hQ_int
  let δ : ℕ := D.M ^ 2
  let denomExp : ℕ := 2 * Core.numInfPlaces D.E * card (N × L)
  let V : Space D.E (N × L) (homSigns 1 1) := (stdSpace D.E L).hom (stdSpace D.E N)
  let f : 𝒮 V := ((δ ^ denomExp : ℕ) : ℂ) • P.vacuumScale D.towerExp ^ card (N × L) •
    (vacuumDatum (stdSpace D.E L) (stdSpace D.E N) 𝔪 Ψ).val
  let ω : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace D.E L) (stdSpace D.E N) a b ((1, g), 1, h)
  have h_std : f ∈ standardData V δ := smul_vacuumDatum_mem_standardData hq hΨ hp
  -- Since `f` is standard of level `δ`, the scale of its series is `star δ * P.d * jetScale`.
  have jet_eq : jet ℂ Q (V.jetSeries (star (δ : ℂ) * P.d * P.jetScale D.towerExp) (ω f)) =
      modKernelScale L N D d * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h := by
    simp only [f, ω, V, smul_smul, jet_jetSeries_pairWeil_vacuumDatum hQ]
    simp [modKernelScale, δ, denomExp]
  rw [← jet_eq, ← hQ₀]
  exact norm_jet_jetSeries_le_one (by simp [δ, ne]) (pairWeil_mem_standardData ha hb h_std hg hh) _

/-- Integrality and size of the theta kernels `modKernelStdSpace` of the standard definite spaces
`I_L`, `I_N` over the field `D.E` of the data `D`, built from a function `Ψ` on matrices modulo `𝔪`
and a polynomial `Q` homogeneous of degree `d`. There is a constant `c ≠ 0`, depending only on `L`,
`N`, `D` and `d`, with the two properties of `IsModKernelScale`. If `𝔪` contains `q * D.M ^ 2`, the
values of `Ψ` are integral away from `q`, and the points `g`, `h` and the coefficients of `Q` are
integral at a prime `p` coprime to `q`, then `c` times the kernel is integral at `p`. If `L`, `N`
have at most `D.gap` elements, `d ≤ D.M`, `𝔪` contains `D.M ^ 2`, `A` bounds the conjugates of the
values of `Ψ` and `B` bounds `σ ∘ Q` on the polydisc `‖σ (z i)‖ ≤ D.M ^ 4`, then the `σ`-conjugate
of `c` times the kernel has norm at most `exp D.x₁ * A * B`. -/
lemma exists_ne_zero_isModKernelScale (L N : Type) [Fintype L] [DecidableEq L] [Fintype N]
    [DecidableEq N] {P : Parameters} (D : Data P) (d : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ IsModKernelScale L N D d c :=
  ⟨modKernelScale L N D d, modKernelScale_ne_zero L N D d,
    norm_modKernelScale_mul_modKernelStdSpace_le_one, norm_modKernelScale_mul_modKernelStdSpace_le⟩

end New.Rows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.FirstFactors
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The first factors: P_V along W_j and W^add, integrality and size

Fix admissible data `D`, a tame character `ϑ` and an index `1 ≤ j ≤ m`. Write `E^n` for
the standard definite space of rank `n`, V″ for the one on `New.Data.FirstFactorIndex` and
W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m} for the one on `New.Data.AddedIndex`. Throughout, k = `D.k`,
m = `D.m`, M = `D.M`, and W_j is the space on `D.RowIndex` with r₊ = `D.posRank j` = k + j − 1
plus signs. This file writes P_V as a sum of products of a polynomial in X and a coordinate of
ζ(z), where X are the variables in the positive basis vectors of W_j and z those in W^add. Each
value of Υ is a double class sum of products of three theta kernels of definite spaces, and this
file bounds these kernels. By `New.Data.exists_isIntegralAndSmall_leftSideSeries`, for one constant
`c″ ≠ 0` the first factors φ″, the complex conjugates of c″Υ, are integral away from the norm of Q
and, if Q is empty, all their images under automorphisms of ℂ are small
(`New.Data.IsIntegralAndSmall`).

## Main definitions and results

* `New.Data.renameRowsCols_stackedDetProd_eq_sum`: P_V as a sum of products of a polynomial in X and
  a coordinate of ζ(z).
* `New.Data.exists_isIntegralAndSmall_leftSideSeries`: for 1 ≤ j ≤ m there is one c ≠ 0, independent
  of i, ϑ and h, such that every first factor y = conj (c · Υ) is integral and small in the sense of
  `New.Data.IsIntegralAndSmall`.

Notions from other files:
* `New.toPoly`, `New.weylNormSq`: the polynomial of a coordinate vector of weight κ, and the squared
  norm of the vector for the Gram matrix of κ. Here `κ τ h` counts the columns of height `h` at `τ`.
* `New.Data.FirstFactorIndex`: the indices of W_j, (E^j)⁻, E^{3m−j} and W♭ = E^{6m+1}.
* `New.Data.TameChar`, `New.Data.twistModulus`: a character `ϑ` of U(1)(𝔸) of weight 0 with tame
  part on a finite set Q = `ϑ.Q` of places, and the moduli ϖ^c Q.
* `New.Data.stackedDetProdCoords`: the coordinates of the polynomial map ζ.
* `New.Data.leftSideSeries`: the series Υ, built from theta kernels of definite spaces.

## Relation to the literature

The first factors enter the comparison of twisted theta forms on U(W_j) with twist-free ones,
`New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn` in
`New.OneLift.ComparisonOperator.ThreeExchanges`: for every twist, an explicit theta form times a
number is a twist-free function, and the squared modulus of the number is a constant independent of
the twist divided by a product of squared Hecke L-values and powers of norms of places. This file
proves that the first factors are integral off the conductor and small when untwisted. The rank one
case (the lift is a scalar of square modulus an L-value), twisting on a square block and integral
theta data are known in the literature. Related work: T. Yang, Theta liftings and Hecke L-functions,
1997; Böcherer–Schmidt, p-adic measures attached to Siegel modular forms, 2000; Harris–Li–Skinner,
The Rallis inner product formula and p-adic L-functions, 2005.
-/

noncomputable section

/-!
## The product of determinants as a sum of products, along W_j and W^add
-/

/-!
## Integrality and size of the first factors

Each value of Υ is a double class sum of products of three theta kernels of definite pairs, to which
`New.Rows.exists_ne_zero_isModKernelScale` applies; the third is evaluated on the polynomial
coordinates `New.Data.stackedDetProdCoords`, whose degree and denominator come from
`New.Data.exists_isHomogeneousOverEntries_smul_stackedDetProdCoords`.

`New.weylGauge κ e h y ≤ 1` says that `y` is `p`-integral for the lattice at `h`, read through the
embedding `ιₚ : ℂ → ℂ_[p]` given by the instance `[PadicPlace p]`.
-/

namespace New.Data

open _root_.Real _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Rows _root_.MvPolynomial _root_.GRHReadable.Ideal _root_.Ideal _root_.ComplexConjugate _root_.Sum _root_.Fintype _root_.NeZero _root_.GRHReadable.RingHom _root_.RingHom _root_.Real.RingHom

variable {P : Parameters} {D : Data P} {ϑ : D.TameChar}

/-- Let `q` be the bound on the number of determinants, `n ≤ (10 m + 1) q` a degree with `n ≤ D.M`
and `0 < H ≤ (n ^ n) ^ 3` a denominator. Then the constant `chosenGroupOrder ^ 2`, the two class
numbers, three kernel bounds `exp x₁`, the order of GL_{3m} over the residue ring and the bound on
`H` times the coordinates give at most exp(f m b log² b) after squaring. Here f = `D.f` is the
number of infinite places, b = `D.b` and `D.natB` the weight at the b-places, log b = `D.logB`,
`D.offWeight` the weight at the other places, `D.gap` = 2 r⁸ the gap, x₁ = `D.x₁` the second cut-off
and `D.chosenGroupOrder` a common multiple of the orders of the stabilisers. -/
lemma firstFactorSize_sq_le_exp {q n : ℕ} {H : ℤ}
    (hq : q = Fintype.card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap))
    (hn : n ≤ (10 * D.m + 1) * q) (hn_le_M : n ≤ D.M) (H_pos : 0 < H)
    (H_le : H ≤ (n ^ n) ^ 3) (φ : ℂ ≃+* ℂ) :
    ‖φ (D.chosenGroupOrder ^ 2)‖ ^ 2 *
        (Nat.card (StdClasses (stdLevel D.E D.CarrierIndex)) *
          (Nat.card (StdClasses (stdLevel D.E (Fin D.m))) *
            (rexp D.x₁ * rexp D.x₁ *
              (rexp D.x₁ * Fintype.card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) *
                √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q)))))) ^ 2 ≤
      rexp (D.f * D.m * D.b * D.logB ^ 2) := by
  -- With M = `D.M` and R the residue ring of `D.untwistedModulus 2`: both class numbers are at
  -- most exp(x³⁰), H ≤ n³ⁿ ≤ M³ⁿ, |GL(R)| ≤ |R|^{(3m)²}, and |R| ≤ (M²)^{2e} with
  -- e = `Core.numInfPlaces D.E`. The logarithm of the product is then the left side of `h_scale`,
  -- and with n ≤ (10 m + 1) q the scale inequalities of the data put it below f m b log² b.
  have h_scale :
      4 * log D.chosenGroupOrder +
        2 * (D.x ^ 30 + (D.x ^ 30 + (D.x₁ + D.x₁ +
          (D.x₁ + 2 * (2 * Core.numInfPlaces D.E * (2 * D.m + D.m) ^ 2) * log D.M +
            (n * 3 * 2 * log D.M / 2 + 9 * ((12 * D.m + 1) * q) * log D.M / 2))))) ≤
      D.f * D.m * D.b * D.logB ^ 2 := by
    grw [hn, hq]
    exact D.le_of_hasLogBound
  have h_carrier : card D.CarrierIndex ≤ D.n D.m := by simpa using D.nat_le_of_hasLogBound
  have h_fin : card (Fin D.m) ≤ D.n D.m := by simpa using D.nat_le_of_hasLogBound
  grw [D.card_stdClasses_le_exp principalLevel_le_stdLevel h_carrier,
    D.card_stdClasses_le_exp principalLevel_le_stdLevel h_fin]
  grw [H_le, hn_le_M, card_eq_nat_card, card_GL_le,
    Modulus.card_residueRing_le (levelModulus_ideal_le normQ_mul_M_pow_mem_modulus),
    ← le_exp_of_log_le]
  -- The goals left are the inequality of logarithms, which is `h_scale`, and positivity conditions.
  all_goals simp [log_mul, ne, log_sqrt, pos, sqrt_eq_zero', ← pow_mul,
    toAutChar_one_and_toTwist_one_and_Q_one]
  exact h_scale

/-- Equivariance under rational points. Let Γ and γ' be rational unitary points of the definite
spaces W^add and V″, and let the constant rows built from Y' be those built from Y multiplied by
diag(1, Γ)ᵀ at each place. Then γ'⁻¹, acting on vectors of weight μ⁺, carries the complex conjugate
of the vector l ↦ c 𝖪[H·ζ_l](Γ g, γ' h) for Y' to that of l ↦ c 𝖪[H·ζ_l](g, h) for Y. Here 𝖪 is the
theta kernel `modKernelBilin` of (W^add, V″) for the datum Ψ modulo 𝔪, with both characters
`firstFactorChar ϑ j`, and ζ = `stackedDetProdCoords`. -/
lemma modKernelBilin_stackedDetProdCoords_equivariant (j : D.LiftIndex) (i : D.RowChoice)
    {Y Y' : Matrix D.FlatIndex D.FlatIndex D.E} {𝔪 : Modulus D.E}
    (Ψ : Matrix (FirstFactorIndex j) (AddedIndex j) 𝔪.ResidueRing → ℂ)
    (Γ : U (stdSpace D.E (AddedIndex j)).J) (γ' : U (stdSpace D.E (FirstFactorIndex j)).J)
    (g : Gf D.E (AddedIndex j)) (h : Gf D.E (FirstFactorIndex j)) (c : ℂ) (H : ℤ)
    (h_rows : constantRows j i Y' = fun (τ : D.Φ) (k : DetIndex j τ) ↦
      constantRows j i Y τ k *
        (fromBlocks 1 0 0 ((Γ : Matrix (AddedIndex j) (AddedIndex j) D.E).map (Φ τ)))ᵀ) :
    (stdSpace D.E (FirstFactorIndex j)).weightRep (untwistedDescentPair j).colsPlus 0 γ'⁻¹
        (star (c • modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
          (firstFactorChar ϑ j) (firstFactorChar ϑ j) 𝔪
            (1, (stdSpace D.E (AddedIndex j)).embFin Γ * g)
          (1, (stdSpace D.E (FirstFactorIndex j)).embFin γ' * h) Ψ ∘
            (H • stackedDetProdCoords j i Y'))) =
      star (c • modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
        (firstFactorChar ϑ j) (firstFactorChar ϑ j) 𝔪 (1, g) (1, h) Ψ ∘
          (H • stackedDetProdCoords j i Y)) := by
  -- The substitution by `γ'⁻¹` and `Γ` carries the coordinates for `Y'`, mixed by the Schur matrix
  -- of `γ'⁻¹`, to those for `Y` up to determinants, and these cancel against the change of the
  -- characters.
  have h_char : (firstFactorChar ϑ j).HasWeight
    (fun τ : D.Φ ↦ firstFactorCharExp j + -D.liftWeight j τ)
      (D.liftTamePart ϑ j) := inferInstance
  -- `A`, `B` and `B'` are the images of `γ'⁻¹`, `Γ` and diag(1, Γ) at the infinite places.
  let A (τ : D.Φ) : Matrix (FirstFactorIndex j) (FirstFactorIndex j) ℂ :=
    (↑γ'⁻¹ : Matrix (FirstFactorIndex j) (FirstFactorIndex j) D.E).map (Φ τ)
  let B (τ : D.Φ) : Matrix (AddedIndex j) (AddedIndex j) ℂ :=
    (Γ : Matrix (AddedIndex j) (AddedIndex j) D.E).map (Φ τ)
  let B' (τ : D.Φ) :
      Matrix (Fin (D.posRank j) ⊕ AddedIndex j) (Fin (D.posRank j) ⊕ AddedIndex j) ℂ :=
    fromBlocks 1 0 0 (B τ)
  have h_subst : twoSidedSubst A B' (stackedDetProd (posEquiv j) (constantRows j i Y')) =
      (∏ τ : D.Φ, ((A τ).det * (B' τ).det) ^ card (DetIndex j τ)) •
        stackedDetProd (posEquiv j) (constantRows j i Y) := by
    rw [h_rows]
    exact twoSidedSubst_stackedDetProd (posEquiv j) (constantRows j i Y) A B'
  -- The kernel of the mixed coordinates for `Y'` at the translated points is the kernel of the
  -- coordinates for `Y` at `(g, h)`.
  let θ' : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ →ₗ[ℂ] ℂ :=
    modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
      (firstFactorChar ϑ j)
      (firstFactorChar ϑ j) 𝔪 (1, (stdSpace D.E (AddedIndex j)).embFin Γ * g)
      (1, (stdSpace D.E (FirstFactorIndex j)).embFin γ' * h) Ψ
  let θ : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ →ₗ[ℂ] ℂ :=
    modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
      (firstFactorChar ϑ j)
      (firstFactorChar ϑ j) 𝔪 (1, g) (1, h) Ψ
  have h_kernel (l : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus) :
      θ' (∑ k, schur (untwistedDescentPair j).colsPlus A l k • stackedDetProdCoords j i Y' k) =
        θ (stackedDetProdCoords j i Y l) := by
    refine (modKernelStdSpace_embFin_mul h_char h_char 𝔪 Ψ _ Γ γ' g h).trans ?_
    rw [twoSidedSubst_firstColsCoord A B h_subst]
    -- the powers of the determinants cancel
    simp [θ, A, B, B', ← modKernelBilin_apply, ← map_det, mul_pow,
      ← card_detIndex_add_firstFactorCharExp,
      add_assoc, -card_sum, ← mapMatrix_apply, prod_mul_distrib]
    field [prod_ne_zero_iff, GeneralLinearGroup.det_ne_zero]
  -- On complex conjugates `γ'⁻¹` acts by the Schur matrix of `A`.
  have h_rep (v : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ) :
      (stdSpace D.E (FirstFactorIndex j)).weightRep (untwistedDescentPair j).colsPlus 0 γ'⁻¹
        (star v) =
        star (schur (untwistedDescentPair j).colsPlus A *ᵥ v) := by
    have h_conj (τ : D.Φ) : ((starRingEnd ℂ).comp (Φ τ)).comp (starRingEnd D.E) = Φ τ :=
      RingHom.ext fun x ↦ by simp [starRingEnd_apply (R := D.E)]
    have hA : A = fun τ : D.Φ ↦
        (GeneralLinearGroup.map (Φ τ) (↑γ'⁻¹ : GL (FirstFactorIndex j) D.E)).val := rfl
    have h_star : conj ∘ star v = v := star_star v
    refine star_injective ((map_weightRep conj γ'⁻¹ (star v)).trans ?_)
    simp [weylRep, h_conj, hA, h_star]
  have h_coords : schur (untwistedDescentPair j).colsPlus A *ᵥ θ' ∘ stackedDetProdCoords j i Y' =
      θ ∘ stackedDetProdCoords j i Y := by
    ext l
    simpa [mulVec, dotProduct] using h_kernel l
  have h_smul (θ₀ : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ →ₗ[ℂ] ℂ)
      (Y₀ : Matrix D.FlatIndex D.FlatIndex D.E) :
      θ₀ ∘ (H • stackedDetProdCoords j i Y₀) = H • θ₀ ∘ stackedDetProdCoords j i Y₀ := by
    ext l
    simp only [Function.comp_apply, Pi.smul_apply, map_zsmul]
  rw [h_rep, h_smul, h_smul, mulVec_smul, mulVec_smul, h_coords]

/-- Let v(Y, g, h) be the vector l ↦ conj (c 𝖪[H·ζ_l](g, h)). Here ζ = `stackedDetProdCoords j i Y`,
and 𝖪 is the theta kernel of the standard definite spaces W^add on `AddedIndex j` and V″ on
`FirstFactorIndex j`, with both characters `firstFactorChar ϑ j` for the tame character `ϑ` and a
datum `Ψ` on matrices modulo the modulus `𝔪`. Suppose that v(Y, g', h') has `p`-integral coordinates
under `ιₚ : ℂ → ℂ_[p]` whenever the finite adelic points `g'`, `h'` have integral components at the
primes above `p` (`integralAbove`) and the entries of `Y`, embedded in ℂ by `Φ τ`, are `p`-integral
under `ιₚ ∘ conj`. Let g be the block diagonal point (`U.blockSumOne`) with blocks `1`, the
representative in U(W♭) of the class of `i`, and `w` in U(E^{3m}). Then v(`D.shortRows i`, g, h) has
gauge at most one at every `h` (`weylGauge`): all coordinates of h⁻¹ · ιₚ(v) have norm at most
one. -/
lemma weylGauge_modKernelBilin_stackedDetProdCoords_le_one (j : D.LiftIndex) (i : D.RowChoice)
    {𝔪 : Modulus D.E} (Ψ : Matrix (FirstFactorIndex j) (AddedIndex j) 𝔪.ResidueRing → ℂ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (c : ℂ) (H : ℤ)
    (h_int : ∀ g' ∈ integralAbove (AddedIndex j) p, ∀ h' ∈ integralAbove (FirstFactorIndex j) p,
      ∀ Y : Matrix D.FlatIndex D.FlatIndex D.E,
        (∀ (τ : D.Φ) (x z : D.FlatIndex), ‖ιₚ (conj (Φ τ (Y x z)))‖ ≤ 1) →
        ∀ l : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus,
          ‖ιₚ (conj (c * modKernelStdSpace (stdSpace D.E (AddedIndex j)) (firstFactorChar ϑ j)
            (firstFactorChar ϑ j) 𝔪 Ψ (H • stackedDetProdCoords j i Y l) (1, g') h'))‖ ≤ 1)
    (w : Gf D.E D.CarrierIndex) (h : Gf D.E (FirstFactorIndex j)) :
    weylGauge (untwistedDescentPair j).colsPlus 0 h
      (star (c • modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
        (firstFactorChar ϑ j) (firstFactorChar ϑ j) 𝔪
          (1, U.blockSumOne (1, U.blockSumOne (i.classRep, w))) (1, h)
        Ψ ∘ (H • stackedDetProdCoords j i (D.shortRows i)))) ≤ 1 := by
  -- Weak approximation: rational points move the two blocks and h into the integral points.
  obtain ⟨γ₁, hγ₁, -⟩ := exists_mul_mem_integralAbove p i.classRep 1 (stdSpace D.E D.FlatIndex)
  obtain ⟨γ₂, hγ₂, -⟩ := exists_mul_mem_integralAbove p w 1 (stdSpace D.E D.CarrierIndex)
  obtain ⟨γ', hγ', -⟩ := exists_mul_mem_integralAbove p h 1 (stdSpace D.E (FirstFactorIndex j))
  -- Move `g` by the block matrix Γ; the short basis becomes Y'.
  let g : Gf D.E (AddedIndex j) := U.blockSumOne (1, U.blockSumOne (i.classRep, w))
  let Γ : U (stdSpace D.E (AddedIndex j)).J := U.blockSumOne (1, U.blockSumOne (γ₁, γ₂))
  let Y' : Matrix D.FlatIndex D.FlatIndex D.E :=
    D.shortRows i * (γ₁ : Matrix D.FlatIndex D.FlatIndex D.E)ᵀ
  have hΓ : (stdSpace D.E (AddedIndex j)).embFin Γ * g ∈ integralAbove (AddedIndex j) p :=
    blockSumOne_mul_mem_integralAbove (γ := 1) (by simp) (blockSumOne_mul_mem_integralAbove hγ₁ hγ₂)
  have h_rows : constantRows j i Y' = fun (τ : D.Φ) (k : DetIndex j τ) ↦
      constantRows j i (D.shortRows i) τ k *
        (fromBlocks 1 0 0 ((Γ : Matrix (AddedIndex j) (AddedIndex j) D.E).map (Φ τ)))ᵀ :=
    constantRows_mul_transpose_eq_mul_fromBlocks ..
  have hY' (τ : D.Φ) (x z : D.FlatIndex) : ‖ιₚ (conj (Φ τ (Y' x z)))‖ ≤ 1 :=
    norm_shortRows_mul_transpose_le_one i ((ιₚ.comp conj).comp (Φ τ)) hγ₁ x z
  -- By equivariance the gauge at h is the gauge of the vector for Y' at the integral point γ' h,
  -- where gauge ≤ 1 means that all coordinates are integral.
  rw [← modKernelBilin_stackedDetProdCoords_equivariant j i Ψ Γ γ' g h c H h_rows,
    ← weylGauge_embFin,
    Representation.self_inv_apply, weylGauge_le_one_iff _ hγ']
  exact h_int _ hΓ _ hγ' Y' hY'

/-- Let ζ = `stackedDetProdCoords j i (D.shortRows i)` be the vector of coordinates of the product
of determinants, polynomials in variables indexed by an infinite place in `D.Φ`, a row in
`FirstFactorIndex j` and a column in `AddedIndex j`. Evaluate `H • ζ` at a point `z` whose
`σ`-conjugates are at most `M ^ 4`, where `M = D.M`, and apply `σ`. If `q` bounds the total number
of determinants, the root of the squared norm (`New.weylNormSq`) of the result is at most
`√(H ^ 2 (M ^ 9) ^ ((12 m + 1) q))`, with `m = D.m`. -/
lemma sqrt_weylNormSq_smul_eval_stackedDetProdCoords_le (j : D.LiftIndex) (i : D.RowChoice) {q : ℕ}
    (hq : ∑ τ : D.Φ, card (DetIndex j τ) ≤ q) (H : ℤ) (σ : ℂ ≃+* ℂ)
    {z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ}
    (hz : ∀ x : D.Φ × FirstFactorIndex j × AddedIndex j, ‖σ (z x)‖ ≤ D.M ^ 4) :
    √(weylNormSq (σ ∘ eval z ∘ (H • stackedDetProdCoords j i (D.shortRows i)))) ≤
      √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q)) := by
  -- The rows `D.shortRows i` form a short basis, so their entries are small too.
  have hY_small (ψ : D.E →+* ℂ) (x y : D.FlatIndex) :
      ‖ψ (D.shortRows i x y)‖ ≤ Space.shortBasisConst D.E D.FlatIndex (P.q₁ D.towerExp * P.d) :=
    (Space.exists_short_basis_stdSpace P.conductor_mem_differentIdeal i.1.out).choose_spec.2 ψ y x
  have hY_le (τ : D.Φ) (x y : D.FlatIndex) : ‖σ (Φ τ (D.shortRows i x y))‖ ≤ D.M ^ 4 :=
    (hY_small (.comp σ (Φ τ)) x y).trans (by simpa using D.le_of_hasLogBound)
  have h_coords : weylNormSq ((σ : ℂ →+* ℂ) ∘ eval z ∘ stackedDetProdCoords j i (D.shortRows i)) ≤
      ↑(D.M ^ 9) ^ ((12 * D.m + 1) * ∑ τ : D.Φ, card (DetIndex j τ)) :=
    weylNormSq_comp_eval_stackedDetProdCoords_le j i (D.shortRows i) hY_le hz
  have h_smul : eval z ∘ (H • stackedDetProdCoords j i (D.shortRows i)) =
      (H : ℂ) • eval z ∘ stackedDetProdCoords j i (D.shortRows i) := by simp [funext_iff]
  -- The scalar `H` multiplies the squared norm by `H ^ 2`, and `M ^ 9 ≥ 1` lets `q` replace the
  -- number of determinants.
  grw (transparency := default) [h_smul, weylNormSq_comp_smul, h_coords, hq]
  · simp
  · exact D.le_of_hasLogBound

/-- Let `p` be a prime with an embedding `ιₚ : ℂ → ℂ_[p]` (`PadicPlace p`). A vector `y` of weight
μ⁺ = `(untwistedDescentPair j).colsPlus` is `p`-integral at `h` if `weylGauge μ⁺ 0 h y ≤ 1`: all
coordinates of h⁻¹ · ιₚ(y) have norm at most one. Let every `f w v` be `p`-integral at `h`. Then so
is their double class sum over U(E^{3m}) and U(E^m) (`stdClassSum`, the sum of the values at class
representatives divided by the orders of the stabilisers), multiplied by the square of
`D.chosenGroupOrder`, which is a common multiple of these orders. -/
lemma weylGauge_stdClassSum_stdClassSum_le_one {j : D.LiftIndex} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (h : Gf D.E (FirstFactorIndex j))
    {f : Gf D.E D.CarrierIndex → Gf D.E (Fin D.m) →
      WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ}
    (hf : ∀ (w : Gf D.E D.CarrierIndex) (v : Gf D.E (Fin D.m)),
      weylGauge (untwistedDescentPair j).colsPlus 0 h (f w v) ≤ 1) :
    weylGauge (untwistedDescentPair j).colsPlus 0 h
      ((D.chosenGroupOrder ^ 2 : ℂ) •
        stdClassSum (stdLevel D.E D.CarrierIndex) fun w : Gf D.E D.CarrierIndex ↦
          stdClassSum (stdLevel D.E (Fin D.m)) (f w)) ≤ 1 := by
  -- Each of the two class sums takes one factor `D.chosenGroupOrder`, a multiple of the orders of
  -- all the stabilisers.
  let A : ℕ := D.chosenGroupOrder
  have h_carrier : card D.CarrierIndex ≤ 2 * D.n D.m := by simpa using D.nat_le_of_hasLogBound
  have h_fin : card (Fin D.m) ≤ 2 * D.n D.m := by simpa using D.nat_le_of_hasLogBound
  have h_inner (w : Gf D.E D.CarrierIndex) :
      weylGauge (untwistedDescentPair j).colsPlus 0 h
        ((A : ℂ) • stdClassSum (stdLevel D.E (Fin D.m)) (f w)) ≤ 1 := by
    simpa [A] using weylGauge_classSum_le_one h (card_classAut_dvd_chosenGroupOrder h_fin le_rfl)
      (c := 1) (f := f w) fun v ↦ by simpa using hf w v
  simpa [A, sq] using
    weylGauge_classSum_le_one h (card_classAut_dvd_chosenGroupOrder h_carrier le_rfl) h_inner

/-- Let `q` = |D.Φ| (natB + offWeight + Δ + m Δ) be the bound on the number of determinants, with
the weights `D.natB`, `D.offWeight` and the gap Δ = `D.gap`. Let `n ≤ (10 m + 1) q`, `n ≤ M` for
M = `D.M`, and `0 < H ≤ (n ^ n) ^ 3`. Let every vector `F w v` have `φ`-conjugate of norm at most
exp(3 x₁) |GL_{3m}(O_E/ϖ²)| √(H² M^{9 (12 m + 1) q}), where x₁ = `D.x₁` is a size parameter of the
data and ϖ² = `D.untwistedModulus 2` is the square of the product of the chosen places. Then the
double class sum of `F`, multiplied by the square of `D.chosenGroupOrder` (a common multiple of the
orders of the stabilisers), has `φ`-conjugate of squared norm at most exp(f m b log² b), for the
number f = `D.f` of infinite places, the weight b = `D.b` and log b = `D.logB`. -/
lemma weylNormSq_stdClassSum_stdClassSum_le {j : D.LiftIndex} {q n : ℕ} {H : ℤ}
    (hq : q = Fintype.card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap))
    (hn : n ≤ (10 * D.m + 1) * q) (hn_le_M : n ≤ D.M) (H_pos : 0 < H)
    (H_le : H ≤ (n ^ n) ^ 3) (φ : ℂ ≃+* ℂ)
    {F : Gf D.E D.CarrierIndex → Gf D.E (Fin D.m) →
      WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ}
    (hF : ∀ (w : Gf D.E D.CarrierIndex) (v : Gf D.E (Fin D.m)),
      √(weylNormSq (φ ∘ F w v)) ≤ rexp D.x₁ * rexp D.x₁ *
        (rexp D.x₁ * card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) *
          √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q)))) :
    weylNormSq (φ ∘ ((D.chosenGroupOrder ^ 2 : ℂ) •
        stdClassSum (stdLevel D.E D.CarrierIndex) fun w : Gf D.E D.CarrierIndex ↦
          stdClassSum (stdLevel D.E (Fin D.m)) (F w))) ≤
      rexp (D.f * D.m * D.b * D.logB ^ 2) := by
  -- Each class sum multiplies the bound by its class number; the rest is numerical.
  have h_sum : √(weylNormSq (φ ∘ stdClassSum (stdLevel D.E D.CarrierIndex)
        fun w : Gf D.E D.CarrierIndex ↦ stdClassSum (stdLevel D.E (Fin D.m)) (F w))) ≤
      Nat.card (StdClasses (stdLevel D.E D.CarrierIndex)) *
        (Nat.card (StdClasses (stdLevel D.E (Fin D.m))) *
        (rexp D.x₁ * rexp D.x₁ *
          (rexp D.x₁ * card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) *
            √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q))))) :=
    sqrt_weylNormSq_classSum_le φ fun w ↦ sqrt_weylNormSq_classSum_le φ (hF w)
  grw (transparency := default) [weylNormSq_comp_smul, (sqrt_le_iff.1 h_sum).2]
  exact firstFactorSize_sq_le_exp hq hn hn_le_M H_pos H_le φ

/-- For 1 ≤ j ≤ m there is one c ≠ 0, independent of i, ϑ and h, such that every vector y = conj
(c · Υ) is integral and small in the sense of `New.Data.IsIntegralAndSmall`: for every prime p that
does not divide `ϑ.normQ`, the product of the norms of the places in `ϑ.Q`, the coordinates of
h⁻¹ · ιₚ(y) are `p`-integral (`New.weylGauge` ≤ 1), and if `ϑ.Q = ∅`, every conjugate φ ∘ y,
φ ∈ Aut(ℂ), has squared norm at most exp(f m b log² b), with the number f = `D.f` of infinite
places, m = `D.m`, the weight b = `D.b` and log b = `D.logB`. -/
lemma exists_isIntegralAndSmall_leftSideSeries (j : D.LiftIndex) :
    ∃ c ≠ (0 : ℂ), ∀ (i : ChoiceIndex j) (ϑ : D.TameChar) (h : Gf D.E (FirstFactorIndex j)),
      IsIntegralAndSmall ϑ j h (star (c • leftSideSeries ϑ j i h)) := by
  -- Write the vector y as a double class sum of terms conj(k₀ · conj k₁ · k₂), three kernels of
  -- definite pairs, each made integral by a constant from `exists_ne_zero_isModKernelScale`;
  -- the last is evaluated on H·`stackedDetProdCoords`. Integrality: move the classes into the
  -- p-integral points and multiply the three bounds. Size: bound each term by duality, count the
  -- classes, via `weylNormSq_stdClassSum_stdClassSum_le`. `q` bounds the total number of
  -- determinants, over the infinite places.
  let q : ℕ := card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap)
  have h_detCount : ∑ τ : D.Φ, card (DetIndex j τ) ≤ q :=
    sum_le_card_nsmul _ _ _ fun τ _ ↦ card_detIndex_le j τ
  -- The degree n ≤ (10 m + 1) q and the denominator 0 < H ≤ n³ⁿ of ζ: by `h_denom`, each
  -- `H • stackedDetProdCoords j i Y l` is homogeneous of degree n, with coefficients in every
  -- subring of ℂ that contains the conjugates of the entries of `Y`.
  obtain ⟨n, hn, H, H_pos, H_le, h_denom⟩ :=
    exists_isHomogeneousOverEntries_smul_stackedDetProdCoords j
  grw [h_detCount] at hn
  have hn_le_M : n ≤ D.M := hn.trans D.nat_le_of_hasLogBound
  -- The constants of the three kernels: by `K₀`, `K₁`, `K₂`, cᵢ times the kernel is integral at
  -- p-integral points and has bounded conjugates.
  obtain ⟨c₀, hc₀, K₀⟩ := exists_ne_zero_isModKernelScale (Fin D.m) D.CarrierIndex D 0
  obtain ⟨c₁, hc₁, K₁⟩ := exists_ne_zero_isModKernelScale (Fin j) (FirstFactorIndex j) D 0
  obtain ⟨c₂, hc₂, K₂⟩ := exists_ne_zero_isModKernelScale (AddedIndex j) (FirstFactorIndex j) D
    n
  obtain ⟨c, hc, h_expand⟩ := exists_star_leftSideSeries_eq_classSum j
  let scale : ℂ := D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ * c
  refine ⟨scale, ?_, ?_⟩
  · simp [scale, H_pos.ne', ne, ← norm_pos_iff, hc, hc₀, hc₁, hc₂]
  intro ⟨u, i⟩ ϑ h
  -- The characters and the data of the kernels; the data are integral away from `ϑ.normQ`.
  let 𝔪 : Modulus D.E := D.twistModulus ϑ 2
  let b' : AutChar D.E := (firstFactorChar ϑ j)⁻¹ * WeilData.upsilonU1 ^ Nat.card
    (FirstFactorIndex j)
  have hb : (firstFactorChar ϑ j).HasWeight (firstFactorCharExp j + -D.liftWeight j ·)
    (D.liftTamePart ϑ j) :=
    inferInstance
  have hb' : b'.HasWeight _ (D.liftTamePart ϑ j)⁻¹ := hb.inv.mul_upsilonU1_pow _
  let Ψ : Matrix (FirstFactorIndex j) (Fin j) 𝔪.ResidueRing → ℂ := fun x ↦
    (conj ∘ Pi.single (inclMatrix 𝔪.ResidueRing (inl ∘ inr ∘ inl)) 1) (𝔪.normNegOne • x)
  have hΨ (x : Matrix (FirstFactorIndex j) (Fin j) 𝔪.ResidueRing) :
    Ψ x ∈ Seesaw.integralAway ϑ.normQ := by
    simp [Ψ, apply_ite, Pi.single_apply]
  have h𝔪 : ↑(ϑ.normQ * D.M ^ 2) ∈ 𝔪.ideal := normQ_mul_M_pow_mem_modulus
  -- The kernels: `k₀`, `k₁` with their constants, and `θ w` as a linear map on polynomials.
  let k₀ (v : Gf D.E (Fin D.m)) (w : Gf D.E D.CarrierIndex) : ℂ :=
    c₀ * modKernelStdSpace (stdSpace D.E (Fin D.m)) (twistedChiMPow ϑ j) 1 (unitModulus D.E) 1 1
      (1, v)
      w
  let k₁ : ℂ := c₁ * modKernelStdSpace (stdSpace D.E (Fin j)) 1 b' 𝔪 Ψ 1 (1, 1) h
  let θ (w : Gf D.E D.CarrierIndex) : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ →ₗ[ℂ]
    ℂ :=
    modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
      (firstFactorChar ϑ j)
      (firstFactorChar ϑ j) 𝔪 (1, U.blockSumOne (1, U.blockSumOne (i.classRep, w))) (1, h)
      (addedDatum ϑ j u)
  have hy : star (scale • leftSideSeries ϑ j (u, i) h) =
      (D.chosenGroupOrder ^ 2 : ℂ) •
        stdClassSum (stdLevel D.E D.CarrierIndex) fun w ↦
          stdClassSum (stdLevel D.E (Fin D.m)) fun v ↦
          star ((k₀ v w * conj k₁) • c₂ • θ w ∘ (H • stackedDetProdCoords j i (D.shortRows i))) :=
    h_expand c₀ c₁ c₂ H u i ϑ h
  rw [hy]
  refine ⟨fun p _ _ hp ↦ ?_, fun hQ_empty φ ↦ ?_⟩
  · -- Integrality of each term of the double class sum.
    refine weylGauge_stdClassSum_stdClassSum_le_one h fun w v ↦ ?_
    -- The vector is a complex conjugate, so its factors are read at the place ι = `ιₚ ∘ conj`.
    let ι : ℂ →+* ℂ_[p] := ιₚ.comp conj
    have int₀ : ‖ι (k₀ v w)‖ ≤ 1 :=
      let _ : PadicPlace p := ⟨ι⟩
      norm_mul_modKernelStdSpace_twistedChiMPow_le_one K₀ v w
    have int₁ : ‖ιₚ k₁‖ ≤ 1 := norm_mul_modKernelStdSpace_one_le_one K₁ hb' h𝔪 hΨ hp h
    have gauge₂ : weylGauge (untwistedDescentPair j).colsPlus 0 h
        (star (c₂ • θ w ∘ (H • stackedDetProdCoords j i (D.shortRows i)))) ≤ 1 := by
      refine weylGauge_modKernelBilin_stackedDetProdCoords_le_one j i _ c₂ H
        (fun g' hg' h' hh' Y hY l ↦ ?_) w h
      let _ : PadicPlace p := ⟨ι⟩
      exact K₂.norm_le_one hb hb h𝔪 (addedDatum_mem_integralAway j u · ϑ.normQ)
        (isHomogeneous_iff_aeval_smul_X.2 (h_denom i Y l).aeval_smul_X) hp hg' hh'
        ((h_denom i Y l).mem_range _ hY)
    rw [star_smul, weylGauge_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans gauge₂
    simpa [ι] using (mul_le_of_le_one_left (norm_nonneg _) int₀).trans int₁
  · -- Size. With σ = φ ∘ conj, bound the σ-conjugates of the three kernels.
    let σ : ℂ ≃+* ℂ := starRingAut.trans φ
    have h_level : ϑ.normQ = 1 := by simp [hQ_empty]
    rw [h_level, one_mul] at h𝔪
    obtain ⟨hm, h_carrier, hj, h_first, h_added⟩ := card_le_gap j
    have size₀ (v : Gf D.E (Fin D.m)) (w : Gf D.E D.CarrierIndex) : ‖σ (k₀ v w)‖ ≤ rexp D.x₁ := by
      simpa [k₀] using K₀.norm_map_le hm h_carrier (Nat.zero_le _) (twistedChiMPow_hasWeight ϑ j)
        .one
        (𝔪 := unitModulus D.E) (Ψ := 1) (A := 1) (B := 1) Submodule.mem_top (by simp)
        (isHomogeneous_one _ _) σ (by simp) v w
    have size₁ : ‖σ (conj k₁)‖ ≤ rexp D.x₁ := by
      simpa [k₁] using K₁.norm_map_le hj h_first (Nat.zero_le _) .one hb' h𝔪 (Ψ := Ψ) (A := 1)
        (B := 1) (by simp [Ψ, apply_ite, ite_apply, Pi.single_apply]) (isHomogeneous_one _ _)
        (starRingAut.trans σ) (by simp) 1 h
    -- N bounds the datum `addedDatum`, and B the vector H·`stackedDetProdCoords` at small points.
    let N : ℕ := card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing)
    let B : ℝ := √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q))
    -- By duality it is enough to bound the kernel at every Q that is small at the small points.
    refine weylNormSq_stdClassSum_stdClassSum_le rfl hn hn_le_M H_pos H_le φ fun w v ↦
      sqrt_weylNormSq_comp_le_of_eval_le σ ((k₀ v w * conj k₁) • c₂ • θ w)
        (S := {z | ∀ x, ‖σ (z x)‖ ≤ D.M ^ 4})
        (fun l ↦ isHomogeneous_iff_aeval_smul_X.2 (h_denom i (D.shortRows i) l).aeval_smul_X)
        (fun z hz ↦ sqrt_weylNormSq_smul_eval_stackedDetProdCoords_le j i h_detCount H σ hz)
        fun Q hQ_hom hQ_le ↦ ?_
    have size₂ : ‖σ (c₂ * θ w Q)‖ ≤ rexp D.x₁ * N * B :=
      K₂.norm_map_le h_added h_first hn_le_M hb hb h𝔪 (norm_map_addedDatum_le j u) hQ_hom σ hQ_le
        _ h
    simpa [mul_assoc] using norm_mul_le_of_le (norm_mul_le_of_le (size₀ v w) size₁) size₂

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ThreeExchanges
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Three exchanges: the carrier, the third exchange and its left side as a theta series

The exchange identity (`New.Rows.exists_mul_stdClassSum_eq_integral_modKernel`) is applied three
times, until only a number is left of the twist. The first two exchanges evaluate a class sum of
twisted square kernels on the space S of signature (2m, m) as a multiple of the carrier φ° =
`New.Rows.carrierForm`, the theta lift of the constant function 1 from the definite group U(0, m) to
U(S). The third exchange equates a multiple of a double class sum of kernels with 𝖥_i =
`New.Data.choiceFn j i`, the function on U(W_j) given by the integral of the carrier against a theta
kernel. The modulus of the product of the three constants is given by the product Γ_j of Hecke
values at three pairs (ν, z) of a character and an integer.

Letters: the twist is ϑ, υ = `upsilonU1` is the splitting character on U(1), and I_m = E^m is the
standard definite space of rank m.

## Main definitions and results

* `New.Data.exchangePair`: three pairs for each `1 ≤ j ≤ m`, indexed by `none` and the two signs.
* `New.Data.heckeValueProd`: the product `Γ_j` of the values `Exchange.lValueProd` at the inverses
  of the characters of these pairs, twisted by a tame character or its inverse. It is not divided by
  its value at the trivial twist.
* `New.Rows.exists_mul_stdClassSum_eq_carrierForm`, from the first two exchanges: for even `m` and a
  character c of weight 0 that is tame for (𝔪, χ), the carrier is a constant γ of known size times a
  class sum of `New.Rows.carrierCoeff` times a theta kernel twisted by χ∘det.
* `New.Rows.carrierForm_mem_rapidOfLevel_and_isAdelicHol`: for even `m`, if there is a tame
  character of weight 0, the carrier lies in `New.Rows.rapidOfLevel` for every level. So it has full
  level and is rapidly decreasing. It is also holomorphic.
* `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn`,
  `New.Data.thirdExchangeLeftSide_eq_kernelClassSum`: a number times a double class sum of kernels
  is 𝖥_i, and this double sum is a theta series on U(W_j).

Notions from other files:
* `New.Data.chiM`, `New.Data.chiMLocal`: a fixed character χ of U(1)(𝔸) of weight 0 and its tame
  part ω, which is trivial off the chosen places and has order greater than 8m at each of them.
* `New.Data.goodForms`: The good forms on V: the image of the idempotent e₀ of ℂ[𝖦] acting on forms
  of principal level at the chosen places above p₀ and p₁.
* `New.Data.signsW`: Signs ±1 on the indices i in `New.Data.RowIndex` for W_j: −1 when
  `New.Data.basisNumber`(i) ≥ `New.Data.posRank` j, and +1 otherwise.
* `New.Rows.IsAdelicHol`: For every adelic g, the function h ↦ F(g·(h,1)) on the archimedean group
  is holomorphic of the given weight for the given order (`New.IsHolOfWeight`).
* `New.Data.kernelWeight`: The weight `New.staircaseWeight` on W_j for the pair (W_j, V°).

## Relation to the literature

The twisted theta kernel of an indefinite and a definite unitary group of equal rank, summed against
an explicit form, is a non-zero multiple of one fixed non-zero holomorphic, rapidly decreasing form
of level one, for even m. The factor has modulus given by Hecke L-values, so the twist survives only
as a number. Non-vanishing and holomorphy of the stable-range theta lift of a character are known in
the literature. Related work: J.-S. Li, Non-vanishing theorems for the cohomology of certain
arithmetic quotients, 1992; Gan–Qiu–Takeda, The regularized Siegel–Weil formula, 2014; T. Yang,
Theta liftings and Hecke L-functions, 1997.

The theta kernel of two definite unitary groups of the same even rank 2e with determinant data,
summed over the classes of one group, is a non-zero constant whose modulus, up to a fixed factor and
conductor norms, is a product of Hecke L-values at 1,…,e. This is the first step in turning the
twist into a number. It is Rallis's formula at equal rank 2e for a character, whose central value
folds by the functional equation into Hecke L-values at 1,…,e and a conductor power, with the
ramified local data computed explicitly. Related work: Yamana, L-functions and theta correspondence
for classical groups, 2014; C. Li, Geometric and arithmetic theta correspondences (§2.4–2.5), 2024;
Yang, Theta liftings and Hecke L-functions, 1997.

See `New.OneLift.ComparisonOperator.FirstFactors` and `New.OneLift.ComparisonOperator.ProductsSpan`
for related work.
-/

noncomputable section

/-!
## Pairs (ν, z) of the three exchanges and the products Γ_j of Hecke values

A pair (`New.Data.CriticalPair`) consists of a character `ν` of `U(1)(𝔸)` of weight `-c` whose tame
part `ψ` is trivial off the chosen places, and an integer `1 ≤ z ≤ t`, with `z ≤ c v ≤ 4 b` at every
infinite place `v`.
-/

namespace New.Data

open _root_.GRHReadable.New.WeilData

variable {P : Parameters} (D : Data P)

variable {D} (j : D.LiftIndex)

/-- For a lift index `j`, let `n = j + (t - 11 m - 1) / 2`; this is the exponent of the splitting
character `υ` in the character `ν_j = μ_j⁰ υ ^ n` of `exchangePair`. At every infinite place `v`,
the weight `D.liftWeight j v` of the `j`-th lift is at least `n + D.mainPairPoint`. -/
lemma exponent_add_mainPairPoint_le_liftWeight (v : D.Φ) :
    j + (D.t - 11 * D.m - 1) / 2 + D.mainPairPoint ≤ D.liftWeight j v := by
  obtain ⟨j, -, hj_le⟩ := j
  have hm_le : 100 * D.m ≤ D.k := D.hundred_mul_m_le_k
  have h_w : D.k + D.t + 1 ≤ D.liftWeight j v := D.k_add_t_add_one_le_liftWeight j v
  grind [mainPairPoint]

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.GluingMaps
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.star_mem_placesAbove
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.DescentPair end GRHReadable.New.DescentPair
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The first factors and the gluing maps

The first factors `φ″_{ϑ,i}` on `V″` are integral away from `Q` and small for `ϑ = 1`, and their
theta series satisfy `c′_ϑ Ξ_{ϑ,i} = c″ 𝖥_i` with functions `𝖥_i` that do not depend on the twist.
Gluing them to forms on `V°` gives the map `glue_ϑ` to forms on `V_j`. Its adjoint, the period,
satisfies `c′_ϑ glue_ϑ* Θ_{j,ϑ} = Θ°`, where `Θ°` does not depend on the twist and is injective,
because products span. The map `glue_ϑ` keeps integrality away from `Q`, is short for `ϑ = 1`, and
takes the image of `Θ°` to forms orthogonal to the false lifts. The comparison operator, an integer
multiple of `glue_ϑ glue_ϑ*`, is built from it in `New.OneLift.LiftVolumeHeight`.

In the code `φ″` is `firstFactor`, `Ξ` is `firstFactorPairing`, `𝖥` is `choiceFn`, `glue_ϑ` is
`glue j ϑ` and `Θ°` is `periodLift`. The integer `M` is `D.M`, its factor `ϖ` is `D.piM`, and `Q` is
the set of places of the twist `ϑ`.

Notions from other files:
* `descentPair ϑ j`: the spaces `W_j` and `V_j` with the characters and levels for the twist `ϑ`;
  `untwistedDescentPair j` is its untwisted form. The diagram of the values of the forms on `V″` is
  `μ⁺` (`colsPlus`), that on `V°` is `μ⁻` (`colsMinus`).
* `ChoiceIndex j`: the choices `i`, each a matrix `Λ` with a class `h♭` and constant rows.
* `FirstFactorIndex j` indexes the basis of `V″`, `D.SecondFactorIndex` that of `V°`, and
  `D.SecondFactorClasses` is the set of classes of `U(V°)` at the level `J (ϖ²)`.
* `goodLift ϑ j`: the theta lift `Θ_{j,ϑ}` from good forms on `W_j` to forms on `V_j`.
* `normalizedDescent`: the descent, which sends a form on `V_j` to a function on `U(W_j)` by pairing
  it with the theta kernel over the classes of `U(V_j)`.
* `weylGauge`, `weylNormSq`: the gauge at a place over `l` and the squared norm of a vector in a
  representation given by a diagram.

## Relation to the literature

Integral forms pairing with a lift to an explicit L-value (pullback, seesaw) are known in the
literature in low rank.

Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; Y.-S. Lee,
Hida family of theta lift from U(1) to definite U(2), 2024; Prasanna, Integrality of a ratio of
Petersson norms and level-lowering congruences, 2006.
-/

noncomputable section

namespace New.Rows

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ComplexConjugate _root_.GRHReadable.New.Data _root_.GRHReadable.New.WeilData _root_.Submodule _root_.Function.Embedding _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

open _root_.LinearMap _root_.Fintype _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.New.DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

/-! ### Tuples of forms on `V°`, the splitting and the lattices -/

variable (ϑ : D.Twist)

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- The lattice `L_Λ` of a choice `i` with matrix `Λ = i.1`, given by the matrix `𝗀` (the field
`point`) of a basis. It is chosen once, for the trivial twist, and read as a lattice for the twist
`ϑ`. -/
def glueLattice (i : ChoiceIndex j) : DividedLattice (D.descentPair ϑ j) :=
  { ((splittingV j 1).exists_isGlued i.1).choose with }

/-! ### The first factors -/

/-- The constant `c″ ≠ 0` that makes the vectors `c″ Υ_{ϑ,i} (h)` integral away from `Q`, and small
for `ϑ = 1`. Here `Υ_{ϑ,i}` is `leftSideSeries`, a theta kernel times a class sum of theta kernels
formed from the choice `i`. The constant depends neither on the twist nor on the choice. -/
def firstFactorScale : ℂ := (exists_isIntegralAndSmall_leftSideSeries j).choose

/-- The first factor `φ″_{ϑ,i}`, the complex conjugate of `c″ Υ_{ϑ,i}`, where `Υ_{ϑ,i}`
(`leftSideSeries`) is a function on the finite points of `U(V″)` and `c″ = firstFactorScale j`. -/
def firstFactor (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) :
    WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ :=
  star (firstFactorScale j • leftSideSeries ϑ j i h)

/-! ### The gluing map and the slices of lifts -/

set_option backward.isDefEq.respectTransparency false in
/-- The gluing map `glue_ϑ`. For `ζ` in the copy `i` of the forms on `V°` it is `M ^ l₁` times the
sum, over the classes `h` of level `J_Λ` and `h°` of level `J (ϖ²)`, of the forms supported on the
class of `(h, h°) 𝗀` formed from the product vector `φ″ (h) · ζ (h°)` (`productForm`). Here `𝗀`
is the matrix of `glueLattice j ϑ i`, `M = D.M`, and `l₁` is
`DividedSplitting.denominatorExponent`, the exponent that repays the denominators of `𝗀`. -/
@[simps -isSimp] def glue : FormTuples j →ₗ[ℂ] (D.descentPair ϑ j).FormV where
  toFun ζ := (D.M ^ (splittingV j ϑ).denominatorExponent : ℂ) • ∑ b :
    ChoiceIndex j × D.SecondFactorClasses,
    stdClassSum (gluingLevel j ϑ b.1.1) fun h : Gf D.E (FirstFactorIndex j) ↦
      (splittingV j ϑ).productForm (glueLattice j ϑ b.1) (h, b.2.out) (firstFactor j ϑ b.1 h) (ζ b)
  map_add' := by
    simp [↓classAut_gluingLevel_eq_bot, classSum, ↓finsum_eq_sum_of_fintype, sum_add_distrib]
  map_smul' a := by
    simp [↓classAut_gluingLevel_eq_bot, smul_comm a, ← smul_sum, classSum,
      ↓finsum_eq_sum_of_fintype]

/-! ### Integrality and size of the gluing map -/

/-! ### Periods of false lifts -/

/-! ### The map `Θ°`, the seesaw identity and the false lifts -/

/-! ### Injectivity of `Θ°` -/

end New.Rows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.ChainDatumExpansion
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.TensorChain end GRHReadable.New.TensorChain
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Two invariant sums of translates attached to a chain datum

A chain datum `Ψ` has a plain tensor `φ♭` and a glued tensor `Glue φ♭`, and the latter is jointly
invariant. Expanding the gluing writes `Glue φ♭` as a double sum of translates of the vacuum
(`IsChainDatum.gluedTensor_eq_sum_translates`), and collecting its terms gives a weak chain datum
(`IsChainDatum.exists_isWeakChainDatum_compositeLift_eq`); this serves for sums of norms and for the
primes `p ≠ N`. The projection on vacua above `N` takes `Glue φ♭` to `φ♭`, so `φ♭` is jointly
invariant too (`IsChainDatum.isWeakChainDatum`); this serves for `p = N`.

Notions from other files:
* `D : Data P`: a CM field `E` with `f` infinite places, spaces `X_0, …, X_m` over it in a chain of
  `m` theta lifts, `X_j` of rank `n_j`, and a prime level `N = π π̄` with `π = D.piN`.
* `D.piNPlaces`: the places `w ∣ π`.
* `D.X j = D.InitIndex j ⊕ Unit`: the basis indices of `X_j`; the last one is the `Unit` summand.
* A tuple of translations `t`: a finite adelic matrix `t j` for each `j`, with rows indexed by
  `X_{j+1}` and columns by `X_j`. It is admissible for `q` if each `t j`, times the conjugate of
  `D.piM`, is integral at the places prime to `q`.
* `D.translateDatum t j`: the integral vacuum of `Hom(X_j, X_{j+1})` translated by the matrix `t j`.
* `D.gluedDoubleLiftDatum v i`: the gluing, the sum over `y` modulo `N` of the translates of
  `v (2 i) ⊗ v (2 i + 1)` by the last column `-y / N` and the last row `-ȳ / N`.
* `plainTensor Ψ`, `gluedTensor Ψ`: the tensors `φ♭ = ∑ x, Ψ x • ⊗ⱼ translateDatum x j` and
  `Glue φ♭`.
* `IsAdmissibleCombination v A q d p B z`: `z = ∑ x, r x • v x` with `r` supported in `A`, each
  `d * r x` integral away from `q` and, if `p` holds, all conjugates of `r` of `ℓ¹`-norm at most
  `B`.
* `IsChainDatum ϑ Ψ`, `IsWeakChainDatum ϑ Ψ`: admissible coefficients whose glued, respectively
  plain, tensor is jointly invariant under the levels `D.levelX j`; the conditions on support and
  sum of norms are weaker for a weak chain datum.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

namespace New.Data

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space _root_.GRHReadable.New.TensorChain

variable {P : Parameters} (D : Data P)

/-- Let `ϑ` be a tame character and `ϑ.normQ = q` the product of the norms of the places in its
finite set `ϑ.Q`. Let the tuple of translations `t` be admissible for `q`: each matrix `t j`, times
the conjugate of `D.piM`, is integral at the places prime to `q`. Then the projection on the vacuum
at the places of `D.piNPlaces` and their conjugates fixes the translate `D.translateDatum t j` of
the integral vacuum by `t j`. -/
lemma vacuumProjFinPart_translateDatum (ϑ : D.TameChar) {t : D.Translations}
    (ht : t ∈ D.admissibleTranslations ϑ.normQ) (j : ℕ) :
    vacuumProjFinPart (D.homX j) D.piNPlaces (D.translateDatum t j) = D.translateDatum t j := by
  -- `t j` is integral above `N`: these places are not chosen and do not divide the modulus.
  refine Subtype.ext (D.projOn_translateDatum
    (D.mem_integralAfter_of_mem_admissibleTranslations ht fun w hw ↦ ?_))
  have hN : ↑D.N ∈ w.asIdeal := by simpa [D.isSplitLevel_piNPlaces.natCast_mem_iff] using hw
  exact ⟨ϑ.normQ_notMem_of_N_mem hN, .inr (D.not_isChosen_of_N_mem hN).right⟩

/-- Let `t` be a tuple of translations that is admissible for `ϑ.normQ`, the product of the norms of
the places in the set of the tame character `ϑ`. Gluing the `i`-th double lift means summing, over
the vectors `y` on `X_{2i+1}` of classes modulo `N` at each place `w ∣ π`, the translates of
`translateDatum t (2 i) ⊗ translateDatum t (2 i + 1)` by the last column `-y / N` and the last row
`-ȳ / N`. The projection on the vacuum at the places above `N`, applied to both factors of this sum
`D.gluedDoubleLiftDatum`, keeps only the term `y = 0`, so it undoes the gluing. -/
lemma vacuumProjFinPart_gluedDoubleLiftDatum (ϑ : D.TameChar) {t : D.Translations}
    (ht : t ∈ D.admissibleTranslations ϑ.normQ) (i : ℕ) :
    map (vacuumProjFinPart (D.homX (2 * i)) D.piNPlaces)
      (vacuumProjFinPart (D.homX (2 * i + 1)) D.piNPlaces)
        (D.gluedDoubleLiftDatum (D.translateDatum t) i) =
      D.translateDatum t (2 * i) ⊗ₜ D.translateDatum t (2 * i + 1) := by
  classical
  -- The projection keeps a further translate by `y` if `y` is integral above `N`, else kills it.
  have h_proj (j : ℕ) (y : D.X (j + 1) × D.X j → 𝔸f D.E) :
      vacuumProjFinPart (D.homX j) D.piNPlaces
        (heisenbergFinPart (D.homX j) y (D.translateDatum t j)) =
        boxIndicator (D.X (j + 1) × D.X j) (D.piNPlaces : Set (FinPlace D.E)).conjClosure y •
          heisenbergFinPart (D.homX j) y (D.translateDatum t j) :=
    Subtype.ext (projOn_finHeisenbergOp _
      (Subtype.ext_iff.1 (D.vacuumProjFinPart_translateDatum ϑ ht j)) y)
  simp only [gluedDoubleLiftDatum, doubleLiftGluing, LinearMap.sum_apply, map_sum, map_tmul, h_proj]
  rw [Fintype.sum_eq_single 0]
  · unfold poleColumn poleRow
    simp [← Pi.zero_def, residueOverN, heisenbergFinPart, LinearMap.restrict_apply,
      finHeisenbergOp, stdLattice.semichar]
  · exact fun y hy ↦ by simp [mt D.eq_zero_of_poleColumn_mem_integralBox hy]

variable {D}

/-- Every chain datum `Ψ` has a weak chain datum `Ψ'`, obtained by expanding the gluing, such that
on every source form `φ` (a form on `X_0` of level `D.levelX 0`) the two composite lifts agree:
`compositeLift ϑ Ψ φ`, which lifts `φ` through the double lifts with the glued tensor of `Ψ` as data
and restricts the result from `X_m` to its subspace `Y_m`, equals `restrictedChain ϑ Ψ' φ`, the
combination `Ψ'` of chains of `m` single lifts, restricted in the same way. -/
lemma IsChainDatum.exists_isWeakChainDatum_compositeLift_eq {ϑ : D.Twist}
    {Ψ : D.Translations →₀ ℂ} (hΨ : IsChainDatum ϑ Ψ) :
    ∃ Ψ' : D.Translations →₀ ℂ, IsWeakChainDatum ϑ Ψ' ∧
      ∀ φ : D.SourceForm, compositeLift ϑ Ψ φ = restrictedChain ϑ Ψ' φ := by
  classical
  -- The glued tensor is a combination, with coefficients `Ψ`, of the sums over the classes `y`.
  have h_outer : IsAdmissibleCombination
      (fun x : D.Translations ↦ ∑ y : D.GluingClasses, D.ungluedVacuum (x + gluingTuple y))
      (D.admissibleTranslations ϑ.normQ ∩ D.supportedTranslations (D.M * ϑ.normQ))
      ϑ.normQ 1 (ϑ.Q = ∅) (D.M ^ (3 * D.f * D.m * D.n D.m ^ 2)) (gluedTensor Ψ) :=
    ⟨Ψ, hΨ.toIsAdmissibleCoeffs, hΨ.gluedTensor_eq_sum_translates.left⟩
  have h_size : (D.M ^ (3 * D.f * D.m * D.n D.m ^ 2) * D.N ^ (D.f * D.m * D.n D.m) : ℝ) ≤
      Real.exp (D.x ^ 60) := Real.le_exp_of_log_le D.le_of_hasLogBound
  obtain ⟨Ψ', h_adm, h_sum⟩ : IsAdmissibleCombination D.ungluedVacuum
      (D.admissibleTranslations (ϑ.normQ * D.N)) ϑ.normQ 1 (ϑ.Q = ∅)
      (Real.exp (D.x ^ 60)) (gluedTensor Ψ) :=
    h_outer.bind 1 (D.N ^ (D.f * D.m * D.n D.m))
      (fun x hx ↦ isAdmissibleCombination_sum_ungluedVacuum (Set.inter_subset_left hx) (ϑ.Q = ∅))
      (by simp) fun _ ↦ by simpa using h_size
  have h_eq : gluedTensor Ψ = plainTensor Ψ' := by rw [h_sum, plainTensor_eq_sum_ungluedVacuum]
  have h_inv : (plainTensor Ψ').IsInvariant ϑ := by simpa [← h_eq] using hΨ.isInvariant
  refine ⟨Ψ', ⟨h_adm, isJointlyInvariant_of_plainTensor h_inv⟩, fun φ ↦ ?_⟩
  have h_chain : chainOfTensor ϑ φ (plainTensor Ψ') =
      chainCombination ϑ Ψ' D.translateDatum (2 * (D.ϱ + 1)) φ := by
    simp [plainTensor, chain, Finsupp.sum, compUpTo_liftInPairs_tmul]
  rw [compositeLift, h_eq, h_chain]
  exact restrictToYOfEq_apply _ fun j ↦ chainCombination ϑ Ψ' D.translateDatum j φ

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Twist.LongForms
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theorem C: integral forms are long

The main result `New.Data.integral_forms_long` bounds from below the covolume plus twice the index
of a family of target forms that spans almost all of the target. The target forms are a twisted
lattice, and the bound follows from `New.TwistedLattice.covolume_add_index_nonneg` with four inputs:
auxiliary forms that complete a family to a basis, a family of twists `ξ_ι`, the injectivity of the
lifts `Θ_ξ`, and the height of `Z(1) / Z(ξ_ι)`.

In comments, `d` is the dimension `D.targetDim` of the target `D.targetForms`, the space of good
forms on `Y₀ = D.spaceY 0`. The letters `x, x₁, b, a, m, k, t, f` are the numbers `D.x`, `D.x₁`, …
of the data `D`; inequalities between them come from `New.Data.le_of_hasLogBound`.

Notions from other files:
* `D.targetLattice`: the target forms as a twisted lattice, with the lifts `Θ_ξ = D.Θ ξ` indexed by
  the `m`-fold twists `ξ`; the modulus `Q(ξ)` has norm `ξ.normQ`.
* `D.chainDeterminant ξ` is `Z(ξ) = det (Θ_ξ* Θ_ξ)`, and `D.liftDeterminant ξ j` is `Z_j(ξ ^ j)`,
  the same determinant for the `j`-th single lift.
* `HeightLe c y`: the family `y` of complex numbers, one for each pair `ι` of a prime `l` and an
  isomorphism `ℂ ≃ ℚ̄_l` (`PrimePadicIso`), has height at most `c`.
* `D.HasSmallRatios θ`: the `m`-fold twists `ξ_ι = θ ι` have `Nm Q(ξ_ι)` prime to the prime of `ι`
  and inverse ratios of Hecke values of height at most `x₁`.
-/

namespace New.Data

open _root_.Submodule _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.LinearMap

variable {P : Parameters} {D : Data P}

/-! ### Auxiliary forms -/

variable (D) in
/-- A target form `y` is auxiliary for the scalars `γ ϑ`, one for each `m`-fold twist `ϑ`, if its
lifts `γ ϑ • D.Θ ϑ y` are integral at primes not dividing `ϑ.normQ` and every conjugate of its lift
`D.Θ 1 y` has squared norm at most `exp (2 x₁² b²)`. -/
structure IsAuxiliaryForm (γ : D.MFoldTwist → ℂ) (y : D.targetForms) : Prop where
  /-- The form `γ ϑ • Θ_ϑ y` is integral at `ι : ℂ ≃ ℚ̄_l` whenever the norm `ϑ.normQ` of the
  modulus of `ϑ` is prime to `l = ι.1`. -/
  smul_lift_mem_integralForms (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
    (hϑ : Nat.Coprime ι.1 ϑ.normQ) : γ ϑ • D.Θ ϑ y ∈ integralForms ι.place
  /-- The conjugate of `Θ₁ y` by each automorphism `σ` of `ℂ` has squared norm at most
  `exp (2 x₁² b²)`. -/
  normSqAt_lift_le (σ : ℂ ≃+* ℂ) : (D.Θ 1 y).normSqAt σ ≤ exp (2 * D.x₁ ^ 2 * D.b ^ 2)

/-! ### The inverse ratio -/

/-! ### The lower bound -/

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.ValuationAtNonSplitPrimes
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Kernel end GRHReadable.New.Kernel
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Valuations of lifts at non-split primes

This file concerns a non-split prime `p`, for a p-adic place of ℂ. Fix a marked set `Λ` of primes
of `D.E` above `p` (`New.Data.IsMarked`), and write 𝔯 = `D.ceilLogLifts p`. For a weak chain datum
`Ψ` for a twist `ϑ` of level prime to `p`, this file moves Hecke operators at `Λ` from the source
onto the data of the lifts, where each term is a lift evaluated at a neighbor. It then bounds the
gauge of the restricted chain on the image of powers of the scaled Hecke operators.

## Main definitions and results

* `New.Data.IsMarked.ω_ofSplitPlaces_mem_raises`: the bound for one lift evaluated at a neighbor.
* `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_smul`: at a prime of `Λ` of norm
  `q = z ^ 2`, with t = `D.t`, the operator `z ^ ((t + 1) i) * q ^ i.choose 2 • T_i` passes through
  one lift as an integral combination of the Hecke operators `T_{i'}` with i' ≤ i.
* `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_pow_smul`: so for i ≤ 𝔯 the same holds
  with the factor `p ^ (f 𝔯 t)`, where f = `D.f`.
* `New.Data.IsWeakChainDatum.exists_sum_heckeSplit_chain_eq_pow_smul`: the iteration of this over
  the lifts of the chain.
* `New.Data.IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator`: the operators
  `New.Data.IsMarked.scaledHeckeOperator` are moved onto the data of the lifts, with a bound on the
  changed data that involves `New.Data.liftLoss`.
* `New.Data.IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow`: the bound on the gauge of
  `New.Data.restrictedChain` on the image of the `m`-th power of the product of the operators
  `New.Data.IsMarked.scaledHeckeOperator`.

Notions from other files:
* `New.Data.N`: The level: a chosen prime N ≡ 1 mod q₂² with log N ∈ [λ, λ + √(log b)], where
  λ = `New.Data.logLevelTarget`.
* `New.Data.liftKernel`: The theta kernel of the lift from forms on X_j (`New.Data.FormX`) to forms
  on X_{j+1}. The finite unitary groups of X_j and X_{j+1} act on its data by ω.
* `New.chain`, `New.doubleLiftChain`, `New.TensorChain.lift`: The chain of theta lifts with data
  Φ_0, Φ_1, …, the same chain taken in pairs with data in S_{2i} ⊗ S_{2i+1}, and the chain with a
  tensor of data.
* `New.Data.IsMarked`: Λ is disjoint from its conjugate, each prime of Λ is induced by an a-place,
  and p is an exceptional non-split prime below the bound x₁.

## Relation to the literature

See `New.UpperBound.Divisibility.ValuationAtLevel` for related work.
-/

/-! ## One lift, evaluated at a neighbor -/

namespace New.Data

variable {P : Parameters} {D : Data P} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

open _root_.Fact _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.Polynomial _root_.Real.Polynomial _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.New.Gf _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.Kernel

/-- At a non-split prime `p` (`χ_K(p) ≠ 1`), a standard datum `φ` of level one for the kernel
`D.liftKernel ϑ j` of the lift from `X_j` to `X_{j+1}` multiplies `p`-adic gauges by at most
`p ^ (-D.divisibilityBound p j ∅)`. That is, it raises valuations by the divisibility bound for the
empty set of places. -/
lemma mem_raises_neg_divisibilityBound (D : Data P) (hp_nonsplit : chiK P.d p ≠ 1) (ϑ : D.Twist)
    {j : ℕ} {φ : (D.homX j).finitePart} (hφ : φ.val ∈ standardData (D.homX j) 1) :
    φ ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ (-D.divisibilityBound p j ∅)) := by
  have h_exponent : D.divisibilityBound p j ∅ =
      predictedDivisibility P.d p (P.partner D.towerExp p) D.columnCount (D.n (j + 1)) -
        D.f * D.n (j + 1) ^ 3 * (1 + logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ)) := by
    simp [divisibilityBound, eraseHeightOne_empty]
  simp_rw [h_exponent, ← card_X]
  exact mem_raises_predictedDivisibility hp_nonsplit norm_star_piMBar_le_one hφ

/-- **One lift, evaluated at a neighbor.** Let `Λ` be a marked set of primes of the CM field
`E = D.E` above `p`, and let `ϑ` be a twist. The finite adelic unitary groups of the definite spaces
`X_j` and `X_{j+1}` act by the twisted Weil action `ω` on the data of the theta lift
`D.liftKernel ϑ j` from forms on `X_j` to forms on `X_{j+1}`. Let `φ` be a standard datum of level
one: a `p`-integral combination of translates of the integral vacuum by points integral above `p`.
Let the component of `g` at each `l ∈ Λ` lie in the double coset `basicDoubleCoset` of
`diag(ϖ 1_i, 1)` for some `i ≤ 𝔯`, with `𝔯 = D.ceilLogLifts p`, the least exponent with `m ≤ p ^ 𝔯`
for `m = D.m` the number of lifts. Then the kernel of the datum `ω (1, g) φ` multiplies `p`-adic
gauges of weight vectors by at most `p ^ (∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j)`
(`Kernel.raises`). Here `heckeScalingExponent l` is `D.a` times the number of places in `D.aPlaces`
that induce `l`, and `liftLoss Λ j` is `𝔯` times the number of columns of height below `n_{j+1}` and
different from one at the places inducing a prime of `Λ`, less `D.divisibilityBound`. -/
lemma IsMarked.ω_ofSplitPlaces_mem_raises (hΛ : D.IsMarked Λ) (ϑ : D.Twist) {j : ℕ}
    {φ : (D.homX j).finitePart} (hφ : φ.val ∈ standardData (D.homX j) 1)
    {g : (l : Λ) → GL (D.X (j + 1)) (LocField l.val)}
    (hg : ∀ l : Λ, ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset (D.X (j + 1)) l.val i) :
    (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem g) φ ∈
      (D.liftKernel ϑ j).raises 1 1 (p ^ (∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j)) := by
  -- Up to integral elements `g` is diagonal, so it suffices to bound the jets weighted by its
  -- entries. The count with charges bounds the jets, and the rest is counted by boxes.
  classical
  have hp_pos : 0 < (p : ℝ) := mod_cast hp.1.pos
  obtain ⟨J, u, v, hJ, hu, hv, rfl⟩ : ∃ (J : FinPlace D.E → Finset (D.X (j + 1)))
      (u v : (l : Λ) → GL (D.X (j + 1)) (LocField l.val)),
      (∀ l ∈ Λ, #(J l) ≤ D.ceilLogLifts p) ∧ (∀ l : Λ, u l ∈ localIntGL (D.X (j + 1)) l.val) ∧
      (∀ l : Λ, v l ∈ localIntGL (D.X (j + 1)) l.val) ∧ g = u * neighborDiagonal p Λ J * v :=
    hΛ.exists_eq_mul_neighborDiagonal_mul hg
  have hu_int : ofSplitPlaces hΛ.star_notMem u ∈ integralAbove (D.X (j + 1)) p :=
    stdLevel_le_localLevel (by rwa [ofSplitPlaces_mem_stdLevel])
  have hv_int : ofSplitPlaces hΛ.star_notMem v ∈ integralAbove (D.X (j + 1)) p :=
    stdLevel_le_localLevel (by rwa [ofSplitPlaces_mem_stdLevel])
  rw [map_mul, map_mul]
  refine omega_mem_raises_of_schurJet_le hφ hu_int hv_int
    (hΛ.map_ofSplitPlaces_neighborDiagonal J) fun f hf rowFilling colFilling ↦ ?_
  -- The count of the jets, with the long rows at the places inducing a prime of `Λ` removed.
  let charge : D.Φ → ℕ → D.X (j + 1) → ℕ := neighborCharge Λ J
  have h_jet : ‖ιₚ (schurJet D.columnCount
      ((D.homX j).jetSeries (star (D.piMBar : ℂ) * P.jetScale D.towerExp) f) rowFilling
          colFilling)‖ ≤
      p ^ ((∑ τ, ∑ h, ∑ c, ∑ b, charge τ h.1 ((rowFilling τ).1 h c b) : ℕ) -
        D.divisibilityBound p j (placesInducing Λ)) := by
    simp_rw [divisibilityBound, ← card_X]
    exact norm_schurJet_jetSeries_le_of_charges hΛ.isSmallNonsplit.2 (isLiftWeight_columnCount j).1
      hf norm_star_piMBar_le_one _ _ (hΛ.neighborCharge_ne_zero_or_partner J) rowFilling colFilling
  -- The boxes with their exponents and charges are counted by the long rows and low columns.
  have h_cost : (∑ τ, ∑ h, ∑ c, ∑ b, ((neighborExponent Λ J τ ((rowFilling τ).1 h c b) : ℝ) +
        charge τ h.1 ((rowFilling τ).1 h c b))) ≤
      ∑ l ∈ Λ, heckeScalingExponent l + D.ceilLogLifts p * ∑ τ ∈ placesInducing Λ,
        D.lowColumns j τ :=
    hΛ.sum_neighborExponent_add_neighborCharge_le hJ rowFilling
  -- Write the weight of the entry as a power of `p`; the determinants cancel by the balance.
  have h_norm (e : ℤ) : ‖(p : ℂ_[p]) ^ (-e)‖ = (p : ℝ) ^ (e : ℝ) := by simp [norm_p_eq_inv]
  have h_weight : diagonalWeight (D.lastEntry (j + 1))
        (fun τ b ↦ (p : ℂ_[p]) ^ (-neighborExponent Λ J τ b)) rowFilling =
      (p : ℝ) ^ ∑ τ, ∑ h, ∑ c, ∑ b, (neighborExponent Λ J τ ((rowFilling τ).1 h c b) : ℝ) := by
    simp_rw [diagonalWeight, h_norm, ← rpow_sum_of_pos hp_pos, ← rpow_intCast,
      ← rpow_mul hp_pos.le, ← rpow_add hp_pos, ← rpow_sum_of_pos hp_pos,
      sum_add_distrib, hΛ.sum_neighborExponent_mul_lastEntry_eq_zero J j, zero_add]
  -- The exponents add up to the cost bounded in `h_cost`, less the divisibility bound.
  have h_exponent : (∑ τ, ∑ h, ∑ c, ∑ b, (neighborExponent Λ J τ ((rowFilling τ).1 h c b) : ℝ)) +
      ((∑ τ, ∑ h, ∑ c, ∑ b, charge τ h.1 ((rowFilling τ).1 h c b) : ℕ) -
        D.divisibilityBound p j (placesInducing Λ)) ≤
      (∑ l ∈ Λ, heckeScalingExponent l : ℕ) + liftLoss Λ j := by
    simp only [sum_add_distrib] at h_cost
    push_cast [liftLoss] at h_cost ⊢
    linarith
  grw [h_weight, h_jet, ← rpow_add hp_pos]
  exact rpow_le_rpow_of_exponent_le (mod_cast hp.1.pos) h_exponent

/-! ## Hecke transfer along the chain of lifts -/

/-! ## The valuation on the image of the scaled Hecke operators -/

open scoped _root_.Classical in
/-- Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)`
of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. Let
`p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be a marked set of primes of `E = D.E`
above `p`. Let `L` be a list of distinct primes of `Λ`, and let `𝔯 = D.ceilLogLifts p`, the least
exponent with `m ≤ p ^ 𝔯` for `m = D.m` the number of lifts. The finite adelic unitary groups of the
definite spaces `X_j` and `X_{j+1}` act by the twisted Weil action `ω` on the data of the theta lift
`D.liftKernel ϑ j` from forms on `X_j` to forms on `X_{j+1}`; below this kernel is `k`, and `C e` is
the composite of the first `e` lifts with data `D.translateDatum x`. There is a linear map `t` on
the data with three properties for every `x` in the support of `Ψ`, where
`newDatum = t (D.translateDatum x j)`.
* At `D.translateDatum x j`, `t` commutes with `ω (a, b)` for `b` in the maximal compact group
  `stdLevel`.
* For a source form `y`, the lift by `newDatum` of `C j y` is `C (j + 1)` of the image of `y` under
  the product over `l ∈ L` of `IsMarked.scaledHeckeOperator`, which is `p ^ heckeScalingExponent l`
  times the Hecke operator of index `𝔯` at `l`.
* If `j < m` and `g` is trivial at the primes of `L` and in the double coset of some
  `diag(ϖ 1_i, 1)`, `i ≤ 𝔯`, at the other primes of `Λ`, then the kernel of `ω (1, g) newDatum`
  multiplies `p`-adic gauges by at most `p ^ β` (`Kernel.raises`), where `β` is the sum of `∑ l ∈ L,
  (D.transferExponent p - heckeScalingExponent l)`, `∑ l ∈ Λ, heckeScalingExponent l` and
  `liftLoss Λ j`. -/
lemma IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (j : ℕ) {L : List Λ} (hL : L.Nodup) :
    ∃ t : Module.End ℂ (D.homX j).finitePart, ∀ x ∈ Ψ.support,
      let newDatum : (D.homX j).finitePart := t (D.translateDatum x j)
      let k : Kernel (D.X j) (D.X (j + 1)) D.columnCount (D.lastEntry j) (D.lastEntry (j + 1))
          (D.levelX j) (D.homX j).finitePart := D.liftKernel ϑ j
      let C (e : ℕ) : D.FormX 0 →ₗ[ℂ] D.FormX e := chain (D.liftKernel ϑ) (D.translateDatum x) e
      -- (a) at the datum, `t` commutes with the source group and the maximal compact target group
      (∀ a : Gf D.E (D.X j), ∀ b ∈ stdLevel D.E (D.X (j + 1)),
        k.ω (a, b) newDatum = t (k.ω (a, b) (D.translateDatum x j))) ∧
      -- (b) the lift by the new datum is the chain after the Hecke operators at `L`
      (∀ y : D.SourceForm,
        k.lift newDatum (C j y.val) = C (j + 1) ((L.map hΛ.scaledHeckeOperator).prod y)) ∧
      -- (c) bound on the gauge for the new datum, translated by `g` at the primes off `L`
      ∀ g : (l : Λ) → GL (D.X (j + 1)) (LocField l.val), j < D.m →
        (∀ l : Λ,
          if l ∈ L then
            g l = 1
          else
            ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset (D.X (j + 1)) l.val i) →
        k.ω (1, ofSplitPlaces hΛ.star_notMem g) newDatum ∈
          k.raises 1 1
            (p ^ ((L.map fun l : Λ ↦ (D.transferExponent p - heckeScalingExponent l.val : ℝ)).sum +
                ∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j)) := by
  -- Induction on `L`. The operator for `l :: L` is that for `L` followed by the combination of the
  -- `T_{l,i}` from `exists_hecke_transfer`, acting on the datum through the group of the target.
  induction L with
  | nil =>
    refine ⟨1, fun x hx ↦ ⟨by simp, fun y ↦ by simp [chain, compUpTo], fun g _ hg ↦ ?_⟩⟩
    obtain ⟨hp_M, hp_N, -⟩ := hΛ.not_dvd_M_mul_N
    have h_standard : (D.translateDatum x j).val ∈ standardData (D.homX j) 1 :=
      H.translateDatum_mem_standardData hQ hp_N hx j (.inr hp_M)
    simpa using hΛ.ω_ofSplitPlaces_mem_raises ϑ h_standard (by simpa using hg)
  | cons l L ih =>
    obtain ⟨hl, hL⟩ : l ∉ L ∧ L.Nodup := List.nodup_cons.1 hL
    choose t t_comm t_lift t_raises using ih hL
    have hl_split : star l.val ≠ l.val := hΛ.isSplit l.2
    obtain ⟨h_fix, c, hc, h_hecke⟩ := H.exists_hecke_transfer hQ hΛ l.val l.2 hl_split j
    let k := D.liftKernel ϑ j
    let ρ : Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart :=
      liftTargetRep ϑ.toTameChar j
    let s : ℂ := p ^ heckeScalingExponent l.val / p ^ D.transferExponent p
    refine ⟨(∑ i ≤ D.ceilLogLifts p, (c i * s) • heckeSplit ρ hl_split i) * t, fun x hx ↦ ?_⟩
    let newDatum : (D.homX j).finitePart := t (D.translateDatum x j)
    have h_sph : newDatum ∈ levelSpace ρ (maxCompactAt (D.X (j + 1)) l.val) := by
      simp +contextual [ρ, newDatum, t_comm x hx, h_fix x hx]
    refine ⟨fun a b hb ↦ ?_, fun y ↦ ?_, fun g hj hg ↦ ?_⟩
    · -- `T_{l,i}` commutes with the source group, and with `b` as `newDatum` is spherical at `l`.
      have h_comm (i : ℕ) : k.ω (a, b) (heckeSplit ρ hl_split i newDatum) =
          heckeSplit ρ hl_split i (k.ω (a, b) newDatum) :=
        liftKernel_omega_heckeSplit ϑ.toTameChar j hl_split i h_sph a hb
      simp [← t_comm x hx, hb, h_comm, k, newDatum]
    · -- `T_{l,i}` passes from the datum to the lift, and `exists_hecke_transfer` moves it to the
      -- source.
      have h_lift (i : ℕ) (φ : D.FormX j) : k.lift (heckeSplit ρ hl_split i newDatum) φ =
          heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hl_split i
              (k.lift newDatum φ) :=
        liftKernel_lift_heckeSplit ϑ.toTameChar j hl_split i newDatum φ
      let z : D.SourceForm := s • (L.map hΛ.scaledHeckeOperator).prod y
      have hz : z.val ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0)) l.val :=
        levelSpace_anti (hΛ.maxCompactAt_le_levelX l.2) z.2
      simpa [← t_lift x hx, h_lift, k, newDatum, z, smul_smul, s, NeZero.ne, mul_div_cancel₀,
        IsMarked.scaledHeckeOperator] using h_hecke x hx z.val hz
    · -- `T_{l,i}` is a sum over cosets `u`, and each joins `g` as its component at `l`.
      let β : ℝ := (L.map fun l : Λ ↦ (D.transferExponent p - heckeScalingExponent l.val : ℝ)).sum +
        ∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j
      have h_coset (i : ℕ) (hi : i ≤ D.ceilLogLifts p) :
          k.ω (1, ofSplitPlaces hΛ.star_notMem g) (heckeSplit ρ hl_split i newDatum) ∈
              k.raises 1 1 (p ^ β) := by
        refine hΛ.ω_heckeSplit_mem_raises ϑ.toTameChar j l hl_split i fun u hu ↦ ?_
        refine t_raises x hx _ hj fun l' ↦ ?_
        obtain rfl | h_ne := eq_or_ne l' l
        · have h_one : g l' = 1 := by simpa using hg l'
          simpa [hl, h_one] using ⟨i, hi, hu⟩
        · simpa [h_ne] using hg l'
      have h_scalar (i : ℕ) :
          ‖ιₚ (c i * s)‖ * p ^ β ≤ p ^ (D.transferExponent p - heckeScalingExponent l.val + β) := by
        have hs : ‖ιₚ s‖ = p ^ (D.transferExponent p - heckeScalingExponent l.val : ℝ) := by
          simp [s, rpow_sub, NeZero.pos, norm_p_eq_inv, div_eq_mul_inv, mul_comm]
        have hc_norm : ‖ιₚ (c i)‖ ≤ 1 := hc hj i
        grw [map_mul, norm_mul, hc_norm, one_mul, hs, ← rpow_add (mod_cast hp.1.pos)]
      simp only [List.map_cons, List.sum_cons, Module.End.mul_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, map_sum, map_smul]
      refine sum_mem fun i hi ↦ smul_mem_raises _ (h_coset i (mem_Iic.1 hi)) ?_
      exact (h_scalar i).trans_eq (by simp [β, add_assoc])

/-- Let `ϑ` be a twist and `Ψ` a weak chain datum for `ϑ`: the coefficients, on tuples `x = (x_j)`
of finite adelic matrices, of a jointly invariant sum of the tensors `⊗_j D.translateDatum x j`. Let
`p` be a prime coprime to the norm of `ϑ.Q`, and let `Λ` be a marked set of primes of `E = D.E`
above `p`. Let `Y` be the product over `l ∈ Λ` of `IsMarked.scaledHeckeOperator`, which is
`p ^ heckeScalingExponent l` times the Hecke operator of index `𝔯 = D.ceilLogLifts p` at `l`, and
let `v` be an integral source form. Apply to `Y ^ m v` the combination `Ψ` of the chains of
`m = D.m` theta lifts with data `D.translateDatum x`, and restrict to the space indexed by `D.Y m`.
Its gauge at the base point `1` is everywhere at most `p ^ c` (`GaugeLe`), where `c` is the sum over
`j < m` of `#Λ * D.transferExponent p + liftLoss Λ j`. -/
theorem IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {v : D.SourceForm}
    (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m, (#Λ * D.transferExponent p + liftLoss Λ j))
      (restrictedChain ϑ Ψ (((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) v)) := by
  classical
  -- Move one of the `m` copies of `Y` into the datum of each lift, then bound the chain by the
  -- bounds for the new data.
  let Y : Module.End embValRing D.SourceForm := (Λ.attach.toList.map hΛ.scaledHeckeOperator).prod
  have h_move (j : ℕ) : ∃ t : Module.End ℂ (D.homX j).finitePart, ∀ x ∈ Ψ.support,
      (∀ a : Gf D.E (D.X j), ∀ b ∈ stdLevel D.E (D.X (j + 1)),
        (D.liftKernel ϑ j).ω (a, b) (t (D.translateDatum x j)) =
          t ((D.liftKernel ϑ j).ω (a, b) (D.translateDatum x j))) ∧
      (∀ y : D.SourceForm,
        (D.liftKernel ϑ j).lift (t (D.translateDatum x j))
            (chain (D.liftKernel ϑ) (D.translateDatum x) j y.val) =
          chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) (Y y)) ∧
      (j < D.m → t (D.translateDatum x j) ∈
        (D.liftKernel ϑ j).raises 1 1 (p ^ (#Λ * D.transferExponent p + liftLoss Λ j))) := by
    obtain ⟨t, ht⟩ := H.exists_lift_eq_chain_scaledHeckeOperator hQ hΛ j Λ.attach.nodup_toList
    refine ⟨t, fun x hx ↦ ?_⟩
    obtain ⟨ht_comm, ht_lift, ht_raises⟩ := ht x hx
    refine ⟨ht_comm, ht_lift, fun hj ↦ ?_⟩
    simpa [← Nat.cast_sum, sum_attach, -List.map_subtype, Prod.mk_one_one] using ht_raises 1 hj
  choose t t_comm t_lift t_raises using h_move

  have h_chain (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) :
      chain (D.liftKernel ϑ) (fun j ↦ t j (D.translateDatum x j)) j v =
        chain (D.liftKernel ϑ) (D.translateDatum x) j ((Y ^ j) v) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ← t_lift j x hx, ← ih]
      simp [chain, compUpTo]
  have h_comb : restrictedChain ϑ Ψ ((Y ^ D.m) v) =
      D.restrictToY (chainCombination ϑ Ψ (fun x j ↦ t j (D.translateDatum x j)) D.m v) := by
    simp +contextual [restrictedChain, Finsupp.sum, h_chain]
  obtain ⟨-, hp_N, -⟩ := hΛ.not_dvd_M_mul_N
  have hv_gauge : GaugeLe 1 1 v.val := hv.2
  rw [h_comb]
  refine GaugeLe.restrictToY D hp_N ?_
  exact H.gaugeLe_chain hQ t (fun j x hx a b hb ↦ t_comm j x hx a b (D.isLevel_levelX.le hb)) 1
    (fun x hx j hj ↦ t_raises j x hx hj) hv_gauge

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.LocalDivisibility
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The divisibility of the composite lift at each prime

This file bounds the gauge of the composite lift `New.Data.compositeLift` at a prime p, for a fixed
embedding ι : ℂ → ℂ_p; for p ≠ N it does so through the expansion `New.Data.restrictedChain` into
chains of `m` lifts. At the exceptional primes it uses the bound of
`New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator` for the elementary divisors of the
normalised Hecke operators `New.Data.IsMarked.scaledHeckeOperator`.

A form *has valuation at least* `v` if its gauge at the base point `1` is at most `p ^ (-v)`. The
*a-places* (`New.Data.aPlaces`) are the infinite places ≡ 1 modulo q₀. At a non-split prime `p < x₁`
that is not *exceptional* (`New.Data.IsExceptional`), the loss pays for all collisions between
a-places. For an exceptional prime `p < x₁`, a *full mark* is a choice `Λ` of one prime from each
conjugate pair induced by the a-places; the places *inducing* `Λ` are those that induce a prime of
`Λ`, the *odd* places those that induce the conjugate of one.

With `m` the number of lifts, `f` the number of infinite places of `E` and `a` the length of a long
row, the exponents below are built from the following numbers.

* `D.heckeScalingExponent l` is `a` times the number of a-places that induce the prime `l`.
* `D.collisionExponent p`, written `j_p`, is the ceiling of `2 m f a / p`.
* `D.collisionSum p ev` is the sum of `a / p ^ e` over the collisions `(τ, e)` outside the set of
  places `ev` (`New.Data.IsCollision`).

## Main definitions and results

* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_one`: for p different from N and d, the chain
  of lifts keeps integrality.
* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum`: at a non-split prime `p < x₁`
  the bounds for single lifts add up to the gain, less the loss and `m` times the collision sum.
* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark`: for a full mark Λ, the bound
  for `New.Data.restrictedChain` on the image of the m-th power of the product of the operators
  `New.Data.IsMarked.scaledHeckeOperator`.
* `New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow`: this power keeps the integral
  source forms and is onto modulo `p ^ j_p` up to a small colength.
* `New.Data.exists_colengthDvd_gaugeLe_compositeLift`: there is a module of source forms whose
  integral members have colength at most l in the integral source forms, with
  l ≤ allowedLoss(p) · dim (source forms), and on whose ramified members the composite lift of a
  chain datum has valuation at least gain(p) − allowedLoss(p).
* `New.Data.exists_err_gaugeLe_compositeLift`: the same bound for all primes p, on a submodule of
  the integral ramified source forms, with losses err(p) such that every finite sum ∑ err(p) log p
  is at most `New.Data.errorUnit`.

Notions from other files:
* `New.GaugeLe d c φ`: for every `g`, the p-adic gauge of the value `φ g` at `g * d` is at most `c`.
* `New.ColengthDvd M N z`: the index of `N` in `M` divides `z`, that is, each finite family in `M`
  has combinations in `N` by a matrix whose determinant divides `z`.
* `New.IsOntoUpToColength p M n y c`: the endomorphism `y` keeps `M`, and `y (M) + p ^ n • M` has
  index dividing `p ^ l` in `M` for some natural number `l ≤ c`.
* `New.Data.allowedLoss`: 2·loss(p) for a non-split prime p < x₁ (`New.Data.loss`); otherwise 2mfb
  if p = N, and 0 if not.
* `New.Data.gain`: the divisibility asked of the chain of lifts at p.

## Relation to the literature

For each prime p and twist of conductor prime to p, the chain of theta lifts is divisible by the
predicted power of p, less an error, on a submodule of the ramified source forms whose colength per
dimension is at most that error. The errors times log p have a small sum, which gives the
divisibility side of the bound. p-integrality of single theta lifts is known in the literature.
Related work: X. Zhang, Non-vanishing mod p of theta lifts for (O(2n+1),Mp(4n)), 2022; Berger,
Arithmetic properties of similitude theta lifts, 2009; Prasanna, Integrality of a ratio of Petersson
norms, 2006.

At an inert prime p pairing two a-places, each lift may lose divisibility. Outside a sparse set of
such p, the chain regains the predicted power of p, up to about one lift's loss, on the image of
scaled Hecke operators above p applied once per lift. Once enlarged by a p-power multiple of all
source forms, this image has small colength. Hecke operators passing through theta lifts, p-power
scaling by weight and p-adapted lifts at ordinary p are known in the literature. Related work:
Rallis, Langlands' functoriality and the Weil representation, 1982; V. Lafforgue, Estimées pour les
valuations p-adiques des valeurs propres des opérateurs de Hecke, 2011; Z. Liu, Test Schwartz
functions at p for theta lifts of Hida families, arXiv 2510.21644, 2025.
-/

open _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.Real

namespace New.Data

section FixedPrime

variable {P : Parameters} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

/-! ## The valuation of the chains of lifts of a weak chain datum -/

variable {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`: coefficients, subject to integrality and
invariance conditions, of tuples `x` of translations. The datum `translateDatum x j` of the `j`-th
theta lift is the normalised vacuum vector translated by `x j`. That it lies in
`raises 1 1 (p ^ r j)` says that this lift, with both gauges based at the identity, multiplies
`p`-adic gauges by at most `p ^ r j`. Suppose this holds for every `x` in the support of `Ψ`, that
`p ≠ D.N`, and that `p` is prime to `ϑ.normQ`, the product of the norms of the places in the set Q
of `ϑ`. Then `restrictedChain ϑ Ψ`, the combination with coefficients `Ψ` of chains of `D.m` lifts,
sends an integral source form to a form of gauge at most `p ^ ∑ j < D.m, r j`. -/
lemma IsWeakChainDatum.gaugeLe_restrictedChain_of_mem_raises (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) (hN : p ≠ D.N) {r : ℕ → ℝ}
    (h_raises : ∀ x ∈ Ψ.support, ∀ j : ℕ,
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ r j))
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m, r j) (restrictedChain ϑ Ψ v) := by
  exact GaugeLe.restrictToY D hN (hΨ.gaugeLe_chain hQ (t := 1) (by simp) (d := 1)
    (fun x hx j _ ↦ h_raises x hx j) hv.2)

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`, and `p < x₁` a non-split prime
(`IsSmallNonsplit`) prime to the norm of the level of `ϑ`. For an integral source form `v`, the
image under the combination `restrictedChain ϑ Ψ` of chains of `m` theta lifts has valuation at
least `gain p - loss p - m * collisionSum p ∅`.

Here `gain p` is the divisibility asked of the chain at `p` and `loss p = f a (log b)² / p`, times
`m` if `p ≡ ±1` modulo `m`. -/
lemma IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ)
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) (hp_small : D.IsSmallNonsplit p) :
    GaugeLe 1 (p ^ (D.m * D.collisionSum p ∅ + D.loss p - D.gain p)) (restrictedChain ϑ Ψ v) := by
  obtain ⟨hp_M, hp_N, -⟩ := hp_small.not_dvd_M_mul_N
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  -- As `p` does not divide `D.M`, the product of the two level primes, the data are standard for
  -- every `δ`, so lift `j` raises valuations by `divisibilityBound p j ∅`.
  have h_raises (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) :
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ (-D.divisibilityBound p j ∅)) :=
    D.mem_raises_neg_divisibilityBound hp_small.2 ϑ
      (hΨ.translateDatum_mem_standardData hQ hp_N hx j (.inr hp_M))
  have h_lift (j : ℕ) (hj : j ∈ range D.m) :
      -D.divisibilityBound p j ∅ ≤ D.collisionSum p ∅ + (D.loss p - D.gain p) / D.m := by
    have h_bound : D.gain p / D.m - D.collisionSum p ∅ - D.f * D.logB ^ 2 * (D.a / p) / D.m ≤
        D.divisibilityBound p j ∅ := by
      simpa using le_divisibilityBound (mem_range.1 hj) hp_small ∅
    have h_loss : D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.loss p / D.m :=
      div_le_div_of_nonneg_right (D.le_loss p) hm_pos.le
    rw [sub_div]
    linarith
  refine (hΨ.gaugeLe_restrictedChain_of_mem_raises hQ hp_N h_raises hv).rpow_mono ?_
  calc ∑ j ∈ range D.m, -D.divisibilityBound p j ∅
      ≤ ∑ _j ∈ range D.m, (D.collisionSum p ∅ + (D.loss p - D.gain p) / D.m) := sum_le_sum h_lift
    _ = D.m * D.collisionSum p ∅ + D.loss p - D.gain p := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field

/-- The crude bound. Let `Ψ` be a weak chain datum for the twist `ϑ`, and `p < x₁` a non-split prime
(`IsSmallNonsplit`) prime to the norm of the level of `ϑ`. For an integral source form `v` and
`j_p = D.collisionExponent p = ⌈2 m f a / p⌉`, the image of `p ^ j_p • v` under the combination
`restrictedChain ϑ Ψ` of chains of `m` theta lifts has valuation at least `gain p - loss p`. -/
lemma IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) {v : D.SourceForm} (hv : v ∈ D.integralSourceForms)
    (hp_small : D.IsSmallNonsplit p) :
    GaugeLe 1 (p ^ (D.loss p - D.gain p))
      (restrictedChain ϑ Ψ ((p : ℂ) ^ D.collisionExponent p • v)) := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.1.pos
  -- Every collision `(τ, e)` has `e ≥ 1`, so `j_p` pays for the collisions of all `m` lifts.
  have h_paid : D.m * D.collisionSum p ∅ ≤ D.collisionExponent p := by
    have h_sum : D.collisionSum p ∅ ≤ 2 * D.f * D.a / p ^ 1 :=
      collisionSum_le fun h_coll ↦ (mem_positivePartnerExponents.1 h_coll.1).1
    rw [collisionExponent]
    grw [h_sum, pow_one, ← Nat.le_ceil]
  have h_norm : ‖ιₚ ((p : ℂ) ^ D.collisionExponent p)‖ = p ^ (-D.collisionExponent p : ℝ) := by
    simp [norm_p_eq_inv, rpow_neg]
  have h_gauge :
      GaugeLe 1 (p ^ (-D.collisionExponent p + (D.m * D.collisionSum p ∅ + D.loss p - D.gain p)))
        ((p : ℂ) ^ D.collisionExponent p • restrictedChain ϑ Ψ v) := by
    rw [rpow_add hp_pos, ← h_norm]
    exact (hΨ.gaugeLe_restrictedChain_collisionSum hQ hv hp_small).smul _
  rw [map_smul]
  exact h_gauge.rpow_mono (by linarith)

/-- **Valuation.** Let `Ψ` be a weak chain datum for the twist `ϑ` (`New.Data.IsWeakChainDatum`) and
let `p` be prime to the norm of the level of `ϑ`. Let `Λ` be a full mark: a set of primes above `p`,
disjoint from its conjugate and induced by a-places, that contains the prime of each a-place or its
conjugate, where `p < x₁` is exceptional and non-split. Let `Y` be the product over `l ∈ Λ` of
`scaledHeckeOperator l`, the Hecke operator at `l` of index `D.ceilLogLifts p` scaled by
`p ^ heckeScalingExponent l`.

For an integral source form `v`, the image of `(Y ^ m) v` under the combination
`restrictedChain ϑ Ψ` of chains of `m` theta lifts has valuation at least `gain p - 2 * loss p`,
that is, `p`-adic gauge at most `p ^ (2 * loss p - gain p)`. Here `gain p` is the divisibility asked
of the chain and `loss p = f a (log b)² / p`, times `m` if `p ≡ ±1` modulo `m`. -/
theorem IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ)
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) (hΛ : D.IsFullMark Λ) :
    GaugeLe 1 (p ^ (2 * D.loss p - D.gain p))
      (restrictedChain ϑ Ψ (((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) v)) := by
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  -- No collision is left. The surplus `a / x₁` at each a-place inducing a prime of `Λ`, with
  -- `loss p / m`, pays for the low columns (`lowColumns`) and for the powers
  -- `p ^ transferExponent p`.
  have h_lift (j : ℕ) (hj : j ∈ range D.m) :
      #Λ * D.transferExponent p + liftLoss Λ j ≤ (2 * D.loss p - D.gain p) / D.m := by
    have h_bound : D.gain p / D.m + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) -
        D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.divisibilityBound p j (placesInducing Λ) := by
      have h_ne : p ≠ P.d := ne_of_chiK_ne_zero (by simp [hΛ.isExceptional.chiK_eq_neg_one])
      simpa [hΛ.collisionSum_placesInducing_eq_zero, piPrimeValuation_of_ne h_ne] using
        le_divisibilityBound (mem_range.1 hj) hΛ.isSmallNonsplit (placesInducing Λ)
    have h_low : #Λ * D.transferExponent p + D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ,
          D.lowColumns j σ ≤
        D.loss p / D.m + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) :=
      hΛ.card_mul_transferExponent_add_sum_lowColumns_le (mem_range.1 hj)
    have h_loss : D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.loss p / D.m :=
      div_le_div_of_nonneg_right (D.le_loss p) hm_pos.le
    rw [liftLoss, sub_div, mul_div_assoc]
    linarith
  refine (hΨ.gaugeLe_scaledHeckeOperator_pow hQ hΛ.toIsMarked hv).rpow_mono ?_
  calc ∑ j ∈ range D.m, (#Λ * D.transferExponent p + liftLoss Λ j)
      ≤ ∑ _j ∈ range D.m, (2 * D.loss p - D.gain p) / D.m := sum_le_sum h_lift
    _ = 2 * D.loss p - D.gain p := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']

/-! ## The index of the image of the scaled Hecke operators -/

open scoped _root_.Pointwise in
/-- Let `Ψ` be a chain datum for the twist `ϑ`, with `p` prime to the norm of the level of `ϑ`. Let
`Λ` be a full mark: a set of primes above the exceptional non-split prime `p < x₁`, disjoint from
its conjugate and induced by a-places, that contains the prime of each a-place or its conjugate. Let
`Y` be the product over `l ∈ Λ` of the Hecke operators at `l` scaled by
`p ^ heckeScalingExponent l`, `M` the module of integral source forms over the ring `embValRing` of
complex numbers that are `p`-integral under `ιₚ`, and `j_p = collisionExponent p = ⌈2 m f a / p⌉`.

The composite lift passes a source form through `m` theta lifts with the glued tensor of `Ψ` as data
and restricts the result from `X_m` to `Y_m`. For a source form in `Y ^ m M + p ^ j_p M` it has
valuation at least `gain p - 2 * loss p`. -/
lemma IsChainDatum.gaugeLe_compositeLift_of_isFullMark (hΨ : IsChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) (hΛ : D.IsFullMark Λ) {φ : D.SourceForm}
    (hφ : φ ∈ D.integralSourceForms.map ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) ⊔
      (p : embValRing) ^ D.collisionExponent p • D.integralSourceForms) :
    GaugeLe 1 (p ^ (2 * D.loss p - D.gain p)) (compositeLift ϑ Ψ φ) := by
  have h_loss : 0 ≤ D.loss p := le_trans (by positivity) (D.le_loss p)
  obtain ⟨Ψ', hΨ', h_eq⟩ : ∃ Ψ' : D.Translations →₀ ℂ, IsWeakChainDatum ϑ Ψ' ∧
      ∀ φ : D.SourceForm, compositeLift ϑ Ψ φ = restrictedChain ϑ Ψ' φ :=
    hΨ.exists_isWeakChainDatum_compositeLift_eq
  obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u ∈ D.integralSourceForms, ∃ v ∈ D.integralSourceForms,
      ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) u +
        (p : ℂ) ^ D.collisionExponent p • v = φ := by
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, h_sum⟩ := mem_sup.1 hφ
    exact ⟨u, hu, v, hv, h_sum⟩
  rw [h_eq, map_add]
  exact (hΨ'.gaugeLe_restrictedChain_of_isFullMark hQ hu hΛ).add
    ((hΨ'.gaugeLe_pow_collisionExponent_smul hQ hv hΛ.isSmallNonsplit).rpow_mono (by linarith))

end FixedPrime

end New.Data
end GRHReadable
end


