-- Prove2me | Definitions.hex_4e.hex_fe.Def_GRHReadableT176
-- name    : GRHReadableT176
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:52:55.556292+00:00
-- url     : https://prove2.me/theorems/4efe0727-1544-596f-9a3a-1bd0d5fd8935
-- title:
--   Definitions bundle GRHReadableT176 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 47 declarations of that development: 26 definitions, 11 inductive types or structures and 10 theorems. The definitions and types are `GRHReadable.New.Rows.pointForm`, `GRHReadable.New.Selmer.CharacterRows`, `GRHReadable.New.Selmer.DenominatorLe`, `GRHReadable.New.Selmer.HasDivisibleSelmerLengthLe`, `GRHReadable.New.Selmer.HasLiftTrace`, `GRHReadable.New.Selmer.HasTwistedLattice`, `GRHReadable.New.Selmer.IsCommonRootPower`, `GRHReadable.New.Selmer.IsConjSelfDual`, `GRHReadable.New.Selmer.IsConjSelfDualOfLevel`, `GRHReadable.New.Selmer.IsFormOfType`, `GRHReadable.New.Selmer.IsInertiaSpectrum`, `GRHReadable.New.Selmer.IsLiftSetting`, `GRHReadable.New.Selmer.IsMainSummandLike`, `GRHReadable.New.Selmer.IsNonzeroIn`, `GRHReadable.New.Selmer.IsRepOfType`, `GRHReadable.New.Selmer.IsTwistedLattice`, `GRHReadable.New.Selmer.IsWeakLift`, `GRHReadable.New.Selmer.KillsAboveM`, `GRHReadable.New.Selmer.PreservesHeckeEigenspaces`, `GRHReadable.New.Selmer.complexEmbeddingAt`, `GRHReadable.New.Selmer.crystallineSelmerLength`, `GRHReadable.New.Selmer.crystallinityFilter`, `GRHReadable.New.Selmer.jumpSetAt`, `GRHReadable.New.Selmer.localDefectBound`, `GRHReadable.New.Selmer.localLattice`, `GRHReadable.New.Selmer.normalisedJumps`, `GRHReadable.New.Selmer.normalisedRep`, `GRHReadable.New.Selmer.normalizingAvatar`, `GRHReadable.New.Selmer.restrictToCoeffRing`, `GRHReadable.New.Selmer.scaledTypePoly`, `GRHReadable.New.Selmer.selmerCocycles`, `GRHReadable.New.Selmer.summandCoordIndexEquiv`, `GRHReadable.New.Selmer.translationAtPlaces`, `GRHReadable.New.Selmer.twistError`, `GRHReadable.New.Selmer.typeProjection`, `GRHReadable.New.Space.IsLastColumn`, `GRHReadable.New.oppositeChar`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.GaloisRep.Main.ThetaLift`, `Lib.SiegelWeil.RallisInner.Doubling`, `Lib.SiegelWeil.RallisInner.SharpData`, `New.Congruences.FirstOrder.DenominatorBound`, `New.Congruences.FirstOrder.RibetMatrices`, `New.Congruences.FirstOrder.TraceRelations`, `New.Congruences.GaloisRepresentations.BaseLevelOfLabel`, `New.Congruences.GaloisRepresentations.RowsAndColumnsFromLabels`, `New.Congruences.GaloisRepresentations.SelmerHypotheses`, `New.Congruences.LocalLoss.LocalLattices`, `New.Determinant.AuxiliaryForms.DeepLevelPoincarePeriod`, `New.Determinant.Chain.TriangleLifts`, `New.OneLift.ComparisonOperator.GluedForms`, `New.OneLift.TestedForms`.
--
--   **Imports.** It imports the bundles `GRHReadableT158`, `GRHReadableT159`, `GRHReadableT161`, `GRHReadableT162`, `GRHReadableT166` and `GRHReadableT167` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT185`, `GRHReadableT200`, `GRHReadableT201`, `GRHReadableT202`, `GRHReadableT203`, `GRHReadableT204`, `GRHReadableT205`, `GRHReadableT207`, `GRHReadableT208`, `GRHReadableT209`, `GRHReadableT210`, `GRHReadableT211`, `GRHReadableT212`, `GRHReadableT213`, `GRHReadableT214`, `GRHReadableT217`, `GRHReadableT224` and `GRHReadableT225`; the statements `GRHReadable.New.Data.isTestForm_trivialLiftClassSum_pointForm`, `GRHReadable.New.Rows.stdClassSum_period_eq_zero`, `GRHReadable.New.Selmer.IsFormOfType.isRepOfType_normalisedRep`, `GRHReadable.New.Selmer.crystallineColength_le_sum_dualDefect`, `GRHReadable.New.Selmer.eventually_exists_inClass_sum_dualDefect_le`, `GRHReadable.New.Selmer.exists_eventually_hasRootChain_mostFrobeniiAt`, `GRHReadable.New.Selmer.exists_heckePolyOnForms_eq_zero`, `GRHReadable.New.Selmer.exists_length_le_loss_add_crystallineSelmerLength`, `GRHReadable.New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le`, `GRHReadable.New.Selmer.exists_selmerData_isTorsionLevel`, `GRHReadable.New.Selmer.exists_tame_relations`, `GRHReadable.New.Selmer.isRepOfType_normalisedRep`, `GRHReadable.New.Selmer.isRepOfType_of_hasProductLabel`, `GRHReadable.New.Selmer.nonempty_characterRows`, `GRHReadable.New.Selmer.normalisedRep_quadratic_on_inertia`, `GRHReadable.New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial` and `GRHReadable.New.Selmer.sum_localDefectBound_mul_log_le`; the proofs of `GRHReadable.New.Data.CriticalPair.integralAlgebraicPart_insert`, `GRHReadable.New.Data.CriticalPair.ratio_eq_algPart_div`, `GRHReadable.New.Data.CriticalPair.trivialLift_ne_zero`, `GRHReadable.New.Data.IsComparisonOperator.norm_map_det_liftCompression_le`, `GRHReadable.New.Data.exists_chainDeterminant_one_div_eq`, `GRHReadable.New.Data.exists_forall_diagonalPeriodForm_ne_zero`, `GRHReadable.New.Data.exists_inner_chain_eq`, `GRHReadable.New.Data.exists_isFlatRestriction_range_eq_top`, `GRHReadable.New.Data.exists_isPeak_carrierForm`, `GRHReadable.New.Data.exists_isTestForm_inner_kernelForm_eq`, `GRHReadable.New.Data.exists_log_norm_inner_trivialLift_eq`, `GRHReadable.New.Data.exists_normDet_goodLift_sq_eq`, `GRHReadable.New.Data.exists_sum_choiceFn_eq_integral`, `GRHReadable.New.Data.injective_lift_targetLattice`, `GRHReadable.New.Data.isAdelicHol_star_goodForms`, `GRHReadable.New.Data.isTestForm_trivialLiftClassSum_pointForm`, `GRHReadable.New.Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero`, `GRHReadable.New.Rows.stdClassSum_period_eq_zero`, `GRHReadable.New.Selmer.IsFormOfType.isRepOfType_normalisedRep`, `GRHReadable.New.Selmer.crystallineColength_le_sum_dualDefect`, `GRHReadable.New.Selmer.eventually_exists_inClass_sum_dualDefect_le`, `GRHReadable.New.Selmer.exists_isCommonRibetElement_addVal_le`, `GRHReadable.New.Selmer.exists_length_le_loss_add_crystallineSelmerLength`, `GRHReadable.New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le`, `GRHReadable.New.Selmer.exists_selmerData_isTorsionLevel`, `GRHReadable.New.Selmer.exists_tame_relations`, `GRHReadable.New.Selmer.nonempty_characterRows`, `GRHReadable.New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial` and `GRHReadable.New.Selmer.sum_localDefectBound_mul_log_le`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_b8.hex_cc.Def_GRHReadableT158
import Definitions.hex_4a.hex_f4.Def_GRHReadableT159
import Definitions.hex_51.hex_f7.Def_GRHReadableT161
import Definitions.hex_1b.hex_4f.Def_GRHReadableT162
import Definitions.hex_cd.hex_a7.Def_GRHReadableT166
import Definitions.hex_df.hex_80.Def_GRHReadableT167

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.RallisInner.Doubling
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Continuous end GRHReadable.Continuous
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.SiegelWeil.Lagrangian end GRHReadable.New.SiegelWeil.Lagrangian
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Doubling: clean data, the doubling identity and the inner product formula

This file defines the doubled datum `New.SiegelWeil.doubleDatum` on `Hom(S ⊕ S⁻, T)`, clean data
(`New.SiegelWeil.IsClean`) and sharp data (`New.SiegelWeil.IsSharp`), for hermitian spaces `S`,
`T` of ranks `n`, `m`. It applies Siegel–Weil to `S ⊕ S⁻` to prove the doubling identity for
`2 n < m`. It then integrates that identity to the inner product formula before the choice of a
sharp datum. It also computes the coefficient of a vacuum at points supported above a set of
places (`New.SiegelWeil.weilMatrixCoeff_mul`) and constructs an integral isotropic frame.
Conventions: `New.G E s` is the adelic unitary group, a pair of an archimedean and a finite part;
`New.pairWeil S T a b` is the twisted Weil representation of `U(S) × U(T)` on the data
`𝒮 (S.hom T)`, with inner product `New.Space.dataInner`; `New.localLevel n A` consists of the
finite points that are integral at the places of `A`, and `New.stdLevel E n` of those integral at
all places, the stabiliser of `Ô ^ n`.

## Main definitions and results

* `New.SiegelWeil.integral_conj_theta_mul_theta`: the doubling identity for `2 n < m`:
  apply Siegel–Weil (`New.SiegelWeil.siegel_weil`) to `S ⊕ S⁻`; for a clean datum
  (`New.SiegelWeil.IsClean`) only the Lagrangians that are graphs of isometries contribute
  (`New.SiegelWeil.exists_graph_eq_of_zeroTerm_ne_zero`, `New.SiegelWeil.zeroTerm_graphSplitting`).
* `New.SiegelWeil.inner_product_formula`: Rallis' inner product formula, obtained by integrating
  the doubling identity against two functions on `[U(S)]`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by signs s, a matrix J over E and x in GL_n(𝔸)
  with xᴴJx equal to diag(s) at the infinite places and 1 at the finite places.
* `New.SiegelWeil.Lagrangian.zeroTerm`: the term of a Lagrangian L in the Siegel–Weil formula, the
  value at 0 in the Schrödinger model of a complete splitting along L.
* `New.Space.projOn`: the mean of the finite Heisenberg operators of the integral vectors above a
  set A of places and its conjugate; the data that it fixes are the vacua above A.

## Relation to the literature

Rallis inner product formula by doubling. Here only Weil's range is treated, with forms that are
rapidly decreasing rather than cuspidal. The boundary orbits are removed by the test datum. Source:
S. Rallis, L-functions and the oscillator representation, LNM 1245 (1987); J.-S. Li, Crelle 428
(1992); the unitary unfolding is written out in Y. Liu (2011) Prop 2.3 and
Eischen–Harris–Li–Skinner 4.1.4.
-/

noncomputable section

section InnerProductFormula

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Filter _root_.ComplexConjugate _root_.Kronecker

namespace New.SiegelWeil

open _root_.GRHReadable.New.WeilData _root_.Fintype _root_.GRHReadable.New.Space _root_.Prod _root_.GRHReadable.New.SiegelWeil.Lagrangian _root_.GRHReadable.New.G _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.Gf _root_.GRHReadable.New.stdLattice _root_.Valued

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t}

/-- For spaces `S`, `T` with data `f`, `f'`, the conjugate theta kernel of `f'` at
`(g', x)` times the theta kernel of `f` at `(g, x)` is the theta kernel of the pair `S ⊕ S⁻, T` at
`x`, acting by `splitWeil`, and the doubled datum `doubleDatum` of `ω(g', 1) f'` and `ω(g, 1) f`.
Here `θ` is the theta functional and `ω` is `pairWeil` with characters `a`, `b`; at a point `(g, 1)`
the character `a` does not matter and is taken to be `1`. -/
lemma theta_splitWeil_doubleDatum (a b : AutChar E) (f f' : 𝒮 (S.hom T)) (g g' : G E s)
    (x : G E t) :
    θ ((S.sum S.neg).hom T) (splitWeil (S.sum S.neg) T (1, x)
        (doubleDatum (pairWeil S T 1 b (g', 1) f') (pairWeil S T 1 b (g, 1) f))) =
      conj (θ (S.hom T) (pairWeil S T a b (g', x) f')) *
        θ (S.hom T) (pairWeil S T a b (g, x) f) := by
  -- At `(1, x)` the second character does not matter; `b'` is the one that negation produces.
  let b' : AutChar E := b⁻¹ * upsilonU1 ^ card m
  have h_char : splitWeil (S.sum S.neg) T (1, x) =
      pairWeil (S.sum S.neg) T (a * (a⁻¹ * upsilonU1 ^ card n)) b' (.sum (1, neg 1), x) := by
    simp [pairWeil, ← two_mul, mk_one_one]
  have h_act (u u' : 𝒮 (S.hom T)) : splitWeil (S.sum S.neg) T (1, x) (doubleDatum u' u) =
      doubleDatum (pairWeil S T a b (1, x) u') (pairWeil S T a b' (1, x) u) := by
    rw [h_char, doubleDatum_apply, pairWeil_boxProd_source, map_smul, pairWeil_negSource a b,
      doubleDatum_apply]
  have h_comp (c : AutChar E) (k : G E s) (u : 𝒮 (S.hom T)) :
      pairWeil S T a c (1, x) (pairWeil S T 1 b (k, 1) u) = pairWeil S T a b (k, x) u := by
    simp [pairWeil, ← map_mul, rep_apply_apply, smul_smul, mul_comm (a.val x.det : ℂ)]
  rw [h_act, h_comp, h_comp, theta_doubleDatum]

/-- Doubling. Let `T` have rank `m`, `S` rank `n`, with `2 n < m`, and let the datum `f` be clean
(`IsClean`: only graphs of isometries have nonzero terms). The integral over `[U(T)]` of the theta
kernel of `f` at `g` times the conjugate kernel of any datum `f'` at `g'` is the volume of `[U(T)]`
times the sum over the rational points `γ` of `U(S)` of `⟨f', ω(g'⁻¹ γ g) f⟩`. -/
theorem integral_conj_theta_mul_theta (h_rank : 2 * card n < card m) (a b : AutChar E)
    {f : 𝒮 (S.hom T)} (hf : IsClean f) (f' : 𝒮 (S.hom T)) (g g' : G E s) :
    ∫ x : G E t, conj (θ (S.hom T) (pairWeil S T a b (g', x) f')) *
        θ (S.hom T) (pairWeil S T a b (g, x) f) ∂T.quotMeasure =
      T.quotMeasure.real Set.univ * ∑' γ : S.Γ, weilMatrixCoeff b f f' (g'⁻¹ * (γ * g)) := by
  -- Siegel–Weil turns the integral into a sum over the Lagrangians of `S ⊕ S⁻`; only the graphs
  -- of isometries contribute, each once.
  let d : 𝒮 ((S.sum S.neg).hom T) :=
    doubleDatum (pairWeil S T 1 b (g', 1) f') (pairWeil S T 1 b (g, 1) f)
  let e : U S.J ≃ S.Γ := .ofInjective _ S.ratEmbed_injective
  have h_support : Function.support (fun L : Lagrangian (S.sum S.neg) ↦ L.zeroTerm T d) ⊆
      Set.range fun δ : U S.J ↦ (graphSplitting S δ⁻¹).lagrangian :=
    exists_graph_eq_of_zeroTerm_ne_zero hf
  obtain ⟨-, h_integral⟩ := (siegel_weil T (graphSplitting S 1) h_rank).2 d
  calc _ = T.quotMeasure.real Set.univ * ∑' L : Lagrangian (S.sum S.neg), L.zeroTerm T d := by
        simp_rw [← theta_splitWeil_doubleDatum a b, ← h_integral, d]
    _ = _ := by
        rw [← graphSplitting_lagrangian_injective.tsum_eq h_support, ← e.tsum_eq]
        exact congrArg _ (tsum_congr (zeroTerm_graphSplitting_doubleDatum b f f' g g'))

open _root_.ContinuousLinearMap in
/-- Let the rank of `T` exceed twice that of `S`. There is a finite constant `C` such that, with
absolute values inside, both sides of the doubling identity (the integral of the product of two
theta kernels over `[U(T)]` and the sum of matrix coefficients over the rational points of `U(S)`)
are at most `C ‖ω(g') f'‖ ‖ω(g) f‖`. -/
lemma exists_doubling_bound (h_rank : 2 * card n < card m) : ∃ C : ENNReal, C ≠ ⊤ ∧
    ∀ (a b : AutChar E) (f f' : 𝒮 (S.hom T)) (g g' : G E s),
      ∫⁻ x : G E t, ‖conj (θ (S.hom T) (pairWeil S T a b (g', x) f')) *
          θ (S.hom T) (pairWeil S T a b (g, x) f)‖ₑ ∂T.quotMeasure ≤
        C * (‖pairWeil S T 1 b (g', 1) f'‖ₑ * ‖pairWeil S T 1 b (g, 1) f‖ₑ) ∧
      ∑' γ : S.Γ, ‖weilMatrixCoeff b f f' (g'⁻¹ * (γ * g))‖ₑ ≤
        C * (‖pairWeil S T 1 b (g', 1) f'‖ₑ * ‖pairWeil S T 1 b (g, 1) f‖ₑ) := by
  -- The theta kernel of `S ⊕ S⁻, T` at a datum `d` is at most `N x * ‖d‖` with `N` integrable, and
  -- the sum `Z` of the norms of the terms of the graphs is finite by the Siegel–Weil theorem.
  obtain ⟨N, hN_meas, hN_int, hN⟩ := theta_normalisedTorus_le T (graphSplitting S 1) h_rank
  have h_kernel (x : G E t) (d : 𝒮 ((S.sum S.neg).hom T)) :
      ‖θ ((S.sum S.neg).hom T) (splitWeil (S.sum S.neg) T (1, x) d)‖ₑ ≤ N x * ‖d‖ₑ := by
    simpa [-theta_apply] using hN x 0 d
  let Z : ENNReal := ∑' δ : U S.J, ‖(graphSplitting S δ⁻¹).lagrangian.zeroTerm T‖ₑ
  have hZ : Z ≠ ⊤ := tsum_enorm_ne_top_iff_summable_norm.2 <|
    (siegel_weil T (graphSplitting S 1) h_rank).1.comp_injective graphSplitting_lagrangian_injective
  refine ⟨(∫⁻ x, N x ∂T.quotMeasure + Z) * ‖doubleDatum (S := S) (T := T)‖ₑ, by finiteness,
    fun a b f f' g g' ↦ ?_⟩
  let d : 𝒮 ((S.sum S.neg).hom T) :=
    doubleDatum (pairWeil S T 1 b (g', 1) f') (pairWeil S T 1 b (g, 1) f)
  have hd : ‖d‖ₑ ≤ ‖doubleDatum (S := S) (T := T)‖ₑ *
      (‖pairWeil S T 1 b (g', 1) f'‖ₑ * ‖pairWeil S T 1 b (g, 1) f‖ₑ) :=
    (le_opENorm₂ ..).trans_eq (mul_assoc ..)
  constructor
  · calc _ ≤ (∫⁻ x, N x ∂T.quotMeasure) * ‖d‖ₑ := by
          simp_rw [← theta_splitWeil_doubleDatum a b, ← lintegral_mul_const _ hN_meas]
          exact lintegral_mono fun x ↦ h_kernel x d
      _ ≤ _ := by grw [hd, mul_assoc, ← le_self_add]
  · let e : U S.J ≃ S.Γ := .ofInjective _ S.ratEmbed_injective
    calc _ ≤ Z * ‖d‖ₑ := by
          rw [← e.tsum_eq, ← ENNReal.tsum_mul_right]
          refine ENNReal.tsum_le_tsum fun δ ↦ .trans (le_of_eq ?_) (le_opENorm _ d)
          exact congrArg enorm (zeroTerm_graphSplitting_doubleDatum b f f' g g' δ).symm
      _ ≤ _ := by grw [hd, mul_assoc, ← le_add_self]

open _root_.ContinuousLinearMap in
/-- Let the rank of `T` exceed twice that of `S`. For any data `f`, `f'`, both sides of the doubling
identity, with absolute values inside (the integral over `[U(T)]` and the sum over the rational
points of `U(S)`), are at most a finite constant times a common power of the heights `S.height`
of `g` and `g'`. -/
lemma exists_doubling_le_height (h_rank : 2 * card n < card m) (a b : AutChar E)
    (f f' : 𝒮 (S.hom T)) : ∃ (l : ℕ) (C : ENNReal), C ≠ ⊤ ∧ ∀ g g' : G E s,
      ∫⁻ x : G E t, ‖conj (θ (S.hom T) (pairWeil S T a b (g', x) f')) *
          θ (S.hom T) (pairWeil S T a b (g, x) f)‖ₑ ∂T.quotMeasure ≤
        C * (.ofReal (S.height g' ^ l) * .ofReal (S.height g ^ l)) ∧
      ∑' γ : S.Γ, ‖weilMatrixCoeff b f f' (g'⁻¹ * (γ * g))‖ₑ ≤
        C * (.ofReal (S.height g' ^ l) * .ofReal (S.height g ^ l)) := by
  -- Both sides are invariant under rational points, so `g` may be replaced by a point `η g * g` at
  -- which `ω` grows at most like a power of the height.
  obtain ⟨C, hC, h_bound⟩ := exists_doubling_bound (S := S) (T := T) h_rank
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ∀ g : G E s, ∃ γ ∈ S.Γ,
      ‖pairWeil S T 1 b (γ * g, 1)‖ ≤ 2 ^ l * S.height g ^ l :=
    ((pairThetaKer S T 1 b).swap.eventually_exists_norm_omega_le_mul_height_pow 1).exists
  choose η hη h_growth using hl
  have h_norm (φ : 𝒮 (S.hom T)) (g : G E s) : ‖pairWeil S T 1 b (η g * g, 1) φ‖ₑ ≤
      2 ^ l * ‖φ‖ₑ * .ofReal (S.height g ^ l) := by
    grw [le_opENorm, ← ofReal_norm, h_growth, ENNReal.ofReal_mul (by positivity), mul_right_comm]
    simp
  refine ⟨l, C * (2 ^ l * ‖f'‖ₑ * (2 ^ l * ‖f‖ₑ)), by finiteness, fun g g' ↦ ?_⟩
  have h_inv (φ : 𝒮 (S.hom T)) (g : G E s) (x : G E t) :
      θ (S.hom T) (pairWeil S T a b (η g * g, x) φ) = θ (S.hom T) (pairWeil S T a b (g, x) φ) :=
    (pairThetaKer S T a b).theta_rat_mul _ (hη g) g
  let e : S.Γ ≃ S.Γ := .trans (.mulLeft ⟨η g', hη g'⟩⁻¹) (.mulRight ⟨η g, hη g⟩)
  have h_shift : ∑' γ : S.Γ, ‖weilMatrixCoeff b f f' (g'⁻¹ * (γ * g))‖ₑ =
      ∑' γ : S.Γ, ‖weilMatrixCoeff b f f' ((η g' * g')⁻¹ * (γ * (η g * g)))‖ₑ := by
    rw [← e.tsum_eq]
    simp [e, mul_assoc]
  have h_moved := h_bound a b f f' (η g * g) (η g' * g')
  simp only [h_inv, ← h_shift] at h_moved
  grw [h_norm, h_norm, mul_mul_mul_comm, ← mul_assoc C] at h_moved
  exact h_moved

open _root_.ContinuousLinearMap _root_.GRHReadable.Continuous _root_.Continuous in
/-- The inner product formula before the choice of a sharp datum. Let `2 n < m` for the ranks of
`S`, `T`, let `f` be clean (`IsClean`) and `f'` any datum (by default `f`); `a`, `b` are the
characters that twist the Weil representation `ω`. For automorphic `y`, `y'` of rapid decay
(`rapidFunctions`), the Petersson product of the theta lifts `⟨Θ_{f'} y', Θ_f y⟩` (`lift`,
`petersson`) is the volume of `[U(T)]` times `∫ ⟨f', ω(g) f⟩ ⟨y', R(g) y⟩ dg` over the adelic
points of `U(S)`, with `⟨f', ω(g) f⟩ = weilMatrixCoeff b f f' g` and `R` the right translation,
and this integral converges absolutely. -/
theorem inner_product_formula (h_rank : 2 * card n < card m) (a b : AutChar E)
    {f : 𝒮 (S.hom T)} (hf : IsClean f) {y y' : G E s → ℂ} (hy : y ∈ S.rapidFunctions)
    (hy' : y' ∈ S.rapidFunctions) (f' : 𝒮 (S.hom T) := f) :
    let k (g : G E s) : ℂ :=
      weilMatrixCoeff b f f' g * S.petersson y' (rightRegular ℂ (G E s) ℂ g y)
    Integrable k ∧
    T.petersson (lift (pairThetaKer S T a b) f' y') (lift (pairThetaKer S T a b) f y) =
      T.quotMeasure.real Set.univ * ∫ g : G E s, k g := by
  -- Integrate the doubling identity against `conj (y' g') * y g` over `[U(S)] × [U(S)]`; the sum
  -- over the rational points unfolds one of the two integrals.
  let Θ (g g' : G E s) (x : G E t) : ℂ :=
    conj (θ (S.hom T) (pairWeil S T a b (g', x) f')) * θ (S.hom T) (pairWeil S T a b (g, x) f)
  let Φ (p : G E s × G E s) : ℂ := weilMatrixCoeff b f f' p.2 * (conj (y' p.1) * y (p.1 * p.2))
  obtain ⟨hy_aut, hy_rapid⟩ := hy
  obtain ⟨hy'_aut, hy'_rapid⟩ := hy'
  have hy_cont : Continuous y := hy_aut.continuous
  have hy'_cont : Continuous y' := hy'_aut.continuous
  -- Convergence: the decay of `y` and `y'` beats the powers of the heights.
  obtain ⟨l, C, hC, h_bound⟩ := exists_doubling_le_height h_rank a b f f'
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ g : G E s, ‖y g‖ * S.height g ^ l ≤ B := hy_rapid l
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, ∀ g : G E s, ‖y' g‖ * S.height g ^ l ≤ B' := hy'_rapid l
  have h_finite : ∫⁻ _ : G E s × G E s, C * (.ofReal B' * .ofReal B)
      ∂S.quotMeasure.prod S.quotMeasure < ⊤ := lintegral_const_lt_top (by finiteness)
  -- Unfolding turns the double integral of the sum over `S.Γ` into the integral of `Φ`.
  have h_unfold := measurePreserving_quotMeasure_unfold S
  have hΦ_unfold (g g' : G E s) (γ : S.Γ) : Φ (g', g'⁻¹ * (γ * g)) =
      conj (y' g') * y g * weilMatrixCoeff b f f' (g'⁻¹ * (γ * g)) := by
    simp only [Φ, mul_inv_cancel_left, hy_aut.rat_mul γ γ.2]
    exact mul_comm ..
  have hΦ : Integrable Φ (S.quotMeasure.prod volume) := by
    refine ⟨aestronglyMeasurable (by fun_prop), h_finite.trans_le' ?_⟩
    grw [← h_unfold.lintegral_comp (by fun_prop), lintegral_prod_le]
    gcongr with p
    calc ∫⁻ γ : S.Γ, ‖Φ (p.1, p.1⁻¹ * (γ * p.2))‖ₑ ∂.count
        = ‖y' p.1‖ₑ * ‖y p.2‖ₑ * ∑' γ : S.Γ, ‖weilMatrixCoeff b f f' (p.1⁻¹ * (γ * p.2))‖ₑ := by
          simp [lintegral_count, hΦ_unfold, enorm_mul, ENNReal.tsum_mul_left]
      _ ≤ _ := by grw [(h_bound p.2 p.1).2, enorm_mul_height_pow_le hB hB']
  have h_swap : Integrable
      (Function.uncurry fun (p : G E s × G E s) x ↦ conj (y' p.1) * y p.2 * Θ p.2 p.1 x)
      ((S.quotMeasure.prod S.quotMeasure).prod T.quotMeasure) := by
    refine ⟨by fun_prop, h_finite.trans_le' ?_⟩
    grw [lintegral_prod_le]
    gcongr with p
    calc ∫⁻ x, ‖conj (y' p.1) * y p.2 * Θ p.2 p.1 x‖ₑ ∂T.quotMeasure
        = ‖y' p.1‖ₑ * ‖y p.2‖ₑ * ∫⁻ x, ‖Θ p.2 p.1 x‖ₑ ∂T.quotMeasure := by
          simp [enorm_mul, lintegral_const_mul', ENNReal.mul_eq_top]
      _ ≤ _ := by grw [(h_bound p.2 p.1).1, enorm_mul_height_pow_le hB hB']
  have h_fubini (g : G E s) : weilMatrixCoeff b f f' g *
      S.petersson y' (rightRegular ℂ (G E s) ℂ g y) = ∫ g', Φ (g', g) ∂S.quotMeasure := by
    simp [Space.petersson, Φ, integral_const_mul]
  simp only [h_fubini]
  refine ⟨hΦ.integral_prod_right, ?_⟩
  calc _ = ∫ x, ∫ p : G E s × G E s, conj (y' p.1) * y p.2 * Θ p.2 p.1 x
          ∂S.quotMeasure.prod S.quotMeasure ∂T.quotMeasure := by
        simp_rw [petersson, lift, ← integral_conj, ← integral_prod_mul]
        congr! 4 with x p
        simp only [Θ, map_mul]
        ring
    _ = ∫ p : G E s × G E s, T.quotMeasure.real Set.univ *
          ∑' γ : S.Γ, Φ (p.1, p.1⁻¹ * (γ * p.2)) ∂S.quotMeasure.prod S.quotMeasure := by
        rw [← integral_integral_swap h_swap]
        simp_rw [integral_const_mul (conj (y' _) * y _), Θ,
          integral_conj_theta_mul_theta h_rank a b hf, hΦ_unfold, tsum_mul_left]
        exact integral_congr_ae (.of_forall fun p ↦ mul_left_comm ..)
    _ = T.quotMeasure.real Set.univ * ∫ g, ∫ g', Φ (g', g) ∂S.quotMeasure := by
        rw [integral_const_mul, ← integral_prod_symm _ hΦ, ← (h_unfold.fubini hΦ).2]
        simp_rw [integral_count_eq_tsum]

/-! ### The coefficient of the vacuum -/

/-! ### An integral isotropic frame -/

end New.SiegelWeil

end InnerProductFormula

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.RallisInner.SharpData
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rallis' inner product formula for sharp data and injectivity of the theta lift

This file proves Rallis' inner product formula for the theta lift `New.Space.lift` from `U(S)` to
`U(T)` when `rk T > 2 rk S`, for data `v ⊗ F` with `F` sharp (`New.SiegelWeil.IsSharp`). It starts
from `New.SiegelWeil.inner_product_formula`. For `v` an edge from type `e`, the lift is injective
on `J`-invariant forms of type `e`. The file then derives `IsSharp` from `New.SiegelWeil.IsSharpFn`,
a condition on a level `J` and a function `Ψ` on matrices modulo 𝔪, if all signs of `S` agree or
𝔪 ≠ (1), with `S₀` the set of places of 𝔪𝔪̄ and the mass `c` the mean of `|Ψ|²` over the index of
`J`. Finally it computes the vacuum sum in rank one as a partial Hecke L-value over a partial
Euler product.

## Main definitions and results

* `New.SiegelWeil.IsSharp.petersson_lift_eq_integral`: for a sharp datum the Petersson product
  (`New.Space.petersson`) of two lifts is a real integral against the series
  `New.SiegelWeil.rallisSeries` of the places off `S₀`. The finite points are cut into cosets in
  `New.SiegelWeil.IsSharp.hasSum_integral_weilMatrixCoeff_mul`.
* `New.SiegelWeil.exists_petersson_formLift_eq_rallisSeries`: for `v` an edge (`New.IsEdge`) from
  type `e`, the lift is injective on `J`-invariant forms of type `e`, and the product of two lifts
  is a multiple of the pairing with the series; `New.SiegelWeil.rallis_inner_product_cosetTerm`
  expands the series.
* `New.SiegelWeil.IsSharpFn.isSharp`: if all signs of `S` agree or 𝔪 ≠ (1), a function on matrices
  modulo 𝔪 that is sharp for a level J (`New.SiegelWeil.IsSharpFn`) gives a finite datum whose
  matrix coefficient is constant on J and zero at the other points integral off 𝔪𝔪̄
  (`New.SiegelWeil.IsSharp`). `New.SiegelWeil.isSharp_vacuumDatum_of_mul_eq_one` is the case of the
  principal level.
* `New.vacuumSum_eq_L_div_eulerProd`: in rank one and for target rank 2k with k > 1, the sum
  `New.SiegelWeil.vacuumSum` of the vacuum coefficient over the cosets at the places off a set and
  its conjugate, where the tame part is trivial, is a partial Hecke L-value at k over the partial
  Euler product of the signs `New.placeSign` (a partial value of ζ_F at 2k if E is unramified
  over its real subfield F).

Notions from other files:
* `New.Space.integrated`: the datum v ⊗ F = ∫ v(y) ϱ(y) F dy, for v in the Fock model and ϱ the
  Heisenberg operators of the real vectors y.
* `New.IsEdge`: what the formula uses of the real vector v and the types e, e'. The vector of the
  joint harmonic of corresponding parameters is an edge between the types of these parameters
  (`New.ParamsCorrespond.isEdge_jointHarmonic`).
* `New.Modulus.liftFn`: a function of vectors modulo 𝔪, read on finite adelic vectors: its value at
  the reduction if the components at the places of 𝔪 are integral, and 0 otherwise.
* `New.SiegelWeil.IsSharp` (from `Lib.SiegelWeil.RallisInner.Doubling`): `F` is a vacuum off a
  set `S₀` of places; at the finite points integral off `S₀` the coefficient `⟨F, ω(g) F⟩` is
  `⟨F, F⟩` on `J ∩ stdLevel E n` and zero otherwise, and `⟨F, F⟩` over the index of
  `J ∩ stdLevel E n` in `stdLevel E n` is the mass `c`.

## Relation to the literature

Rallis inner product formula by doubling. Here the unramified integrals are left as a convergent
sum over cosets. For its sources see `Lib.SiegelWeil.RallisInner.Doubling`.

Non-vanishing of theta lifts in large rank. Here it is proved for unitary groups with target rank
more than twice the source rank, for finite data sharp at a level and without L-functions. If the
lift vanishes, the real matrix coefficient of the datum convolves the form to zero. Source:
S. Rallis, Injectivity properties of liftings associated to Weil representations, Compositio 52
(1984); J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic quotients,
Crelle 428 (1992).

Critical Hecke L-values of CM fields as squared norms of theta lifts from U(1). Here the values are
taken at integers k at least 2, and the trivial character of U(1) is lifted to a definite U(2k),
with the tame Hecke character entering through the splitting. The squared norm is an explicit
constant times the L-value, and the lift is integral. Galois conjugates of the lift belong to
conjugate characters. This file contains only the local sum and the Euler product; the norm formula
is `New.LValueData.inner_trivialLift_self_eq_L`. Source: G. Shimura, On some arithmetic properties
of modular forms of one and several variables, Ann. of Math. 102 (1975); method: T. Yang, Theta
liftings and Hecke L-functions, J. reine angew. Math. 485 (1997); Harris, Li, Skinner, The Rallis
inner product formula and p-adic L-functions (2005); Finis, Ann. of Math. 163 (2006).
-/

noncomputable section

/-!
## Rallis' inner product formula for sharp data, and injectivity

Rallis' inner product formula for the theta lift `New.Space.lift` from `U(S)` to `U(T)` in the range
`rk T > 2 rk S`, for data `φ = v ⊗ F` (`New.Space.integrated`) with `v` in the Fock space and `F` a
sharp finite datum (`New.SiegelWeil.IsSharp`): a vacuum off a set `S₀` of places, whose matrix
coefficient at the points integral off `S₀` is supported on `J ∩ stdLevel E n` and constant there,
of mass `c`.

The proofs start from the doubling formula `New.SiegelWeil.inner_product_formula`, an integral over
`U(S)(𝔸)`.
-/

namespace New.SiegelWeil

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Space _root_.Fintype _root_.GRHReadable.Set _root_.Set

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {a b : AutChar E}
  {S₀ : Set (FinPlace E)} {J : Subgroup (Gf E n)} {c : ℂ} {T : Space E m t} {F : 𝒮 (S.hom T)}
  {γ' : NumberField.InfinitePlace E → ℤ} {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
  {y : G E s → ℂ}

/-- Inner product formula. Let `2 * card n < card m`, let `F` be sharp for `J` off `S₀` with mass
`c` (see `IsSharp`), let `v` be a Fock-space vector, and let `Θ` be the lift by `v ⊗ F` for the
characters `a`, `b`. Let `y`, `y'` be rapidly decreasing automorphic functions with `y` fixed by
`J`. Let `z = rallisSeries (card m) b S₀ᶜ y` be the series `∑ mc(q) R(q) y` over the cosets `q` of
the finite points integral at `S₀ᶜ`, with `mc` the vacuum coefficient. Then `⟨Θ y', Θ y⟩` equals the
volume of `[U(T)]` times `c` times the absolutely convergent integral of `⟨v, Ω(x) v⟩ ⟨y', R(x) z⟩`
over the real points `x` of `U(S)`. Here `R` is right translation and
`Ω(x) = realPairWeil γ γ' (x, 1)`, with `γ'` the weight of `b` and `γ` arbitrary. -/
theorem IsSharp.petersson_lift_eq_integral {S₀ : Set (FinPlace E)} {F : 𝒮 (S.hom T)}
    {J : Subgroup (Gf E n)} {c : ℂ} (hF : IsSharp b S₀ F J c) [b.HasWeight γ' ψ]
    (h_rank : 2 * card n < card m) (a : AutChar E) (γ : NumberField.InfinitePlace E → ℤ)
    (v : PairFock E s t) {y y' : G E s → ℂ} (hy : y ∈ S.rapidFunctions)
    (hy' : y' ∈ S.rapidFunctions) (hJ : HasLevel y J) :
    Integrable (fun x : GInf E s ↦ fockInner v (realPairWeil γ γ' (x, 1) v) *
      S.petersson y' fun g : G E s ↦ rallisSeries (card m) b S₀ᶜ y (g * (x, 1))) ∧
    T.petersson (lift (pairThetaKer S T a b) (integrated (S.hom T) v F) y')
        (lift (pairThetaKer S T a b) (integrated (S.hom T) v F) y) =
      T.quotMeasure.real Set.univ * c * ∫ x : GInf E s, fockInner v (realPairWeil γ γ' (x, 1) v) *
        S.petersson y' fun g : G E s ↦ rallisSeries (card m) b S₀ᶜ y (g * (x, 1)) := by
  -- `inner_product_formula` gives the product as an absolutely convergent adelic integral;
  -- integrate first over the finite points.
  let φ : 𝒮 (S.hom T) := integrated (S.hom T) v F
  let P (g : G E s) : ℂ := S.petersson y' fun g' ↦ y (g' * g)
  obtain ⟨h_int, h_adelic⟩ : Integrable (fun g : G E s ↦ weilMatrixCoeff b φ φ g * P g) volume ∧
      T.petersson (lift (pairThetaKer S T a b) φ y') (lift (pairThetaKer S T a b) φ y) =
        T.quotMeasure.real Set.univ * ∫ g, weilMatrixCoeff b φ φ g * P g :=
    inner_product_formula h_rank a b (hF.clean v) hy hy'
  obtain ⟨y_aut : S.IsAutomorphic y, y_rapid : S.IsRapid y⟩ := hy
  obtain ⟨y'_aut : S.IsAutomorphic y', y'_rapid : S.IsRapid y'⟩ := hy'
  have y_bdd : IsBoundedMeasurable y := .of_continuous y_rapid.bounded y_aut.continuous
  have y'_int : Integrable y' S.quotMeasure := y'_rapid.integrable y'_aut.continuous
  have h_level (x : GInf E s) (k : Gf E n) (hk : k ∈ J) (g : Gf E n) : P (x, g * k) = P (x, g) := by
    have h_split : ((x, g * k) : G E s) = (x, g) * (1, k) := by simp
    simp only [P, h_split, ← mul_assoc, hJ k hk]
  have h_finite : ∀ᵐ x : GInf E s, ∫ g : Gf E n, weilMatrixCoeff b φ φ (x, g) * P (x, g) =
      c * (fockInner v (realPairWeil γ γ' (x, 1) v) *
        S.petersson y' fun g ↦ rallisSeries (card m) b S₀ᶜ y (g * (x, 1))) := by
    filter_upwards [h_int.prod_right_ae] with x hx
    have h_series : HasSum (fun q : Gf E n ⧸ localLevel n S₀ᶜ ↦
        vacuumCoeff (card m) b (cosetRep q).val * P (x, (cosetRep q).val))
        (S.petersson y' fun g ↦ rallisSeries (card m) b S₀ᶜ y (g * (x, 1))) := by
      simpa [P, mul_assoc] using hasSum_petersson_rallisSeries h_rank b S₀ᶜ y_bdd y'_int (x, 1)
    exact (hF.hasSum_integral_weilMatrixCoeff_mul γ v x (h_level x) hx).unique
      ((h_series.mul_left _).mul_left c)
  refine ⟨(integrable_const_mul_iff hF.mass_ne_zero.isUnit _).1
    (h_int.integral_prod_left.congr h_finite), ?_⟩
  rw [h_adelic, Measure.volume_eq_prod, integral_prod _ h_int, integral_congr_ae h_finite,
    integral_const_mul, mul_assoc]

/-- Injectivity and norm of the lift, in Weil's range `2 * card n < card m`. Let the vector `v` of
the Fock space be an edge (a real datum that carries type `e` to type `e'`, such as the vector of
the joint harmonic of corresponding parameters) for the weights `γ`, `γ'`. There is `C ≠ 0`,
depending only on these real data and the spaces, with the following property. Let `a`, `b` be
characters of weights `γ`, `γ'`, let the finite datum `F` be sharp for `J`
off `S₀`, of mass `c` (see `IsSharp`), and let `L` be the lift by `v ⊗ F`. On the forms `y` of type
`e` fixed by `J` the lift is injective, and `⟨L y', L y⟩` is `C c` times the Petersson product of
`y'` with the series `rallisSeries` of `y` off `S₀`, for all forms `y'` of type `e`. -/
theorem exists_petersson_formLift_eq_rallisSeries {γ : NumberField.InfinitePlace E → ℤ}
    {v : PairFock E s t} {e : GInf E s → ℂ} {e' : GInf E t → ℂ}
    (h_edge : IsEdge (realPairWeil γ γ') e e' v) (h_rank : 2 * card n < card m) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ (a b : AutChar E) {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
      {S₀ : Set (FinPlace E)} {J : Subgroup (Gf E n)} {F : 𝒮 (S.hom T)} {c : ℂ}
      [a.HasWeight γ ψ] [b.HasWeight γ' ψ'], IsSharp b S₀ F J c →
      ∀ y : S.Form e, HasLevel y J →
        let L : S.Form e →ₗ[ℂ] T.Form e' :=
          formLift (pairThetaKer S T a b) e e' ((S.hom T).integrated v F)
        (L y = 0 → y = 0) ∧
        ∀ y' : S.Form e,
          T.petersson (L y') (L y) = C * c * S.petersson y' (rallisSeries (card m) b S₀ᶜ y) := by
  -- The real integral `Z` of `⟨v, Ω(x) v⟩` against the coefficient of the type `e` is not zero for
  -- an edge.
  let Z : ℂ :=
    ∫ x : GInf E s, fockInner v (realPairWeil γ γ' (x, 1) v) * (starRingEnd ℂ (e x) / e 1)
  have hZ : Z ≠ 0 := h_edge.zetaIntegral_ne_zero
  refine ⟨T.quotMeasure.real univ * Z, by simp [hZ, measureReal_univ_ne_zero], ?_⟩
  intro a b ψ ψ' S₀ J F c _ _ hF y hJ
  -- Forms of type `e` are rapid, and on them `formLift` is the lift of functions.
  have h_arr : IsArrow (pairThetaKer S T a b) e e' ((S.hom T).integrated v F) :=
    (h_edge.isArrow a b hF.mem_finitePart).1
  simp only [h_arr.coe_formLift]
  -- On forms of type `e`, real translates scale the Petersson product by `conj (e x) / e 1`.
  have h_real (y' z : S.Form e) : ∫ x : GInf E s, fockInner v (realPairWeil γ γ' (x, 1) v) *
      S.petersson y' (fun g : G E s ↦ z.val (g * (x, 1))) = Z * S.petersson y' z := by
    simp [y'.property.petersson_real_translate h_edge.isCuspKernel_source z.property, ← mul_assoc,
      Z, integral_mul_const]
  -- The series `z` of `y` is a form of type `e`, so the real integral of the inner product formula
  -- is `h_real` for `z`.
  have y_level : HasLevel y (stdLevel E n ⊓ Gf.supportedOn n S₀ᶜ) :=
    fun k hk ↦ hJ k (hF.inf_supportedOn_le hk)
  obtain ⟨z : S.Form e, -, hz : ⇑z = rallisSeries (card m) b S₀ᶜ y⟩ :=
    exists_form_eq_rallisSeries h_rank hF.isUnramifiedOn le_rfl
      (inf_le_left.trans stdLevel_le_localLevel) y_level
  rw [← hz]
  set Θ : (G E s → ℂ) → G E t → ℂ := lift (pairThetaKer S T a b) ((S.hom T).integrated v F)
  have h_norm (y' : S.Form e) :
      T.petersson (Θ y') (Θ y) = T.quotMeasure.real univ * Z * c * S.petersson y' z := by
    obtain ⟨y_rapid, -⟩ := h_arr y
    obtain ⟨y'_rapid, -⟩ := h_arr y'
    obtain ⟨-, h_integral⟩ := hF.petersson_lift_eq_integral h_rank a γ v y_rapid y'_rapid hJ
    rw [h_integral, ← hz, h_real y' z]
    ring
  refine ⟨fun h_zero ↦ ?_, h_norm⟩
  -- If the lift vanishes, `z` is orthogonal to itself; and the series is injective.
  have h_lift : Θ y = 0 := (h_arr.coe_formLift y).symm.trans (congrArg Subtype.val h_zero)
  have z_zero : z = 0 := by
    have h_inner : T.petersson (Θ z) (Θ y) =
        T.quotMeasure.real univ * Z * c * S.petersson z z := h_norm z
    rw [h_lift, ← inner_eq_petersson] at h_inner
    simpa [petersson, hZ, hF.mass_ne_zero, measureReal_univ_ne_zero] using h_inner
  have h_series : rallisSeries (card m) b S₀ᶜ y = 0 := hz.symm.trans (congrArg Subtype.val z_zero)
  exact Subtype.ext (eq_zero_of_rallisSeries_eq_zero h_rank hF.isUnramifiedOn y.property.bounded
    y_level h_series)

/-- Rallis' inner product formula with the series written out as a sum over cosets. Let
`2 * card n < card m` and let `v` be an edge from type `e` to type `e'` for the weights `γ`, `γ'`.
There is `A ≠ 0`, depending only on the spaces `S`, `T` and the real data, with the following
property. Let `a`, `b` be characters of weights `γ`, `γ'`, let the finite datum `F` be sharp for `J`
off `S₀`, of mass `c`, and let `L` be the lift by `v ⊗ F`. Then `L` is injective on the forms of
type `e` fixed by `J`, and for such a form `y` and any form `y'` of type `e`, `⟨L y', L y⟩` is the
absolutely convergent sum of `A * c` times `cosetTerm` (the vacuum coefficient at `q` times
`⟨y', R(q) y⟩`) over the cosets `q` of the points integral off `S₀`. -/
lemma rallis_inner_product_cosetTerm {γ : NumberField.InfinitePlace E → ℤ} {v : PairFock E s t}
    {e : GInf E s → ℂ} {e' : GInf E t → ℂ} (h_edge : IsEdge (realPairWeil γ γ') e e' v)
    (h_rank : 2 * card n < card m) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ (a b : AutChar E) {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
      {S₀ : Set (FinPlace E)} {J : Subgroup (Gf E n)} {F : 𝒮 (S.hom T)} {c : ℂ}
      [a.HasWeight γ ψ] [b.HasWeight γ' ψ'], IsSharp b S₀ F J c →
      ∀ y : S.Form e, HasLevel y J →
        let L : S.Form e →ₗ[ℂ] T.Form e' :=
          formLift (pairThetaKer S T a b) e e' ((S.hom T).integrated v F)
        (L y = 0 → y = 0) ∧
        ∀ y' : S.Form e,
          HasSum (fun q : Gf E n ⧸ localLevel n S₀ᶜ ↦ A * c * cosetTerm (card m) b S₀ᶜ y' y q)
            (T.petersson (L y') (L y)) := by
  obtain ⟨C, hC, h_rallis⟩ :=
    exists_petersson_formLift_eq_rallisSeries (S := S) (T := T) h_edge h_rank
  refine ⟨C, hC, ?_⟩
  intro a b ψ ψ' S₀ J F c _ _ hF y hJ L
  obtain ⟨h_inj, h_norm⟩ : (L y = 0 → y = 0) ∧ ∀ y' : S.Form e,
      T.petersson (L y') (L y) = C * c * S.petersson y' (rallisSeries (card m) b S₀ᶜ y) :=
    h_rallis a b hF y hJ
  refine ⟨h_inj, fun y' ↦ ?_⟩
  -- Expand the pairing with the series term by term.
  have h_series : HasSum (fun q : Gf E n ⧸ localLevel n S₀ᶜ ↦
      vacuumCoeff (card m) b (cosetRep q).val *
        S.petersson y' fun g : G E s ↦ y (g * (1, (cosetRep q).val)))
      (S.petersson y' (rallisSeries (card m) b S₀ᶜ y)) := by
    simpa only [mul_one] using hasSum_petersson_rallisSeries h_rank b S₀ᶜ
      y.property.isBoundedMeasurable (y'.property.memLp.integrable one_le_two) 1
  rw [h_norm y']
  exact h_series.mul_left (C * c)

end New.SiegelWeil

/-!
## Sharp data modulo 𝔪 and the vacuum sum in rank one

A modulus 𝔪 (`New.Modulus`) is a nonzero ideal of O_E prime to its conjugate; `𝔪.ResidueRing` is
O_E/𝔪 and `𝔪.places` the set of places dividing 𝔪.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.ThetaLift
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta lift of an algebraic form to a larger definite unitary group and its Hecke polynomials

This file constructs the theta lift from the definite unitary group of rank n to that of rank n + s.
The lift is used to separate the Galois representation of a form from those of its lifts. The file
also records how the monic and the reciprocal normalisations of the Hecke polynomial are related.

## Main definitions and results

* `New.exists_theta_lift_heckePoly`: the theta lift of a nonzero form is a nonzero form whose Hecke
  polynomial at split places is the twisted old one times a string of linear factors.

Notions from other files:
* `New.AutChar.HasWeight`: `b.HasWeight c 1` says that `b u = ∏_v u_v ^ c v` whenever `u` has
  integral finite part.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known result: Theta lift to larger rank, the step that reduces even rank to odd rank. Here a
non-zero theta lift in the convergent range from definite U(n) to U(n+s), with s > n, replaces
endoscopic transfer. It keeps spherical places, and its Hecke polynomials are twisted and gain the
string of a character of U(1). Source: Blasius, Rogawski, Motives for Hilbert modular forms, Invent.
Math. 114 (1993) and Shin, Ann. of Math. 173 (2011) for the idea (endoscopic transfer to odd rank);
Harris, Soudry, Taylor, Invent. Math. 112 (1993) for theta lifts with a varying character.
-/

/-!
## The monic Hecke polynomial and the reciprocal one

The two normalisations of the Hecke polynomial at a place `w` agree: `New.heckePoly` (monic of
degree `n` if `t 0 = 1`) at `x ≠ 0` is `x ^ n` times the reciprocal one, `New.heckePolyEval`, at
`x⁻¹`.
-/

/-!
## Theta lift to a larger definite group and Hecke polynomials

`New.stdSpace E n` is the sum of `n` norm forms. `New.AlgForm n κ e` and `New.Space.forms` are
smooth algebraic forms of a given weight. `New.maxCompactAt n w` is the maximal compact subgroup at
`w` and `w̄`. `New.HasHeckePolyAt f w hw P` says that `f` is a spherical Hecke eigenform at the
split place `w` with Hecke polynomial `P`. For a character `b` of `U(1)`, `hb.toAlgebraic k j`
(`New.AutChar.HasWeight.toAlgebraic`) is the algebraic Hecke character
`b (x / x̄) υ ^ (-k) |x| ^ (j - k / 2)`. `New.heckeCoeff ψ ∅ w` is `ψ` at a uniformiser.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.New.Space _root_.GRHReadable.New.SiegelWeil _root_.Fintype

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Algebra _root_.Valued _root_.GRHReadable.New.G _root_.GRHReadable.New.Gf _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.AutChar _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Filter

/-- Rallis' inner product formula makes the theta lift injective on forms of level `J`. Let `b` be
a character of `U(1)` of weight `c`, `v` an edge from type `l` to type `l'` (`IsEdge`), `Ψ` sharp
for `b` and a level `J` (`IsSharp`), and `2 * card n < card n + s`. If the algebraic form of `y`
is not zero and is fixed by `J`, then the algebraic form of the lift of `y` by `v ⊗ Ψ` is not
zero. -/
lemma toAlgForm_formLift_ne_zero {κ κ' : InfinitePlace E → ℕ → ℕ}
    {e c : InfinitePlace E → ℤ} {s : ℕ} {b : AutChar E} (hb : b.HasWeight c 1)
    {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → Fin (card n + s) → ℤ}
    (hl : IsHCParam (n := n) κ e l) (hl' : IsHCParam (n := Fin (card n + s)) κ' 0 l')
    {v : Fock.fockSpace (realSigns E (homSigns 1 1))}
    (h_edge : IsEdge (realPairWeil 0 c) (typeKernel l 1) (typeKernel l' 1) v)
    (h_rank : 2 * card n < card (Fin (card n + s)))
    {S : Set (FinPlace E)} {Ψ : 𝒮 ((stdSpace E n).hom (stdSpace E (Fin (card n + s))))}
    {J : Subgroup (Gf E n)} {mass : ℂ} (h_sharp : IsSharp b S Ψ J mass)
    {y : (stdSpace E n).Form (typeKernel l 1)}
    (hJ : J ≤ rightStabilizer (toAlgForm (stdSpace E n) hl y).val)
    (hy_ne : (toAlgForm (stdSpace E n) hl y).val ≠ 0) :
    (toAlgForm (stdSpace E (Fin (card n + s))) hl'
      (formLift (pairThetaKer (stdSpace E n) (stdSpace E (Fin (card n + s))) 1 b)
        (typeKernel l 1) (typeKernel l' 1) (integrated _ v Ψ) y)).val ≠ 0 := by
  intro h_zero
  have hy_level : HasLevel y J := fun k hk ↦ by
    simp [← ofAlgForm_toAlgForm hl, algFormCoeff, hJ hk _]
  obtain ⟨A, -, h_rallis⟩ := rallis_inner_product_cosetTerm h_edge h_rank
  have hy : y = 0 := (h_rallis 1 b h_sharp y hy_level).1
    ((toAlgForm _ hl').map_eq_zero_iff.mp (Submodule.coe_eq_zero.mp h_zero))
  simp [hy] at hy_ne

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.TestedForms
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MonoidHom end GRHReadable.MonoidHom
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Point forms, Hecke adjoints and false lifts on the definite space of a descent pair

This file studies algebraic forms on the definite space `V = I_n` of a descent pair `O`
(`New.DescentPair`). The pair gives a space `W` of rank `r`, an embedding `O.incl` of `r` into `n`,
and places indexed by `O.ChosenIndex` (the set M of chosen places) and `O.TwistIndex` (the set Q of
the twist). For each `σ ∈ Aut ℂ`, `New.LevelPlaces.LevelForm.innerAt σ` is `σ⁻¹` of the inner
product of the `σ`-conjugates of two forms. Point forms, supported on one class, have explicit inner
products and descents, and the Hecke polynomial `H_w(X)` at a split place has an explicit adjoint
for these pairings. Let `Z` (in use, the space of lifts) lie in the image of a central idempotent
`e₀` and be killed by `H_w(X_*)`, where `X_* = O.liftHeckeRoot w`. On forms orthogonal to the false
lifts, the orthogonal projection (for `σ = 1`) to `Z` does not increase the norm at any `σ`.

## Main definitions and results

* `New.Rows.IsPointLift`, `New.Rows.exists_isPointLift`, `New.Rows.pointLift`: an element `A` of the
  integral level with prescribed columns at `O.ChosenIndex` and rows at `O.TwistIndex`.
* `New.Rows.pointForm`: the point form at `h A`; `New.Rows.inner_pointForm` and
  `New.Rows.normalizedDescent_pointForm` compute its inner products and its descent
  `New.DescentPair.normalizedDescent`, whose finite datum is `New.Rows.pointFormDatum`.
* `New.LevelPlaces.LevelForm.innerAt_heckePolyOnForms` computes the adjoint of `H_w(X)` for the
  pairing `innerAt σ`.
* `New.DescentPair.falseLiftsAt`, `New.DescentPair.IsOrthogonalToFalseLifts`,
  `New.DescentPair.IsTestForm`: false lifts, the forms orthogonal to them, and the integral ones
  among these for a fixed `e₀` and `Z = ker O.normalizedDescent`.
* `New.Selmer.DenominatorLe`: a bound on the ℓ-adic denominator of the projection to a subspace Z.
* `New.DescentPair.normSqAt_starProjection_le`: on forms orthogonal to the false lifts the
  projection to Z does not increase the norm at σ.

Notions from other files:
* `New.DescentPair`: A descent pair: places M and Q, a space W of rank r with numbered basis
  vectors, an embedding of the index set r into the larger index set n, weights k⁺ and k⁻, and a
  character μ whose tame part is trivial off these places.
* `New.DescentPair.FormV`: the algebraic forms on V = I_n with the weight, level and character of
  the pair; the level sits at two finite sets of split places, M and Q.
* `New.DescentPair.heckePolyOnForms`: the operator H_w(X) = ∑_i (−X)^i q^{i(i−1)/2} T_{w,i} on
  forms, for a split place w that, with its conjugate, is off M and Q;
  `New.DescentPair.liftHeckeRoot` w is the value X_* at which it is taken.
* `New.DescentPair.normalizedDescent`: the descent, a linear map from forms Ξ on V to functions on
  U(W)(𝔸): its value at g is the class sum over h, for `New.DescentPair.levelGroup`, of
  `New.DescentPair.conjKernel` at g and h applied to Ξ(h). It is adjoint to the lift from W
  (`New.DescentPair.inner_thetaLift`).
* `New.LevelPlaces.placeAt`: the chosen places and the places of Q as one family, indexed by
  `O.ChosenIndex ⊕ O.TwistIndex`.

## Relation to the literature

See `New.OneLift.ComparisonOperator.GluingMaps` and `New.OneLift.LiftVolumeHeight` for related
work.
-/

/-!
## Point forms with prescribed finite datum: inner products and descent

Moving the point by an element `A` of the integral level changes the block datum `Ψ(T)` of the
descent to `Ψ(A⁻¹ T)`.
-/

namespace New.Rows

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.ComplexConjugate

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] {O : DescentPair E r n}

/-- The point form: the map sending `v` to the form `δ_{h A} (v)`, supported on the class of `h A`,
where `A = pointLift hY e`. The finite datum of its descent is `1[T = Y i]` at `O.ChosenIndex` and
`ψ (det T_e)` at `O.TwistIndex`, with `T_e` the rows `e` of `T` (`pointFormDatum`,
`normalizedDescent_pointForm`). -/
noncomputable def pointForm (h : Gf E n)
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n) :
    (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] O.FormV :=
  classForm O (h * pointLift hY e)

end New.Rows

/-! ## The adjoint of the Hecke polynomial at a split place -/

namespace New

/-!
## False lifts, denominators of lifts and the norm bound for projections

Orthogonal complements and projections refer to the inner product `innerAt 1`.
-/

namespace DescentPair

open _root_.LinearMap _root_.Complex _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.Submodule _root_.LinearMap.IsSymmetric _root_.GRHReadable.MonoidHom _root_.MonoidHom _root_.Module _root_.GRHReadable.Matrix _root_.Matrix

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

/-- The projection `pr` to `Z` has denominator at most `exp β` per dimension and row at `ι`: there
is an operator `Λ` on `Z` with `log |ι (det Λ)| ≥ -dim Z * #r * β` such that, for every form `y`
that is integral at `ι` and has `O.IsOrthogonalToFalseLifts e₀ Zᗮ y`, the form `Λ (pr y)` is
integral at `ι`, and its inner product with every form that is integral at every embedding `ℂ → ℂ_ℓ`
has absolute value at most 1 at `ι`. A form is integral (`integralForms`) at an embedding if all its
values have gauge at most 1 there. -/
def _root_.GRHReadable.New.Selmer.DenominatorLe {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)
    (O : DescentPair E r n) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (β : ℝ) : Prop :=
  ∃ Λ : Module.End ℂ Z, Real.exp (-(finrank ℂ Z * (Fintype.card r * β))) ≤ ‖ι Λ.det‖ ∧
    ∀ y ∈ integralForms (PadicPlace.ofIso ι),
      O.IsOrthogonalToFalseLifts e₀ Zᗮ y →
        (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ integralForms (PadicPlace.ofIso ι) ∧
        ∀ y' : O.FormV, (∀ j : PadicPlace ℓ, y' ∈ integralForms j) →
          ‖ι (inner ℂ y' (Λ (Z.orthogonalProjectionOnto y) : O.FormV))‖ ≤ 1

end DescentPair

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.SelmerHypotheses
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bad places, ℓ-adic avatars and hypotheses on conjugate self-dual representations

Fix data `D`, a prime `ℓ` and a descent pair `O` (`New.DescentPair`) with chosen places
`O.chosenPlace`. This file introduces the bad places and the `ℓ`-adic avatars of characters of
`U(1)`. It states the hypotheses on conjugate self-dual `ℓ`-adic representations `R` of the
absolute Galois group of the CM field `D.E` under which Selmer groups are bounded: conjugate
self-dual representations of given level, main summands and representations of a type. It also
defines lift settings and the idempotents of tuples of types acting on forms. The two primes
`p₀`, `p₁` of the data are `D.levelPrime 0` and `D.levelPrime 1`.

## Main definitions and results

* `New.Selmer.IsConjSelfDual`: `R` is continuous, has a non-degenerate trace form on the span of its
  image, and is conjugate self-dual up to a twist.
* `New.Selmer.IsConjSelfDualOfLevel`: moreover `R` has given jumps and is of finite type at the
  places off a set `S` and at those above `ℓ p₀ p₁`, and has good reduction at those of them prime
  to `p₀ p₁`.
* `New.Selmer.IsMainSummandLike`: the case `S = ∅`, with conditions on the jumps, the ramification
  above `p₀ p₁` and the size of the image.
* `New.Selmer.IsLiftSetting`, `New.Selmer.typeProjection`: descent pairs with type polynomials
  suited to a twist, and the idempotents of tuples of types acting on forms.

Notions from other files:
* `New.DescentPair`: A descent pair: places M and Q, a space W of rank r with numbered basis
  vectors, an embedding of its r indices into a set of n > r indices, weights k⁺ and k⁻, and a
  character μ whose tame part is trivial off these places.
* `New.DescentPair.FormV`: the algebraic forms on the definite space `V = I_n` with the weight and
  level of `O`; the product of the groups `GL_r(k_w)` at the chosen places acts on them.
* `New.conjGal`: The map `g ↦ g^c = c g c`, with `c` complex conjugation.

## Relation to the literature

See `Lib.ClassField.Avatar.LocalGlobalCompatibility` for sources.
-/

noncomputable section

/-!
## Bad places and ℓ-adic avatars of characters of U(1)

For the data `D`, an embedding of `D.E` in `ℚ̄` (`New.Ω`) is fixed.

* `New.Selmer.avatar_conjGal_mul_avatar`: `μ(g^c) μ(g) = cyc(g)^{2j - k}`.
-/

/-!
## The chosen places of the level places

For the level places L = `D.levelPlaces ϑ`, the chosen places of L are chosen in the sense of
`New.Data.IsChosen`, lie above p₀ or p₁ and are outside the modulus of ϑ.
-/

namespace New.Selmer

/-!
## Hypotheses on conjugate self-dual representations for Selmer bounds

* `New.Selmer.twistError`: the number `e'_ℓ` of the twisting theorem.

`New.CoeffRing ℓ` are the rings of integers of finite Galois extensions of `ℚ_ℓ`, and
`∀ᶠ O in .atTop` means for all large ones; `New.ellVal` and `New.CoeffRing.normLength` are
normalised so that `ℓ` counts one.
-/

section RowColumnDefs

open _root_.Fintype _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.Set _root_.Set

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P} [PadicIso ℓ]
  {n : Type} [Fintype n] [DecidableEq n]
  (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ) (ψ : AbsGal D →* PadicAlgCl ℓ) (S : Set (FinPlace D.E))
  (R : GalRep ℓ D.E n)

/-- `R` is continuous, has non-degenerate trace form, and is conjugate self-dual up to twist,
`R^c ≅ R^∨(1 − t)`. Self-duality is stated on traces: `tr R(g^c) = cyc(g)^{1−t} tr R(g⁻¹)` for all
`g`, where `t = 0` is read as `t = 1`. -/
structure IsConjSelfDual : Prop where
  /-- `R` is continuous. -/
  continuous : Continuous R
  /-- The trace form on the span of the image of `R` is non-degenerate. -/
  nondeg : IsTraceNondeg R
  /-- Conjugate self-duality on traces: `tr R(g^c) = cyc(g)^{1 - t} tr R(g⁻¹)`, where
  `cyclotomicInv` is the inverse of the cyclotomic character `cyc`; `t = 0` is read as `t = 1`. -/
  trace_conj (g : Gal(Ω/D.E)) :
      (R (conjGal g)).1.trace = cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ (t - 1) * (R g⁻¹).1.trace

variable (ℓ D) in
/-- The negligible number `e'_ℓ = (4 f + 3) r v_ℓ(D.chosenGroupOrder) + 2 ^ (-ℓ)` that bounds the
Selmer groups, the ramification and the valuations of the `L`-values of a good twist. The integer
`New.Data.chosenGroupOrder` is the order of the product of `GL (D.r * D.t)` over the residue fields
at the chosen places. -/
noncomputable def twistError : NNReal :=
  (4 * D.f + 3) * D.r * padicValNat ℓ D.chosenGroupOrder + (1 / 2) ^ ℓ

/-- The Selmer group of a lattice `ρ` modulo `ℓ ^ m`: the continuous cocycles that are unramified
off `ℓ p₀ p₁`, `Q` and `Q̄`, lie in `H¹_f` above `ℓ` and vanish at the given element `γ`. The last
condition singles out one cocycle in each class when `ρ γ - 1` is invertible. -/
noncomputable def selmerCocycles {O : CoeffRing ℓ} (ρ : AbsGal D →* Matrix n n O)
    (Q : Finset (FinPlace D.E)) (m : ℕ)
    (γ : AbsGal D) : Submodule O (AbsGal D → n → QuotSpan (ℓ ^ m : ↑O)) :=
  selmerModule ρ (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q) (crysRelations ρ)
    (QuotSpan (ℓ ^ m : ↑O)) ⊓ (LinearMap.proj γ).ker

section SelmerLength

variable (γ : AbsGal D) (ζ : intQpBar ℓ)

/-- `u`, `ψ'` and `ζ'` are models over `O` of `R`, `ψ` and `ζ`, and on the twisted lattice `ψ' u`
the element `γ` is the scalar `ζ'`. -/
structure IsTwistedLattice {O : CoeffRing ℓ} (u : AbsGal D →* Matrix n n O) (ψ' : AbsGal D →* O)
    (ζ' : ↑O) : Prop where
  /-- `ζ'` is `ζ`. -/
  scalar_eq : ζ'.1 = ζ
  /-- `u` is a lattice in `R`. -/
  isLatticeIn : IsLatticeIn R u
  /-- `ψ'` is `ψ`. -/
  twist_eq (g : AbsGal D) : ψ' g = ψ g
  /-- `γ` acts on the twisted lattice by the scalar `ζ'`. -/
  apply_eq_smul : twistRep (.id O) ψ' u γ = ζ' • 1
  /-- `ζ' - 1` is a unit. -/
  isUnit_sub_one : IsUnit (ζ' - 1)
  /-- `γ` lies in an inertia group above a place that does not divide `ℓ`. -/
  mem_inertiaAbove : γ ∈ inertiaAbove (placesDividing D.E ℓ)ᶜ

/-- Over all large coefficient rings, `R`, `ψ` and `ζ` have models `u`, `ψ'`, `ζ'` on whose twisted
lattice `γ` acts by the scalar `ζ'` (`IsTwistedLattice`). -/
def HasTwistedLattice : Prop :=
  ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
    ∃ (u : AbsGal D →* Matrix n n O) (ψ' : AbsGal D →* O) (ζ' : ↑O),
      IsTwistedLattice ψ R γ ζ u ψ' ζ'

end SelmerLength

/-- The length of the Selmer group of a lattice `ρ` with coefficients in `Frac(O) / O`: the
continuous cocycles that are unramified off `ℓ p₀ p₁`, `Q` and `Q̄`, lie in `H¹_f` above `ℓ` and
vanish at `γ`. -/
noncomputable def crystallineSelmerLength {n : Type} [Fintype n] [DecidableEq n] {O : CoeffRing ℓ}
    (ρ : AbsGal D →* Matrix n n O) (Q : Finset (FinPlace D.E)) (γ : AbsGal D) : ℕ∞ :=
  divisibleSelmerLength ρ (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q)
    (crysRelations ρ ∪ {Finsupp.single γ 1})

/-- Over all large coefficient rings `O` there are models `u`, `ψ'` and `ζ'` of `R`, `ψ` and `ζ`
such that `γ` acts on the twisted lattice `ψ' u` by the scalar `ζ'` (see `IsTwistedLattice`) and the
Selmer group of `ψ' u` with coefficients in `Frac(O) / O` has length at most `sel`, normalised by
`len O / ℓ = 1`. -/
def HasDivisibleSelmerLengthLe {n : Type} [Fintype n] [DecidableEq n]
    (ψ : AbsGal D →* PadicAlgCl ℓ) (R : GalRep ℓ D.E n) (Q : Finset (FinPlace D.E)) (γ : AbsGal D)
    (ζ : intQpBar ℓ) (sel : ENNReal) : Prop :=
  ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
    ∃ (u : AbsGal D →* Matrix n n O) (ψ' : AbsGal D →* O) (ζ' : ↑O),
      IsTwistedLattice ψ R γ ζ u ψ' ζ' ∧
      O.normLength (crystallineSelmerLength (twistRep (.id O) ψ' u) Q γ) ≤ sel

variable (D)

/-- A conjugate self-dual representation of level `S`: `R` satisfies `IsConjSelfDual`, and three
local conditions hold at every place `v` that is outside `S` or divides `ℓ p₀ p₁`. -/
structure IsConjSelfDualOfLevel : Prop extends IsConjSelfDual t R where
  /-- At every place `v` off `S` or above `ℓ p₀ p₁`, and every `A` over `v`: `R` is trivial on
  inertia near `1` (potentially crystalline above `ℓ`), has jumps `J` (`HasJumpsAt R A J`, read
  through the isomorphism fixed by the instance `New.PadicIso ℓ`), and is unramified (crystalline
  above `ℓ`) if `v` is prime to `p₀ p₁`. -/
  local_conditions : ∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D), ∀ ⦃A : ClosurePlace⦄,
    IsPlaceOver A v →
    IsFiniteTypeAt R A ∧ HasJumpsAt R A J ∧ (v ∉ placesAboveM D → GaloisRep.IsGoodAt R A)

/-- A main summand: a conjugate self-dual representation of empty level whose jumps satisfy
`IsMainSummandWeights`, with four more conditions. At the places above `p₀ p₁` prime to `ℓ`, a power
prime to the place kills the image of inertia and two determinants have bounded valuation. The image
of a lattice spans all matrices, and it contains a scalar with prescribed cyclotomic character. Some
inertia element acts by a scalar of large order modulo the maximal ideal. -/
structure IsMainSummandLike : Prop extends IsConjSelfDualOfLevel D t J ∅ R,
  IsMainSummandWeights D (card n) t J where
  /-- At every `A` over a place `v ∣ p₀ p₁` prime to `ℓ`, there are an inertia element `γ` and an
  integer `N` prime to `v` such that `R` is trivial on the `N`-th powers of inertia, and
  `det (R γ - 1)` and `det (R (γ^c)⁻¹ - 1)` have valuation at most `card n` times that of
  `D.chosenGroupOrder`. If `v` is a chosen place, `γ` is the tame generator `hA.tameGenerator`. -/
  inertia_above_M : ∀ v ∈ placesAboveM D \ placesDividing D.E ℓ,
    ∀ ⦃A : ClosurePlace⦄ (hA : IsPlaceOver A v), ∃ (γ : inertiaGroup Gal(Ω/D.E) A) (N : ℕ),
    (D.IsChosen v → γ = hA.tameGenerator) ∧
    A.valuation N.cast = 1 ∧
    (∀ s ∈ inertiaGroup Gal(Ω/D.E) A, R (s ^ N) = 1) ∧
    ellVal ((R γ).val - 1).det ≤ card n * padicValNat ℓ D.chosenGroupOrder ∧
    ellVal ((R (conjGal γ.val)⁻¹).val - 1).det ≤ card n * padicValNat ℓ D.chosenGroupOrder
  /-- For all large coefficient rings `O`, the image of every lattice `u` in `R` spans all matrices
  over `O`. -/
  span_eq_top : ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ u : Gal(Ω/D.E) →* Matrix n n O,
    IsLatticeIn R u → Submodule.span O (Set.range u) = ⊤
  /-- For all large coefficient rings `O` and every lattice `u` in `R` over `O`, some `g` with
  cyclotomic character `p₀ ^ card n` or `p₁ ^ card n` acts on `u` by a scalar. -/
  exists_scalar_cyclotomicChar : ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
    ∀ u : Gal(Ω/D.E) →* Matrix n n O, IsLatticeIn R u →
    ∃ (g : Gal(Ω/D.E)) (i : Fin 2) (α : ↑O),
      (cyclotomicChar Ω ℓ g).val = D.levelPrime i ^ card n ∧ u g = α • 1
  /-- Some inertia element at a place above `p₀` or `p₁` and prime to `ℓ` acts by a scalar `y` such
  that `y ^ (ℓ ^ a * j) - 1` is a unit for all `a` and `1 ≤ j ≤ 4 * card n + 2`. -/
  exists_scalar_inertia :
      ∃ᵉ (γ ∈ inertiaAbove (placesAboveM D \ placesDividing D.E ℓ)) (y : PadicAlgCl ℓ),
        (R γ).val = y • 1 ∧ ∀ᵉ (a : ℕ) (j ∈ Icc 1 (4 * card n + 2)), ‖y ^ (ℓ ^ a * j) - 1‖ = 1

end RowColumnDefs

/-!
## The normalising character, lift settings, main summands and representations of a type

Conventions: a label is a polynomial over the residue field at a place of `O.chosenPlace`.

* `New.Selmer.normalizingAvatar`, `New.Selmer.normalizingAvatar_eq_of_isFrob_inv`,
  `New.Selmer.normalisedRep`: the normalising character, its Frobenius values, and the twist of a
  representation by it.
-/

section AptTupleDefs

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.AutChar

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P} [PadicIso ℓ] {r n : Type}
  {m : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### The normalising character -/

/-- The ℓ-adic avatar of the algebraic Hecke character built from the inverse of the character
`O.charW`, with weight `-card r`. Here `card r` is the dimension of the space `W` of `O`. It
normalises the representations attached to forms on `V`, which has dimension `card n`. -/
abbrev normalizingAvatar (O : DescentPair D.E r n) : Gal(Ω/D.E) →* (PadicAlgCl ℓ)ˣ :=
  ((HasWeight.inv (μ := O.charW)).toAlgebraic (-card r) 0).avatar

variable (O : DescentPair D.E r n) (k : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ)
  (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) (S : Set (FinPlace D.E))
  (R : GalRep ℓ D.E m)

/-- The normalised representation: R twisted by the character `New.Selmer.normalizingAvatar`. -/
abbrev normalisedRep (R : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ)) : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ) :=
  twistByChar (m := n) (normalizingAvatar O) R

/-! ### Scaled type polynomials -/

/-- The label c_i with its roots multiplied by the element of the residue field that names
(`New.charName`) the character `(O.tamePart w)⁻¹`, where `w = O.chosenPlace i`. -/
def scaledTypePoly (i : O.ChosenIndex) : (ResField (O.chosenPlace i))[X] :=
  (c i).scaleRoots
    (charName (faithfulChar (ResField (O.chosenPlace i))) (O.tamePart (O.chosenPlace i))⁻¹).1

/-- The descent pair `O` with the labels `c` is a lift setting for the twist `ϑ`. Conditions on the
pair: its places are `D.levelPlaces ϑ`. Its character `O.tamePart` is `D.chiMLocal ^ j * ϑ.tamePart`
with `1 ≤ j ≤ D.m`. The numbers `card r` and `O.rankDiff` are odd, with `card r ≤ D.r` and
`O.rankDiff ≤ D.t`. Conditions on the labels: each `c i` is a label of degree `card r`. Its scaled
type polynomial (`New.Selmer.scaledTypePoly`) does not have `1` as a root. Over each prime
`D.levelPrime k`, one of the labels is primitive with `card r = D.r`, or is `X - 1` with
`card r = 1`. -/
structure IsLiftSetting (ϑ : D.Twist) where
  /-- The places of `O` are those of `D.levelPlaces ϑ`. -/
  toLevelPlaces_eq : O.toLevelPlaces = D.levelPlaces ϑ
  /-- The character `O.tamePart` is `D.chiMLocal ^ j * ϑ.tamePart` for some `1 ≤ j ≤ D.m`. -/
  exists_tamePart_eq_chiMLocal_zpow_mul : ∃ j ∈ Icc 1 D.m,
    O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart
  /-- The rank `card r` and the number `O.rankDiff` are odd. -/
  odd : Odd (card r) ∧ Odd O.rankDiff
  /-- `card r ≤ D.r` and `O.rankDiff ≤ D.t`. -/
  rank_le : card r ≤ D.r ∧ O.rankDiff ≤ D.t
  /-- Each `c i` is a label of degree `card r`. -/
  isLabel (i : O.ChosenIndex) : IsLabel (card r) (c i)
  /-- Over each prime `D.levelPrime k` there is a place `O.chosenPlace i` where either
  `card r = D.r` and `c i` is a primitive polynomial (`IsPrimitivePolynomial`), or `card r = 1` and
  `c i = X - 1`. -/
  exists_primitive_or_one (k : Fin 2) : ∃ i : O.ChosenIndex,
    ↑(D.levelPrime k) ∈ (O.chosenPlace i).1 ∧
    (card r = D.r ∧ IsPrimitivePolynomial (card r) (c i) ∨ card r = 1 ∧ c i = X - 1)
  /-- The scaled type polynomial `New.Selmer.scaledTypePoly O c i` does not have `1` as a root. -/
  not_isRoot_scaledTypePoly (i : O.ChosenIndex) : ¬(scaledTypePoly O c i).IsRoot 1

open scoped _root_.Classical in
/-- The endomorphism of the space of forms given by the action of the group-algebra idempotent
attached to the tuple of labels c. -/
abbrev typeProjection : Module.End ℂ O.FormV := O.groupAlgAction (tupleIdem r c)

/-- The trace of `u` is `ψ · tr R + ∑_{e < t} cyc⁻¹ ^ e`: on traces, `u` is the sum of the twist
`ψ R` and the first `t` powers of the inverse cyclotomic character. -/
def HasLiftTrace (ψ : AbsGal D →* PadicAlgCl ℓ) (R : GalRep ℓ D.E m) (t : ℕ)
    (u : GalRep ℓ D.E n) : Prop :=
  ∀ g : AbsGal D, (u g).val.trace =
    ψ g * (R g).val.trace + ∑ e ∈ Finset.range t, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e

/-- A representation of a type: `R` is conjugate self-dual of twist `1 - k`, jumps `J` and level `S`
(`New.Selmer.IsConjSelfDualOfLevel`), and inertia at the place `O.chosenPlace i` acts through the
roots of the label `c i`, a polynomial over the residue field. -/
structure IsRepOfType extends IsConjSelfDualOfLevel (n := m) D k J S R where
  /-- At each place `A`, an element of inertia over `O.chosenPlace i` is killed by the polynomial
  that `IsLabelledAt` makes from the label `c i` and the tame exponent at level `(card r)!`. -/
  labelled ⦃i : O.ChosenIndex⦄ ⦃A : ClosurePlace⦄ :
      IsLabelledAt A (faithfulChar (ResField (O.chosenPlace i))) (card r).factorial
        (PolyKillsAt R A) (c i)

end AptTupleDefs

/-!
## Lift settings, label idempotents, and split places off the level

Small facts used with a descent pair `O` (`New.DescentPair`) and a tuple `c` of polynomials over the
residue fields at the places `O.chosenPlace i`. Only `New.Selmer.IsLiftSetting.card_le` and
`New.Selmer.IsLiftSetting.isChosen_chosenPlace` assume that the tuple is a lift setting for a twist
(`New.Selmer.IsLiftSetting`). The other facts hold for any tuple `c`.

* `New.Selmer.IsLiftSetting.isSymmetric_typeProjection`,
  `New.Selmer.IsLiftSetting.typeProjection_eq_self_of_mem_range`,
  `New.Selmer.IsLiftSetting.range_typeProjection_mem_invtSubmodule`: the idempotent
  `typeProjection O c` is self-adjoint and fixes its range. Its range is stable under the Hecke
  polynomials `O.heckePolyOnForms` off the level.
-/

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.RibetMatrices
attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tied rows and the matrices of Ribet's method to first order

This file sets up Ribet's method to first order: the action of `O[X j][G]` through representations
and characters, the tie ideal and the tied rows. It then finds matrices of tied rows with bounded
determinant on the main summand, and matrices of tied rows that serve all characters at once
through Fitting ideals.

## Main definitions and results

* `New.Selmer.tieIdeal`, `New.Selmer.tiedRows`: the left ideal of `O[X j][G]` spanned by what every
  `u x` kills, `p I`, the relations that tie `τ k` to `φ k`, and `I ρ₀`, with `I` the augmentation
  ideal; and the rows whose element lies in it. The actions are `polyAction` and `polyChar`; the
  relations are `coordRows_cocycle_mem_tiedRows` and the lemmas after it.
* `New.Selmer.exists_tiedRows_addVal_det_le`: the main summand, for the tied rows: matrices of
  tied rows whose determinant on the block is bounded by the length of a module of cocycles.
* `New.Selmer.nonempty_characterRows`: matrices of tied rows that serve all characters at once.

Notions from other files:
* `New.Selmer.fittingIdeal N`: the ideal of `R` generated by the determinants of square matrices
  with all rows in `N ⊆ R^ι`, the zeroth Fitting ideal of `R^ι / N`.
* `New.Selmer.ribetCocyclesIn u ρ B`: the cocycles `G → B^d` for `ρ` that obey the linear relations
  among the families `(u x g - 1)_x`.
* `New.Selmer.IsTraceIdeal` (`FittingBlock`): `S` holds the characteristic polynomials, and the
  `S`-module `𝒥` holds the traces of given relations.
* `New.Selmer.IsCharacterCocycle` (`FittingBlock`): a cocycle `c : G → O / p` for the character
  `χ` that obeys the linear relations among the `(u x g - 1)_x` and vanishes at the `δ v`; if
  `c γ = 0`, then every `χ g - 1` kills `c a`.
* `New.Selmer.IsDetectedBy` (`FittingBlock`): an element of the module that vanishes on `s` is zero.
-/

section RibetFirstOrder

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Sum _root_.CompleteLattice

open _root_.Finsupp (linearCombination)

open _root_.MvPolynomial hiding X C aeval eval funext comap ext

attribute [local instance] algebraMvPolynomial

/-! ### The set-up of Ribet's method to first order

The group algebra `Λ[G]`, `Λ = O[X j]`, acts through every representation and character over `O`
(`polyAction`, `polyChar`). -/

section Steps

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]}

/-! ### The matrix on the main summand -/

/-! ### The matrix on the characters -/

/-- The matrices for the characters `ξ e`: weights `w e i` (`coeff`) and matrices `B e i`
(`charMatrix`) over `O[X j]` whose weighted determinants add up to `d e` (`detSum`); matrices `M i`
(`tiedMatrix`) of tied rows with `det (M i on ξ e) = c₀ det (B e (i e))`, where `c₀` is `C ^ #s`
times the product of the values at `1` of the polynomials `o`; and `d e + ζ e = Γ e ∏ X j`
(`ty j = e`), with `ζ e` (`correction`) in the colon ideal `(𝔫 : ∏ X j)` (`ty j < e`,
`𝔫 = nonDivisorIdeal O J`) and `Γ e` (`multiplier`) of constant term of valuation at most
`b e + (#{ty j = e} + #s) * addVal O C`. -/
structure CharacterRows [DVR O] [Fintype J] [LinearOrder J] [DecidableEq G] {t : ℕ}
    (ξ : Fin t → G →* O) [Fintype W] [DecidableEq W] (δ : W → G) (o : W → O[X])
    (s₀ s : Finset G) (γ a : G) (c₁ C p : O) (τ φ : J × Bool → G) (ε : J → O[X]) (ty : J →o Fin t)
    (b : Fin t → ℕ∞) where
  /-- The number of matrices on each character. -/
  count : Fin t → ℕ
  /-- The weights `w e i`. -/
  coeff : ∀ e : Fin t, Fin (count e) → MvPolynomial J O
  /-- The matrices `B e i` over `O[X j]`. -/
  charMatrix : ∀ e : Fin t, Fin (count e) → Matrix s s (MvPolynomial J O)
  /-- The matrices `M i` of tied rows, one for each choice of a `B e i` on every character. -/
  tiedMatrix : (∀ e : Fin t, Fin (count e)) → Matrix (W ⊕ s₀ ⊕ s) (W ⊕ s₀ ⊕ s) (MvPolynomial J O)[G]
  /-- The multipliers `Γ e` of `∏ X j`. -/
  multiplier : Fin t → MvPolynomial J O
  /-- The sums `d e` of the weighted determinants. -/
  detSum : Fin t → MvPolynomial J O
  /-- The parts `ζ e` in the colon ideals. -/
  correction : Fin t → MvPolynomial J O
  /-- The rows of the `M i` are tied. -/
  tied : ∀ (i : ∀ e : Fin t, Fin (count e)) (j : W ⊕ s₀ ⊕ s),
    tiedMatrix i j ∈ tiedRows u (ribetGenerators δ s₀ s) p τ φ ε (tiedNormaliser J γ a c₁)
  /-- On `ξ e`, `M i` has determinant `c₀ det (B e (i e))`. -/
  det_map : ∀ (i : ∀ e : Fin t, Fin (count e)) (e : Fin t),
    ((tiedMatrix i).map (polyChar J (ξ e))).det =
    .C ((∏ v : W, (o v).eval 1) * C ^ #s) * (charMatrix e (i e)).det
  /-- The weighted determinants on `ξ e` add up to `d e`. -/
  sum_det : ∀ e : Fin t, ∑ i : Fin (count e), coeff e i * (charMatrix e i).det = detSum e
  /-- The bound for the constant term of `Γ e`. -/
  addVal_constantCoeff_le : ∀ e : Fin t,
    addVal O (constantCoeff (multiplier e)) ≤ b e + (#{j : J | ty j = e} + #s) * addVal O C
  /-- `ζ e` times the product of the variables of earlier types lies in `nonDivisorIdeal`. -/
  correction_mem_colon : ∀ e : Fin t,
    correction e ∈ (nonDivisorIdeal O J).colon {∏ j : J with ty j < e, MvPolynomial.X j}
  /-- `d e + ζ e = Γ e ∏ X j` over the `j` of type `e`. -/
  add_eq_mul_prod : ∀ e : Fin t, detSum e + correction e = multiplier e * ∏ j : J with ty j = e,
    MvPolynomial.X j

end Steps

end New.Selmer

end RibetFirstOrder
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.RowsAndColumnsFromLabels
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Main summands and conjugate self-dual representations from type polynomials

Let `O` be a descent pair (`New.DescentPair`) with type polynomials `c` in a lift setting
(`New.Selmer.IsLiftSetting`). This file describes inertia on representations of a type for `O` and
on representations attached to its eigenforms.

* `New.Selmer.exists_inertiaGroup_isInertiaSpectrum`: inertia elements above the primes
  `D.levelPrime 0` and `D.levelPrime 1` are killed by polynomials whose roots are roots of unity of
  controlled order (`New.Selmer.IsInertiaSpectrum`).
* `New.Selmer.IsRepOfType.isMainSummandLike`: a representation of a type of rank `card r` and empty
  level, with jumps as in `New.Selmer.IsMainSummandWeights`, is a main summand
  (`New.Selmer.IsMainSummandLike`).
* `New.Selmer.isFiniteTypeAt_and_polyKillsAt_of_mem_conjClosure`: a representation attached to an
  eigenform of parahoric type at the auxiliary places (`New.Selmer.HasTwistParahoricType`) has no
  monodromy above `ϑ.Q` and its conjugates, and a quadratic polynomial kills inertia there.
* `New.Selmer.normalisedRep_quadratic_on_inertia`: its normalised representation satisfies the same
  quadratic relation on inertia above `ϑ.Q` and its conjugates.

Notions from other files:
* `New.Selmer.IsLiftSetting O c ϑ`: the places of `O` are the chosen places above `D.levelPrime 0`,
  `D.levelPrime 1` and those of `ϑ.Q`, its character is a power of `D.chiMLocal` times `ϑ.tamePart`,
  and `c` are type polynomials of degree `card r`.
* `New.Selmer.IsRepOfType O k J c S R`: `R` is a conjugate self-dual representation of given level
  (`New.Selmer.IsConjSelfDualOfLevel`: on traces `R^c ≅ R^∨(1 - k)`, with Hodge–Tate jumps `J` and
  local conditions off the level `S` and above `ℓ M`), and inertia at the chosen places acts through
  the roots of the type polynomials `c` over the residue fields.
* `New.ClosurePlace`: a place of the algebraic closure `Ω` of `ℚ`, that is, a valuation subring;
  `conjPlace A` is the complex conjugate place, and `AbsGal D` is `Gal(Ω/D.E)`.
* `New.Data.IsChosen`: a place of `D.E` is chosen if it divides `D.piM`, an integer whose product
  with its conjugate is `M = D.levelPrime 0 * D.levelPrime 1`.
* `New.GaloisRep.PolyKillsAt R A s P`: `P` kills `s` at the place `A`, that is, `P (R s) = 0` off
  `ℓ`, and an analogue for Weil pairs (`New.Period.IsKilledBy`) above `ℓ`.
* `New.Selmer.scaledTypePoly`: the scaled type polynomial, `c i` with its roots multiplied by the
  element of the residue field that names the character `(O.tamePart w)⁻¹`, `w = O.chosenPlace i`.
* `New.ellVal`: the `ℓ`-adic valuation with values in `[0, ∞]`.
* `New.Data.Twist`: a tame character (`New.Data.TameChar`) whose tame part is non-trivial at every
  place of its set `Q`.

## Relation to the literature

See `New.Congruences.GaloisRepresentations.RowsFromEigensystems` for related work.
-/

namespace New.Selmer

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.GRHReadable.New.GaloisRep _root_.Fact _root_.IsAlgClosed

attribute [local instance low] Fintype.ofFinite
open _root_.Multiset hiding card
open scoped _root_.NumberField

variable {ℓ : ℕ} [hp : ThePrime ℓ] {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

variable [PadicIso ℓ]
  {O : DescentPair D.E r n} {ϑ : D.Twist}
  {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}

variable (O c) in
/-- A multiset `μ` of possible eigenvalues of `s` at the place `A` of `Ω = ℚ̄`, common to all
representations `R` of a type of rank `card m` whose type polynomials are the scaled type
polynomials `scaledTypePoly O c i` times `(X - 1) ^ t`; the duality twist `k`, the jumps `J` and the
level `S` of `R` are arbitrary. It consists of `card r + t` roots of unity whose orders are bounded
through `p = D.levelPrime l`. On every such representation the polynomial with roots `μ` kills `s`
at `A`, and kills `conjGal s⁻¹` at the complex conjugate place `conjPlace A`. Here `conjGal` is
conjugation by complex conjugation, and off `ℓ` "`Q` kills `s`" (`PolyKillsAt`) means
`Q (R s) = 0`. -/
structure IsInertiaSpectrum (m : Type) [Fintype m] [DecidableEq m] (l : Fin 2) (A : ClosurePlace)
    (t : ℕ) (s : Gal(Ω/D.E)) (μ : Multiset (PadicAlgCl ℓ)) : Prop where
  /-- `μ` has `card r + t` members. -/
  card_eq : Multiset.card μ = card r + t
  /-- Each member of `μ` has order dividing `p ^ (card r)! - 1`, `p = D.levelPrime l`. -/
  pow_factorial_eq_one : ∀ y ∈ μ, y ^ (D.levelPrime l ^ (card r).factorial - 1) = 1
  /-- Each member of `μ` has order dividing `p ^ d - 1` for some `1 ≤ d ≤ D.r`. -/
  exists_pow_eq_one : ∀ y ∈ μ, ∃ d ∈ Set.Icc 1 D.r, y ^ (D.levelPrime l ^ d - 1) = 1
  /-- On every such representation, the polynomial with roots `μ` kills `s` at `A`. -/
  polyKillsAt {R : GalRep ℓ D.E m} {k : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace D.E)}
    (hR : IsRepOfType (m := m) O k J
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ t) S R) :
    PolyKillsAt R A s (μ.map fun y : PadicAlgCl ℓ ↦ X - C y).prod
  /-- On every such representation, the polynomial with roots `μ` kills `conjGal s⁻¹` at the
  conjugate place. -/
  polyKillsAt_conjPlace {R : GalRep ℓ D.E m} {k : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    {S : Set (FinPlace D.E)} (hR : IsRepOfType (m := m) O k J
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ t) S R) :
    PolyKillsAt R (conjPlace A) (conjGal s⁻¹) (μ.map fun y : PadicAlgCl ℓ ↦ X - C y).prod

variable (ℓ O c) in
/-- The roots of the scaled type polynomial `scaledTypePoly O c i`, taken in an algebraic closure of
the residue field of `O.chosenPlace i`, have the common `e`-th power `y`, of large order relative to
`j`. With `q` the order of the residue field, each root is fixed by the `q ^ card r`-th power, and
its Frobenius conjugates stay distinct after raising to powers of `ℓ`. -/
structure IsCommonRootPower (i : O.ChosenIndex) (j e : ℕ)
    (y : AlgebraicClosure (ResField (O.chosenPlace i))) : Prop where
  /-- Each root `ξ` has `ξ ^ e = y`. -/
  pow_eq : ∀ ξ ∈ (scaledTypePoly O c i).aroots (AlgebraicClosure (ResField (O.chosenPlace i))),
    ξ ^ e = y
  /-- Each root is fixed by the `q ^ card r`-th power. -/
  pow_q_pow_card_eq : ∀ ξ ∈ (scaledTypePoly O c i).aroots
    (AlgebraicClosure (ResField (O.chosenPlace i))), ξ ^ (O.chosenPlace i).q ^ card r = ξ
  /-- For each root `ξ` and each `u`, the powers `(ξ ^ q ^ a) ^ ℓ ^ u`, `a < card r`, are
  distinct. -/
  injOn_pow : ∀ ξ ∈ (scaledTypePoly O c i).aroots (AlgebraicClosure (ResField (O.chosenPlace i))),
    ∀ u : ℕ, (Set.Iio (card r)).InjOn fun a : ℕ ↦ (ξ ^ (O.chosenPlace i).q ^ a) ^ ℓ ^ u
  /-- If `y ^ x = 1` then `P.q₂ D.towerExp`, the order of `D.chiMLocal` at the chosen places,
  divides `j * x`. -/
  dvd_of_pow_eq_one (x : ℕ) (hx : y ^ x = 1) : P.q₂ D.towerExp ∣ j * x

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.LocalLattices
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame classes from roots of unity and lattices read at a place above ℓ

This file passes local properties of an ℓ-adic representation R of the Galois group of E to lattices
over a coefficient ring O. Classes of polynomials defined by roots of unity are shown to be tame.
Conjugate self-dual representations of given level are shown to be trivial on inertia away from ℓ, M
and their level, where M = p₀p₁ is the product of the primes p₀, p₁ of the data.

## Main definitions and results

* `New.Selmer.isTameType_of_roots`: a class of polynomials containing those that vanish on a given
  multiset of at most N roots of unity of orders dividing ℓ^a - 1, 1 ≤ a ≤ r, is
  `New.Lift.IsTameType`.
* `New.Selmer.localLattice`: a lattice restricted to the decomposition group at a place above ℓ.
* `New.Selmer.IsConjSelfDualOfLevel.hasJumps_localLattice`: a lattice in a conjugate self-dual
  representation of given level has the jumps of the representation at a place above ℓ.
* `New.Selmer.IsConjSelfDualOfLevel.inClass_localLattice`: a lattice in a conjugate self-dual
  representation of given level inherits admissibility at a place above ℓ and, if the place divides
  M, the polynomials that kill inertia.

Notions from other files:
* `New.Data.E`: The field E = K(ζ), ζ a primitive root of unity of order q₁ = 3^c 2^s q₀, for the
  exponent s of the data.
* `New.Selmer.AbsGal`: The absolute Galois group of the field E of the data D: automorphisms of an
  algebraic closure of E fixing E.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`.
* `New.Selmer.IsConjSelfDualOfLevel`: R is conjugate self-dual, and at every place outside the level
  S or above ℓ M it is of finite type, has the prescribed jumps, and is good away from M.
* `New.Lift.InClass`: a lattice over O at a place above ℓ is admissible along the supremum of a
  given filter and the filter near 1, has its jumps in given sets, and inertia elements are killed
  on its periods by given polynomials.

## Relation to the literature

See `New.Congruences.FirstOrder.RibetElement` for related work.
-/

namespace New.Selmer

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.GaloisRep _root_.Multiset _root_.minpoly _root_.Pi _root_.Multiset.Pi _root_.Filter _root_.GRHReadable.Function _root_.Function _root_.Pi.Function

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}
  {n : Type} [Fintype n] [DecidableEq n]

/-- The lattice of `ρ` restricted to the decomposition group at the place `v` above `ℓ`. -/
noncomputable abbrev localLattice {m : Type} [Fintype m] [DecidableEq m]
    (ρ : AbsGal D →* Matrix m m O) (v : placesDividing D.E ℓ) :
    Lift.GalLattice O (decompGroup (AbsGal D) (placeOver v.val)) :=
  matrixLattice (ρ.comp (decompGroup (AbsGal D) (placeOver v.val)).subtype)

variable [PadicIso ℓ]

/-- The complex embedding ι⁻¹ ∘ g⁻¹ ∘ e of E, where e : E → ℚ̄_ℓ is the embedding attached to the
place w above ℓ, g is in Gal(ℚ̄_ℓ/ℚ_ℓ), and ι is the isomorphism ℂ ≅ ℚ̄_ℓ of `PadicIso ℓ`. -/
noncomputable abbrev complexEmbeddingAt (w : placesDividing D.E ℓ) (g : Gp ℓ) : D.E →+* ℂ :=
  complexEmbeddingOf ((localChart ℓ D.E w).e.comp (algebraMap D.E Ω)) g

/-- The filter `⊥` if the place w above ℓ lies above p₀ or p₁, and `⊤` otherwise. A conjugate
self-dual representation of given level is admissible at w along its supremum with the filter near
1: potentially crystalline in the first case, crystalline in the second. -/
noncomputable def crystallinityFilter (w : placesDividing D.E ℓ) :
    Filter (decompGroup (AbsGal D) (placeOver w.val)) :=
  ⨅ _ : w.val ∈ placesAboveM D, ⊥

/-- The place w lies above one of the primes p₀, p₁ of the data, and the polynomial Q over O kills
the pair (s, 0) on every representation in the class 𝓡, restricted to the decomposition group at w
(`New.Period.IsKilledBy`). -/
def KillsAboveM (𝓡 : GalRep ℓ D.E n → Prop) (w : placesDividing D.E ℓ)
    (s : decompGroup (AbsGal D) (placeOver w.val)) (Q : O[X]) : Prop :=
  w.val ∈ placesAboveM D ∧
    ∀ R : GalRep ℓ D.E n, 𝓡 R → IsKilledBy (decompRep R (placeOver w.val)) s 0 (Q.map O.val.val)

/-- The set of members of τ at `complexEmbeddingAt w g`, for a chosen g in Gal(ℚ̄_ℓ/ℚ_ℓ) that
induces the embedding γ of O. -/
noncomputable def jumpSetAt (τ : (D.E →+* ℂ) → Multiset ℤ) (w : placesDividing D.E ℓ)
    (γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) : Finset ℤ :=
  (τ (complexEmbeddingAt w (surjInv coefficientEmbedding_surjective γ))).toFinset

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.TraceRelations
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoeffRing end GRHReadable.New.CoeffRing
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Constants, trace relations, lattices and local defects for Ribet's method

This file fixes the constants of Ribet's method: the bound `New.Selmer.oddClassBound` for the odd
classes, the local defect bound, the error term `New.Selmer.denominatorError` and the clearing
bound `New.Selmer.clearingBound`. It checks the trace relations and chooses block diagonal lattices
for representations with the trace of a twisted main summand plus `t` powers of the cyclotomic
character. It adds up the crystalline colengths of the summands and bounds the local defects.
Here `New.ellVal` is the valuation on `ℚ̄_ℓ` with `ellVal ℓ = 1`, with negative values replaced
by 0, and `New.inertiaAbove S` is the union of the inertia groups above `S`. The primes
`p₀ = D.levelPrime 0` and `p₁ = D.levelPrime 1` give the principal level.

## Main definitions and results

* `New.Selmer.exists_blockDiagonal_lattice`: let the trace form be non-degenerate on the span of the
  image of `R'`, let `R'` have the trace of the twisted main summand `ψ R` plus the characters
  `O(-e)`, `e < t`, and let the twisted lattice `ψ' R₀` span all matrices over `O`. Then `R'` has a
  lattice that is block diagonal with summands `ψ' R₀` and the characters.
* `New.Selmer.crystallineColength_le_sum_dualDefect`: at each place `v` above `ℓ` let the lattices
  of all `u x` and of `ρ` lie in the class `InClass (F v) (C v) (U v)`. Then the crystalline members
  have colength, among Ribet's cocycles modulo `ℓ ^ M`, at most the sum over `v` of the defects
  `dualDefect`.

Notions from other files:
* `New.CoeffRing`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`; their
  `normLength` is length over `O`, scaled so that `O/ℓ` has length 1.
* `New.Selmer.tateTwist`: the rank-one representation `O(-e)`, given by the power `e` of the inverse
  `New.Selmer.cyclotomicInv` of the cyclotomic character.
* `New.Selmer.crystallineColength`: the length of the cocycles of a summand that obey the linear
  relations among the `u x g - 1`, modulo those that obey the crystalline relations above `ℓ`.
* `New.Selmer.IsLiftSetting`: a descent pair `V` (`New.DescentPair`) has the places of the data and
  of the twist `ϑ`, an odd rank `card r ≤ D.r` and an odd difference of ranks `V.rankDiff ≤ D.t`.
  Its type polynomials `c i` are monic squarefree polynomials of degree `card r` over the residue
  fields at the chosen places above `p₀` and `p₁`, with conditions on their roots.
* `New.Lift.InClass F C U`: the local lattices `Y` such that `Bmax ⊗ Y` is spanned by the periods
  fixed both near `1` and along the filter `F`, the Hodge–Tate jumps lie in the sets `U`, and every
  polynomial `Q` with `C s Q` kills the inertial element `s` on the periods.

## Relation to the literature

The torsion cocycles that Ribet's method produces in the summands of a lift's Galois representation
need not reduce from crystalline ones. Local duality and a case analysis on ℓ bound their total
distance from the crystalline condition, over all summands and places above ℓ, by an explicit bound.
It is known that torsion crystalline classes can miss reductions of crystalline ones by a bounded
defect that vanishes for small weights. Related work: Sweeting, Bloch–Kato conjecture for
four-dimensional symplectic representations, 2025; Chang–Diamond, Extensions of rank one
(φ,Γ)-modules, 2011; T. Liu, Torsion p-adic Galois representations and a conjecture of Fontaine,
2007.
-/

namespace New.Selmer

section RibetElement

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Matrix.Module _root_.Filter _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.CoeffRing

open _root_.IsDiscreteValuationRing (addVal)

section Constants

variable {P : Parameters} (D : Data P) (ℓ : ℕ)

/-- The number `loc_ℓ = 4 f defect_ℓ`: a bound, per unit of rank, for the local defect above `ℓ`.
Here `f = D.f` is the number of infinite places of `E`, and `defect_ℓ = defectBound D ℓ` is an
explicit number that depends only on `D` and `ℓ`. -/
noncomputable def localDefectBound : NNReal := 4 * D.f * defectBound D ℓ

end Constants

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}
  {K Y n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  {t ν : ℕ} {w : K → FinPlace D.E} {τ φ : K → AbsGal D} {O : CoeffRing ℓ}

/-- A subalgebra over the integers of `ℚ̄_ℓ`, read as a subalgebra over a coefficient ring. -/
abbrev restrictToCoeffRing {A : Type} [CommRing A] [Algebra (PadicAlgCl ℓ) A]
    (S : Subalgebra (intQpBar ℓ) A) (O : CoeffRing ℓ) : Subalgebra O A :=
  ⟨S.toSubsemiring, fun a ↦ S.algebraMap_mem ⟨a, norm_le_one a⟩⟩

/-- The index set of a main summand and `t` characters, as a sum and as a family of summands. -/
def summandCoordIndexEquiv (r : Type) (t : ℕ) :
    r ⊕ Fin t ≃ Sigma (SummandCoordIndex r (t := t)) where
  toFun := Sum.elim (fun a ↦ ⟨none, a⟩) fun e ↦ ⟨some e, ()⟩
  invFun := Sigma.rec (Option.rec .inl fun e _ ↦ .inr e)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_ | _, _⟩ <;> rfl

end RibetElement

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.GaloisRepresentations.BaseLevelOfLabel
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Patching end GRHReadable.New.Patching
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Representation end GRHReadable.Representation
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Base data whose forms contain those with given labels in a lift setting

Let `O` be a descent pair (`New.DescentPair`): hermitian spaces `W` and `V` with bases `r` and `n`,
with chosen places, twist places, weights and a character. Let `c` be a tuple of labels
(polynomials over the residue fields) at the chosen places, forming a lift setting with a twist `ϑ`
(`New.Selmer.IsLiftSetting`); `typeProjection O c` is the idempotent on forms that cuts out the
labels `c`.

* `New.Selmer.IsFormOfType`, `New.Selmer.IsFormOfType.isRepOfType_normalisedRep`: the eigenforms
  of type `c` with the level and character of `O` off a set of places, and their normalised
  representations as representations of a type.
* `New.Selmer.exists_baseLevel`: base data (`New.Patching.BaseLevel`) whose forms contain the image
  of the idempotent and whose eigensystems have normalised representations that are representations
  of a type with a quadratic relation on inertia, when the modulus of `ϑ` is auxiliary; also,
  `New.Data.chosenGroupOrder` times the idempotent keeps integral forms.
* `New.Selmer.normalisedJumps_eq_range_add_map`: the Hodge–Tate jumps of the normalised
  representations are, when the rank of the larger space is even, `0, …, t - 1` and the
  `(t - 1) / 2 ∓ (λ_c + κ')`, where `t` is the difference of the ranks, `λ` the parameter on the
  smaller space and `-κ'` the weight of the character.

Notions from other files:
* `New.levelSpace`: the vectors `v` of a representation `π` with `π k v = χ k • v` for all `k` in
  the subgroup `K`.
* `New.Gf.componentOn`: keeps the components of an element at the places of `S` and their
  conjugates, and replaces the others by 1.
* `New.DescentPair.columnCount`: the weight datum `(τ, i) ↦ k⁺(τ, i) + k⁻(τ, n − i)` of forms on the
  definite space of rank `n`, with `k⁺`, `k⁻` the two weights of the pair.
* `New.DescentPair.FormV`: the algebraic forms on the definite space of rank `n` with the weight
  `(O.columnCount, O.detExp)`, the level group and the level character `O.levelChar` of the pair
  `O`.
* `New.DescentPair.chosenGLRep`: the action of `∏ GL_r(k_w)`, over the chosen places `w`, on the
  vectors of `π` with the level and character of `O`, twisted by `∏ ψ_w (det g_w)`, where `ψ_w` is
  the character `O.tamePart w` of the residue field `k_w`.
* `New.levelOf`, `New.descentResidueLevel`, `New.DescentPair.levelChar`: the level of `O` is the
  group of integral elements whose reductions at its places lie in `descentResidueLevel`;
  `levelChar` is its character.
* `New.Data.chosenGroupOrder`: the order of a product of groups `GL` over the residue fields of the
  chosen places of `D`; `New.Patching.BaseLevel.ellIntegralForms`: the forms whose values at the
  points integral above `ℓ` are sent to `ℓ`-adic integers by `ιℓ : ℂ ≃ ℚ̄_ℓ`.
* `New.HasProductLabel`: a label of a form at a place, made from a polynomial and characters of
  blocks of given sizes; `New.faithfulChar`: the faithful character by which it is formed.
* `New.Selmer.IsRepOfType`: a conjugate self-dual representation of given jumps and level on which
  inertia at the chosen places acts through the roots of the labels; `New.Selmer.normalisedRep`: the
  twist of a representation by `normalizingAvatar O`; `ϑ.invAvatar`: the `ℓ`-adic avatar of `ϑ⁻¹`
  over `D.E`.
-/

namespace New.Selmer

open _root_.GRHReadable.New.Patching _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Representation _root_.Representation _root_.MonoidAlgebra _root_.GRHReadable.New.Gf _root_.GRHReadable.New.stdLevel _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Space

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

section

variable {O : DescentPair D.E r n} [DecidableEq n]

/-- The jumps of a normalised representation (`normalisedRep`) attached to a form of weight
`(O.columnCount, O.detExp)`: the jumps of the weight minus the infinity type of the algebraic Hecke
character whose `ℓ`-adic avatar is `normalizingAvatar O`. -/
noncomputable def normalisedJumps (O : DescentPair D.E r n) (σ : D.E →+* ℂ) : Multiset ℤ :=
  (jumps (O.columnCount, O.detExp) (Fintype.card n) σ).map fun u : ℤ ↦
    u + -((AutChar.HasWeight.inv (μ := O.charW)).toAlgebraic (-Fintype.card r) 0).val.2.toAdd σ

end

variable {O : DescentPair D.E r n} [DecidableEq n]

open scoped _root_.Classical in
variable (O) in
/-- Right translation of forms of weight `(O.columnCount, O.detExp)` by the components of an element
at the places of `O` and their conjugates (`componentOn`, which puts `1` at all other places). -/
noncomputable abbrev translationAtPlaces :
    Representation ℂ (Gf D.E n) ((stdSpace D.E n).forms (O.columnCount, O.detExp)) :=
  ((stdSpace D.E n).formTranslation (O.columnCount, O.detExp)).comp
    (componentOn n O.places.toFinset)

open scoped _root_.Classical in
variable (O) in
/-- A `(c, S)`-form, for labels `c` at the chosen places of the descent pair `O` and a set `S` of
places: an eigenform `f` on the larger space of `O`, of the weight `(O.columnCount, O.detExp)` of
the pair and of type `c`, with the level and character of the forms of `O` off `S` and its
conjugate, and with any level there. The level of `O` is maximal off the places of `O` and their
conjugates; `S` is meant to avoid these. `H` gives the Hecke polynomials of `f`. -/
structure IsFormOfType (c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X])
    (S : Set (FinPlace D.E)) (f : (stdSpace D.E n).forms (O.columnCount, O.detExp))
    (H : FinPlace D.E → ℂ[X]) : Prop where
  /-- The form `f` is a nonzero eigenform with Hecke polynomials `H` (`IsEigenform`). -/
  isEigenform : IsEigenform f.val H
  /-- At the places of `O`, the form `f` has the level and character of `O`. -/
  mem_levelSpace : f ∈ levelSpace (translationAtPlaces O)
    (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar
  /-- The form `f` is of type `c`: the idempotent `tupleIdem r c` of the labels fixes it, for the
  action `O.chosenGLRep` of `∏ GL_r(k_w)` over the chosen places `w`. -/
  tupleIdem_apply :
    (O.chosenGLRep (translationAtPlaces O)).asAlgebraHom (tupleIdem r c) ⟨f, mem_levelSpace⟩ =
      ⟨f, mem_levelSpace⟩
  /-- The form `f` has maximal level at each place `v` such that `v` and its conjugate avoid `S`
  and the places of `O`. -/
  mem_sphericalAt (v : FinPlace D.E) (hv : v ∉ S ∪ O.places) (hv_star : star v ∉ S ∪ O.places) :
    f.val ∈ sphericalAt (rightRegular ℂ (Gf D.E n) (WeylIndex n O.columnCount → ℂ)) v

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.DenominatorBound
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
namespace GRHReadable.New.OddPart end GRHReadable.New.OddPart
namespace GRHReadable.New.Patching end GRHReadable.New.Patching
namespace GRHReadable.New.Patching.Isotypic end GRHReadable.New.Patching.Isotypic
namespace GRHReadable.New.Selmer.IsLiftSetting end GRHReadable.New.Selmer.IsLiftSetting
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The bound for denominators

The bound that Ribet's method gives for the denominator of the orthogonal projection to `Z`: an
operator on `Z`, with eigenvalues of bounded valuation, takes the projection of every integral form
orthogonal to the false lifts to an integral form. `O` is a descent pair of hermitian spaces of
ranks `r < n` (`New.DescentPair`). `Z` is a subspace of its forms spanned by vectors in the ranges
of the idempotents `New.Selmer.typeProjection O c` of types `c` in lift setting.

The *chain* at a place of norm `q` is `∏ (X - q ^ i)`, `i < t'`, with `t' = O.rankDiff`.

* `New.Selmer.typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts`: a form orthogonal
  to the false lifts differs from its projection to `Z`, in each type, only outside the weak lifts.
* `New.Selmer.exists_operator_ellVal_le_liftValuationBound`: the bound for denominators. An operator
  on `Z` preserves the Hecke eigenspaces, has eigenvalues of valuation at most
  `New.Selmer.liftValuationBound` and takes projections of integral forms orthogonal to the false
  lifts to integral forms.
* `New.Selmer.denominatorLe_clearingBound`: if `Z` is spanned by lifts whose twisted main summands
  have small Selmer groups with divisible coefficients (`New.Selmer.IsLiftGenerator`), then
  `New.Selmer.DenominatorLe` holds with exponent `β log ℓ`, where
  `β = New.Selmer.clearingBound D ℓ`. Its operator is `D.chosenGroupOrder` times that of
  `exists_operator_ellVal_le_liftValuationBound` (`New.Selmer.exists_operator_det_clearingBound`).

Notions from other files:
* `New.Selmer.AbsGal`: the absolute Galois group of the CM field `D.E` of the data `D`.
* `New.Data.chosenGroupOrder`: the product, over the chosen places above `D.levelPrime 0` and
  `D.levelPrime 1`, of the orders of the groups `GL (D.r * D.t)` over the residue fields.
* `New.Patching.Isotypic`: a system, that is the space of forms with given Hecke eigenvalues at
  almost all places. `B.Eigensystem L` is the set of systems that contain a nonzero form of level
  `L` over the base data `B`; the base level is `L = ![]`.
* `New.Selmer.normalisedRep`: the twist of a Galois representation by the character
  `normalizingAvatar O`.
* `New.Selmer.IsAuxTwist`: the character is anticyclotomic, its modulus avoids the given places and
  its ramification has bounded valuation.

## Relation to the literature

For a twist with short Selmer groups, an operator of bounded ℓ-adic valuation clears the denominator
of the projection to theta lifts on integral forms orthogonal to the false lifts. The bound counts
local losses, class number, level, odd classes and congruences between the characters; the orders of
the even classes, where Vandiver's conjecture lives, do not enter. Ribet-type bounds, Taylor–Wiles
primes in the residually reducible case and the mass formula case are treated in the following
works. Related work: Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's
method for GL2, 2023; Dotto–Thorne, Modularity of residually reducible representations of rank 2,
2026; Martin–Wakatsuki, Mass formulas and Eisenstein congruences in higher rank, 2024.
-/

namespace New.Selmer

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Module _root_.Filter _root_.GRHReadable.New.Patching _root_.GRHReadable.New.Patching.Isotypic _root_.Real _root_.LinearMap _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.Submodule _root_.GRHReadable.New.Selmer.IsLiftSetting _root_.NeZero _root_.GRHReadable.New.OddPart _root_.PadicInt _root_.Units

/-- The system `x` (an isotypic space of forms for the descent pair `O`) is a weak lift: at every
Galois element the characteristic polynomial of its normalised representation has the root `1`. -/
def IsWeakLift {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair D.E r n)
    (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) : Prop :=
  ∀ g : AbsGal D, (normalisedRep O x.galRep g).val.charpoly.IsRoot 1

/-- The form `v` of the descent pair `O` is a nonzero form of the isotypic space `x`. -/
structure IsNonzeroIn {P : Parameters} {D : Data P} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {O : DescentPair D.E r n} (v : O.FormV)
    (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) : Prop where
  /-- The algebraic form `v.toSmoothForm` of `v` lies in `x`. -/
  mem : v.toSmoothForm ∈ x.val
  /-- The algebraic form `v.toSmoothForm` of `v` is not zero. -/
  ne_zero : v.toSmoothForm ≠ 0

/-- The operator `Λ` on `Z` preserves every eigenspace in `Z` of every Hecke polynomial at a split
place off the places of `O` and their conjugates. -/
def PreservesHeckeEigenspaces {P : Parameters} {D : Data P} {r n : Type} [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n} {Z : Submodule ℂ O.FormV}
    (Λ : Module.End ℂ Z) : Prop :=
  ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hw_off : w ∉ O.places.conjClosure) (ξ a : ℂ) (z : Z),
    O.heckePolyOnForms hw hw_off ξ z = a • (z : O.FormV) →
      O.heckePolyOnForms hw hw_off ξ (Λ z) = a • (Λ z : O.FormV)

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.DeepLevelPoincarePeriod
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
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

/-- The rational vector `y` of `V ⊕ ⟨1⟩` is the last column of `γ`: in the coordinates at any point
`u` it is the last column of the adelic matrix of `u⁻¹ γ (k ⊕ 1)`, for every `k`. Here `⟨1⟩` is
the standard line `signedSpace E 1`; it needs a primitive root of unity of order `5040` in `E`. -/
def New.Space.IsLastColumn {E n : Type} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [HasPrimitiveRoot5040 E] (V : Space E n s)
    (γ : G E (s ⊕ᵥ (1 : Unit → ℤˣ))) (y : n ⊕ Unit → E) : Prop :=
  ∀ (k : G E s) (u : G E (s ⊕ᵥ (1 : Unit → ℤˣ))),
    ((V.sum (signedSpace (n := Unit) E 1)).move u).vecAtPoint y =
      (u⁻¹ * γ * inlLine E s k).adeleMatrix *ᵥ Pi.single (.inr ()) 1

end DeepLevelPeriod
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Chain.TriangleLifts
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta lifts as a triangle of arrows: spaces, lifts, descents and the first lift

This file arranges the theta lifts between the hermitian spaces `D.gridSpace i z 0 n` in a triangle
of positions `(i, n)`. The flag `z` selects one of two chains of spaces; see
`New.Determinant.Chain.ChainNorms`. The lift and the transposed lift of forms along an edge
(`New.Exchange.IsEdgeFamily`) with a finite datum modulo a modulus are `New.Exchange.modLift` and
`New.Exchange.modTransposedLift`, and this file writes them as integrals and treats the opposite
space. It defines the spaces and lifts of the triangle, and it proves, for `i < m`, the injectivity
and the norm of the first lift of row `i` on the subspace of fixed level. It also defines the left
and reversed pairs, the descents `New.Data.triangleTransposedLift` from `(i, n + 1)` to `(i + 1, n)`
along a left pair, and the ascents `New.Data.triangleReversedLift` from `(i + 1, n)` to `(i, n + 1)`
along the reversed pair.

## Main definitions and results

* `New.Data.TriangleForm`, `New.Data.triangleLift`, `New.Data.triangleNegEquiv`,
  `New.Data.triangleBase`, `New.Data.triangleEmbedding`: the forms at `(i, n)`, the lift to
  `(i, n + 1)`, the copies at `(i, 0)` of the forms at `(0, 0)`, the subspace of fixed level, and
  its embedding at `(i, 0)`.
* `New.Data.triangleFirstLift`, `New.Data.exists_hasSum_inner_triangleFirstLift`: the first lift of
  a row, read on forms at `(0, 0)`; for `i < m`, its injectivity and norm on the subspace of fixed
  level, by Rallis' formula `New.SiegelWeil.rallis_inner_product_cosetTerm`.

Notions from other files:
* `New.Data.gridSpace`: The hermitian space at the node (i, j) of grid z with offset o, for the
  signs `New.Data.gridSigns`.
* `New.Data.chosenLevel`: The level J_M consists of the elements of K₀ = `New.stdLevel` that are 1
  modulo the chosen places `New.Data.chosenPlace`.
* `New.Data.triangleModulus`, `New.Data.triangleGLCard`: the modulus 𝔪 of the triangle, and the
  order of the general linear group of a node modulo 𝔪. A lift times this order is the lift for the
  measure that gives the principal level of 𝔪 the volume 1.

## Relation to the literature

See `New.Determinant.Chain.ChainNorms` for related work.
-/

noncomputable section

section TriangleArrows

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.ComplexConjugate _root_.Fintype _root_.LinearMap

namespace New

open _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Modulus _root_.GRHReadable.New.SiegelWeil _root_.ComplexInnerProductSpace

variable {E N N' : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N']
  [DecidableEq N'] {s : N → ℤˣ} {s' : N' → ℤˣ} (S : Space E N s) (T : Space E N' s') {I : Type*}

/-! ### The opposite space; lifts and transposed lifts as integrals -/

/-- The character `(α M)⁻¹ υⁿ` on a space with index type `M` of cardinality `n`, where
`υ = upsilonU1` is the splitting character of the Weil data, restricted to the norm-one ideles. The
conjugate of a theta kernel with characters `α` is a multiple of a kernel from the opposite space
with these characters (`New.exists_conj_modKernel_eq_mul_modKernel_neg`). -/
abbrev oppositeChar (α : ∀ (M : Type) [Fintype M], AutChar E) (M : Type) [Fintype M] : AutChar E :=
  (α M)⁻¹ * upsilonU1 ^ card M

end New

end TriangleArrows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.GluedForms
attribute [-instance] _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Gluing: the descent of product forms and the denominators

This file treats forms on the definite space `V = V″ ⊕ V°` glued, in
`New.OneLift.ComparisonOperator.GluedLattices`, from a vector for `V″` and a vector for `V°`
across a change of lattice at the chosen places.

The data are a descent pair `O` (`New.DescentPair`), with the space `W = O.W` of rank `r`, and a
splitting `V : New.Rows.DividedSplitting N m a O z`. Here `N` indexes `V″`, `m` indexes `V°`,
`z : r ↪ m` marks `r` basis vectors of `V°`, and `a` indexes the rows of a matrix `s` modulo `ϖ²`,
the linear forms on `V″` on which a finer congruence is imposed. The idele `ϖ = O.genIdele`
generates the product of the chosen places `O.chosenPlace i`, and `Q` is the product of the places
`O.twistPlace i`. We write `(1; 0)` for an inclusion matrix `New.inclMatrix` with `r` columns.

The datum of the theta lift from `W` to `V` asks for `x ≡ (1; 0)` modulo `ϖ`. A product datum asks
for conditions modulo `ϖ²` on the two blocks of `x`. The lattice that connects them is spanned by
the columns of the matrix that is `(1; 0)` on both summands, by `L″_s = {u | s u ≡ 0 modulo ϖ}` in
`V″` and by `ϖ` times the standard lattice of `V°`. The matrix of a basis is called `γ`, and it is
handled through the integral matrix `ϖ γ⁻¹`.

This file computes the descent to `W` of product forms on a glued lattice, from which the slices
of a lift are read off. It also bounds the p-adic gauge of the Cartan product at the point
`(h, h') γ`.

## Main definitions and results

* Slices of lifts. `New.Rows.DividedSplitting.normalizedDescent_productForm`: if `V.IsGlued s L` and
  `b * b' = O.charV`, the descent to `W` of a product form is the complex conjugate of the product
  of `L.weilScalar` with a sum over the congruence group, whose terms are products of a kernel on
  `V″` and one on `V°`. `New.Rows.DividedSplitting.normalizedDescent_stdClassSum_productForm`: the
  same for the sum of product forms over the classes, with `New.Rows.kernelClassSum` on `V″`.
* The denominators. `New.Rows.DividedSplitting.weylGauge_cartanProduct_le`: for a glued lattice, a
  natural number `M ≠ 0` divisible by `ϖ` and points `h`, `h'` on the two summands, the gauge of
  the product of two vectors at the point `(h, h') γ` (with `(h, h')` made block diagonal along
  `V.ε : N ⊕ m ≃ n`) is at most `‖M‖⁻¹ ^ V.denominatorExponent` times their gauges.

Notions from other files:
* `New.DescentPair`: A descent pair: chosen places and twist places, a space W of rank r with
  numbered basis vectors, an embedding of indices into n > r, two diagrams given by their numbers of
  columns of each height, and a character μ whose tame part, a character `O.tamePart w` of the
  residue field at each place w, is trivial off these places.
* `New.LevelPlaces.levelModulus`, `New.Rows.liftMod`: `levelModulus c` is the modulus ϖ^c·Q, and
  `levelModulus c false` is ϖ^c. `liftMod` is a chosen lift of an invertible matrix modulo an
  ideal to an integral point of G_f that is 1 outside the places dividing the ideal and their
  conjugates.
* `New.inclMatrix`: For a map u: m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.
* `New.modKernel`: The theta kernel at (g, h) of the datum given by a function on matrices modulo an
  ideal and the Fock vector of a polynomial.
* `New.WeylIndex`: `WeylIndex n κ` indexes the standard basis of the vectors of weight κ in n
  letters. Here `κ τ h` is the number of columns of height h at the infinite place τ.

## Relation to the literature

See `New.OneLift.ComparisonOperator.GluingMaps` and
`New.OneLift.ComparisonOperator.FirstFactors` for related work.
-/

noncomputable section

namespace New.Rows

/-!
## The descent of product forms

The descent `O.normalizedDescent` pairs a form on `V` with the theta kernel; it is adjoint to the
lift from `W`. So the slices of a lift are read off from the descents of product forms.

* `New.Rows.DividedSplitting.normalizedDescent_classForm_mul`: the descent of the form supported on
  the class of `h * L.point` is the complex conjugate of the product of `L.weilScalar` with a kernel
  at `h`. The datum of the kernel at `S` is nonzero only when `(ϖ γ⁻¹) S ≡ ϖ (1; 0)` modulo `ϖ²`.
  There it is a product of values of `O.tamePart` on determinants at the places of `Q`.
* `New.Rows.fockPoly_cartanProduct`: the Fock polynomial of the product of a vector on `V″` and a
  vector on `V°` is the product of their polynomials.
-/

section GluedFormTheta

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Modulus _root_.MvPolynomial _root_.Sum

variable {E r n N m a : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m]
  {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z) {L : DividedLattice O}

omit [DecidableEq n] in
/-- The kernel `kernelClassSum` of `c • y` is `c` times that of `y`. It is the sum, over classes `h`
of the level fixing the rows `w` and the columns off `e`, of the theta kernel of W (signs `O.signs`)
and the standard space on `m`, with character `b` on the latter and the polynomial of `y h`. -/
lemma kernelClassSum_smul [DecidableEq m] [WeilData E]
    (b : AutChar E) (w : Matrix a m O.chosenModulusSq.ResidueRing) (e : r ↪ m)
    (c : ℂ) (y : Gf E m → WeylIndex m O.colsPlus → ℂ) (g : G E O.signs) :
    kernelClassSum O b w e (fun h : Gf E m ↦ c • y h) g = c * kernelClassSum O b w e y g := by
  simp [kernelClassSum, mul_classSum, ← modKernelBilin_apply]

end GluedFormTheta

end New.Rows

/-!
## A p-adic gauge bound for the Cartan product

In this section `V` is a divided splitting of the descent pair `O` along `z`, `p` is a prime, `ι` is
a p-adic place (an embedding of ℂ in ℂ_p) and `M` is a nonzero natural number. The bounds assume
that `M` is divisible by `ϖ`.

* `New.Rows.DividedSplitting.denominatorExponent`: the exponent of `M` that the change of lattice
  costs. On `V″`, where the columns of the diagram are long, it costs `card a` for each column,
  whatever the height.

The gauge `New.weylGauge κ e g ξ` is the largest `p`-adic absolute value of a coordinate of `g⁻¹`
applied to `ι ∘ ξ` in the weight `(κ, e)`. The place `ι` is not a positional argument. It comes from
the `PadicPlace p` instance, or it is given by name as `(ι := …)`.
-/

end
end GRHReadable
end


