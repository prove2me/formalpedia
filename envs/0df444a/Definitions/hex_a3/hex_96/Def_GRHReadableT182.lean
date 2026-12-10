-- Prove2me | Definitions.hex_a3.hex_96.Def_GRHReadableT182
-- name    : GRHReadableT182
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:58:56.618553+00:00
-- url     : https://prove2.me/theorems/a396fdf0-59ad-5090-a73e-c8f779df90f4
-- title:
--   Definitions bundle GRHReadableT182 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 87 declarations of that development: 24 definitions, 2 inductive types or structures and 61 theorems. The definitions and types are `GRHReadable.New.Data.dualPairing`, `GRHReadable.New.Data.eigenPart`, `GRHReadable.New.Data.heckeOperator`, `GRHReadable.New.Data.restrictToFormY`, `GRHReadable.New.Data.targetDim`, `GRHReadable.New.Data.translatedPointDatumY`, `GRHReadable.New.Data.transposedLiftY`, `GRHReadable.New.Seesaw.AwayLatticeQuotient`, `GRHReadable.New.Seesaw.DoubleLiftData.isotropicCoeff`, `GRHReadable.New.Seesaw.DoubleLiftData.planeCoeff`, `GRHReadable.New.Seesaw.IsAdmissibleEval`, `GRHReadable.New.Seesaw.IsNeighbourVector`, `GRHReadable.New.Seesaw.IsScalingAtM`, `GRHReadable.New.Seesaw.PairIndex.lastSource`, `GRHReadable.New.Seesaw.PairIndex.lastTarget`, `GRHReadable.New.Seesaw.awayLattice`, `GRHReadable.New.Seesaw.lastScaling`, `GRHReadable.New.Seesaw.latticeUnitary`, `GRHReadable.New.Seesaw.neighbourAxis`, `GRHReadable.New.Seesaw.neighbourCoeff`, `GRHReadable.New.Seesaw.neighbourLattice`, `GRHReadable.New.Seesaw.neighbourMatrix`, `GRHReadable.New.Seesaw.neighbourUnitary`, `GRHReadable.New.Seesaw.scalingUnitary`, `GRHReadable.New.Seesaw.stdPairSpace`, `GRHReadable.New.Seesaw.zeroTermLattice`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Weil.Periods.Unfolding`, `New.Determinant.AuxiliaryForms.SpanningForms`, `New.Determinant.Norms.AdjointThetaLift`, `New.Spanning.Multiplicities.EqualMultiplicities`, `New.Spanning.Multiplicities.HeckeEigensystems`, `New.UpperBound.Objects.PoincareMap`, `New.UpperBound.Objects.Rows`, `New.UpperBound.Seesaw.AdmissibleEvaluation`, `New.UpperBound.Seesaw.EdgePairEvaluation`, `New.UpperBound.Seesaw.GoodDatum`, `New.UpperBound.Seesaw.LevelIdeles`, `New.UpperBound.Seesaw.NeighbourLattice`, `New.UpperBound.Seesaw.NeighbourVacuum`, `New.UpperBound.Seesaw.SeesawIdentity`, `New.UpperBound.Seesaw.UnfoldingStages`.
--
--   **Imports.** It imports the bundles `GRHReadableT168`, `GRHReadableT170`, `GRHReadableT172`, `GRHReadableT173` and `GRHReadableT174` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT186`, `GRHReadableT187`, `GRHReadableT204`, `GRHReadableT205`, `GRHReadableT208`, `GRHReadableT213`, `GRHReadableT215`, `GRHReadableT217`, `GRHReadableT221`, `GRHReadableT223`, `GRHReadableT224` and `GRHReadableT225`; the statements `GRHReadable.New.Data.exists_chainDeterminant_one_div_eq`, `GRHReadable.New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div`, `GRHReadable.New.Data.heightLe_chainDeterminant_one_div`, `GRHReadable.New.Data.heightLe_liftDeterminant_ratio`, `GRHReadable.New.Data.integral_forms_long`, `GRHReadable.New.Data.mul_completion_cost_le`, `GRHReadable.New.Data.targetDim_eq_finrank_goodForms_spaceW`, `GRHReadable.New.Selmer.denominatorLe_range_goodLift`, `GRHReadable.New.Selmer.exists_isMainSummand_descentPair` and `GRHReadable.New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial`; the proofs of `GRHReadable.New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div`, `GRHReadable.New.Data.heightLe_chainDeterminant_one_div`, `GRHReadable.New.Data.integral_forms_long`, `GRHReadable.New.Data.mul_completion_cost_le`, `GRHReadable.New.Data.range_goodLift_le_range_inf_ker`, `GRHReadable.New.Data.targetDim_eq_finrank_goodForms_spaceW`, `GRHReadable.New.Selmer.denominatorLe_range_goodLift`, `GRHReadable.New.Selmer.exists_isMainSummand_descentPair`, `GRHReadable.New.Selmer.exists_mFoldTwist_hasDenominatorsLe` and `GRHReadable.New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8a.hex_99.Def_GRHReadableT168
import Definitions.hex_91.hex_dd.Def_GRHReadableT170
import Definitions.hex_30.hex_87.Def_GRHReadableT172
import Definitions.hex_51.hex_ca.Def_GRHReadableT173
import Definitions.hex_cf.hex_63.Def_GRHReadableT174

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.Unfolding
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# One step of the seesaw unfolding of the theta integral over the Bessel group

This file unfolds the period of an equivariant function `W` (`New.Grading.IsEquivariant`) on the
Bessel group `New.Grading.besselGroup` of `Y` against the theta kernel, where the strings of `Y`
and `Y'` have lengths `s` and `s - 1`. The theta kernel at `(r, h)` is `θ` of the translate
`twistedPairWeil α (r, h) Φ`; it is expanded in constant terms indexed by rational maps `V → V'`
modulo those of degree at least zero (`New.Grading.nonnegMaps`). Over a set of classes that is
stable under the rational points of the Bessel group and in which no chosen representative survives
(`New.Grading.Survives`), the sum of the terms integrates to zero. Hence only the translates of
`𝒞 = New.Grading.agreeingClasses` by the rational points of `U(V')` contribute. This writes the
period as a sum of values of `New.Grading.unfoldStep`, and its integral against a rapidly decreasing
automorphic `y` as an integral of `New.Grading.unfoldStep` times `y`.

## Main definitions and results

* `New.Grading.hasSum_unfoldStep`: for `W` equivariant, the period of `W` against the theta kernel
  at `h` is the sum of the values of `New.Grading.unfoldStep` at `γ h` over the rational points `γ`
  of `U(V')`, modulo those of `Y'.besselGroup` on the left.
* `New.Grading.integral_besselGroup_unfold`: the period of `W` against the theta integral of a
  rapidly decreasing automorphic `y` unfolds to the integral of `New.Grading.unfoldStep` times `y`
  modulo the rational points of `Y'.besselGroup`.

Notions from other files:
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Grading.ratBessel`: The rational points of U(V) that lie in the Bessel (Fourier–Jacobi)
  subgroup of the grading Y.
* `New.Grading.constTerm`: the constant term of `f` at `w` along the maps of positive degree.
* `New.Grading.unfoldStep`: the function `h ↦ ∫ W(r) * Y.constTermAtStringMap Y' α f r h dr` on
  U(V′)(𝔸), integrated over the Bessel group of `Y` modulo its rational points.
* `New.Grading.agreeingClasses`: the set `𝒞` of classes whose chosen representative agrees with
  `T = Y.stringMap Y'` (`New.Grading.AgreesWithStringMap`).

## Relation to the literature

Transfer of Bessel and Fourier–Jacobi periods under a theta lift (one unfolding step).
Here the setting is unitary pairs and hook orbits with a definite complement, and the Bessel and
Fourier–Jacobi cases are treated together. The period is taken against any continuous automorphic
function with the generic unipotent character, for a rapidly decreasing form, and the unfolded
integral converges absolutely. Source: B. Wang Peng Jun, Global theta lifting and automorphic
periods associated to nilpotent orbits, J. Number Theory 271 (2025) 122–149, Prop. 3.2 and Thm. 4.5;
for the local case, R. Gomez, C.-B. Zhu, GAFA 24 (2014) 796–853; for unitary hooks, M. Furusawa, K.
Morimoto, Math. Ann. 391 (2025) §3.
-/

noncomputable section

namespace New.Grading

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Set _root_.Set _root_.MulAction _root_.ProbabilityTheory _root_.GRHReadable.New.Space _root_.QuotientAddGroup _root_.Subtype _root_.Set.Subtype _root_.ENNReal _root_.ContinuousLinearMap

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  {s : ℕ} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {N : E} {V : Space E ι ε} {V' : Space E ι' ε'}
  {Y : Grading V N X s} (Y' : Grading V' N X' (s - 1)) [WeilData E]
  (α : ∀ (n : Type) [Fintype n], AutChar E) (Φ : 𝒮 (V.hom V')) {W : Y.besselGroup → ℂ} {d : ι' → ℤ}

/-- Take the weights `d = 0` and `W` equivariant. Only the classes in `Y.agreeingTranslates Y'`, the
rational translates of the classes that agree with `T = Y.stringMap Y'`, contribute: the integrals
of their terms `classTerm α Φ W w h` add up to the period of `W` against the theta kernel. -/
lemma tsum_agreeingTranslates (hW : Y.IsEquivariant W) (h : G E ε') :
    ∑' w : Y.agreeingTranslates Y', ∫ r : Y.besselGroup, classTerm α Φ W w.1 h r ∂Y.besselMeasure =
      ∫ r : Y.besselGroup, W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ) ∂Y.besselMeasure := by
  have h_killed : ∀ w ∈ univ \ Y.agreeingTranslates Y', ¬Y.Survives Y' 0 w.out := by
    -- If `w` survives, some rational `δ` makes `δ w` agree with `T`.
    rintro w ⟨-, hw⟩ survives
    obtain ⟨δ, δ_rat, agrees⟩ : ∃ δ ∈ V'.Γ,
        Y.AgreesWithStringMap Y' (V'.ratCoordMatrix δ * (w.out : Matrix ι' ι (𝔸 E))) :=
      Y.exists_agreesWithStringMap Y' w.out w.out.property survives
    let δ₀ : V'.ratParabolic 0 := ⟨δ, δ_rat, nofun⟩
    have δ₀_smul : ((1 : Y.ratBessel), δ₀) • w ∈ Y.agreeingClasses Y' 0 :=
      (agreesWithStringMap_out_smul Y' (by simp) (1, δ₀) w).2 (by simpa using agrees)
    exact hw ⟨δ₀, δ₀_smul⟩
  have h_stable : ∀ w ∈ univ \ Y.agreeingTranslates Y', ∀ γ : Y.ratBessel,
      (γ, (1 : V'.ratParabolic 0)) • w ∈ univ \ Y.agreeingTranslates Y' := by
    -- If `(γ, δ) • w` agrees with `T`, so does `(1, δ) • w`: apply `(γ⁻¹, 1)`.
    rintro w ⟨-, hw⟩ γ
    refine ⟨mem_univ _, fun ⟨δ, hδ⟩ ↦ hw ⟨δ, ?_⟩⟩
    simpa [smul_smul] using smul_mem_agreeingClasses_iff Y' (by simp) (γ⁻¹, 1) hδ
  simp only [← tsum_classTerm Y' α Φ]
  exact tsum_integral_eq_of_not_survives Y' α Φ hW (by simp) h (subset_univ _) h_killed h_stable

/-- For `W` equivariant and every `h`, the period of `W` against the theta kernel at `h` is the sum
of the values of the unfolded function `Y.unfoldStep Y' α Φ W` at `γ h`, over `γ` in
`Y'.ratBessel \ V'.Γ`. Here `γ` is the inverse of the chosen representative of a left coset `q`. -/
lemma hasSum_unfoldStep (hW : Y.IsEquivariant W) (h : G E ε') :
    HasSum (fun q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ ↦
        Y.unfoldStep Y' α Φ W ((q.out : G E ε')⁻¹ * h))
      (∫ r : Y.besselGroup, W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ)
        ∂Y.besselMeasure) := by
  -- Only the translates of `𝒞` survive, and the integrals of the terms of one translate add up to
  -- one value of the unfolded function.
  obtain ⟨e, he⟩ := exists_equiv_agreeingTranslates Y' α Φ hW
  have all_translates : HasSum
      (fun w : Y.agreeingTranslates Y' ↦ ∫ r, classTerm α Φ W w.1 h r ∂Y.besselMeasure)
      (∫ r, W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ) ∂Y.besselMeasure) :=
    (hasSum_integral_classTerm Y' α Φ hW (by simp) h _).summable.hasSum_iff.2
      (tsum_agreeingTranslates Y' α Φ hW h)
  have one_translate (q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) : HasSum
      (fun w : Y.agreeingClasses Y' 0 ↦ ∫ r, classTerm α Φ W (e (q, w)).1 h r ∂Y.besselMeasure)
      (Y.unfoldStep Y' α Φ W ((q.out : G E ε')⁻¹ * h)) := by
    simp only [he]
    exact (hasSum_integral_classTerm Y' α Φ hW (by simp) _ _).summable.hasSum_iff.2
      (tsum_integral_classTerm_agreeingClasses Y' α Φ hW _)
  exact (e.hasSum_iff.2 all_translates).prod_fiberwise one_translate

/-- For an equivariant `W` and a rapidly decreasing `y`, the sum over `γ` in `Y'.ratBessel \ V'.Γ`
of the norms of `Y.unfoldStep Y' α Φ W (γ h) * y h` is at most a constant, independent of `h`, times
the (finite) total mass of `Y.besselMeasure`. -/
lemma exists_tsum_enorm_unfoldStep_mul_le (hW : Y.IsEquivariant W) {y : G E ε' → ℂ}
    (hy_rapid : V'.IsRapid y) :
    ∃ c : NNReal, ∀ h : G E ε', ∑' q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ,
      ‖Y.unfoldStep Y' α Φ W ((q.out : G E ε')⁻¹ * h) * y h‖ₑ ≤ c * Y.besselMeasure univ := by
  -- Each value is a sum of integrals of terms over one translate of `𝒞`.
  have term_cont (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps 0) : Continuous ↿(classTerm α Φ W w) :=
    continuous_classTerm Y' α Φ hW (by simp) w
  obtain ⟨c, bound⟩ : ∃ c : NNReal, ∀ (h : G E ε') (S : Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps 0))
      (r : Y.besselGroup), ∑' w : S, ‖classTerm α Φ W w.1 h r * y h‖ₑ ≤ c :=
    exists_tsum_enorm_classTerm_mul_le Y' α Φ hW hy_rapid
  obtain ⟨e, he⟩ := exists_equiv_agreeingTranslates Y' α Φ hW
  refine ⟨c, fun h ↦ ?_⟩
  calc _ ≤ ∑' (q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) (w : Y.agreeingClasses Y' 0),
          ‖∫ r, classTerm α Φ W (e (q, w)).1 h r * y h ∂Y.besselMeasure‖ₑ := by
        simp only [he, ← tsum_integral_classTerm_agreeingClasses Y' α Φ hW, ← tsum_mul_right,
          integral_mul_const]
        exact ENNReal.tsum_le_tsum fun q ↦ enorm_tsum_le_tsum_enorm
    _ = ∑' w : Y.agreeingTranslates Y',
          ‖∫ r, classTerm α Φ W w.1 h r * y h ∂Y.besselMeasure‖ₑ := by
        rw [← e.tsum_eq, ENNReal.tsum_prod']
    _ ≤ ∑' w : Y.agreeingTranslates Y',
          ∫⁻ r, ‖classTerm α Φ W w.1 h r * y h‖ₑ ∂Y.besselMeasure :=
        ENNReal.tsum_le_tsum fun w ↦ enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ r, ∑' w : Y.agreeingTranslates Y',
          ‖classTerm α Φ W w.1 h r * y h‖ₑ ∂Y.besselMeasure := by
        rw [lintegral_tsum (by fun_prop)]
    _ ≤ ∫⁻ _, c ∂Y.besselMeasure := lintegral_mono (bound h _)
    _ = c * Y.besselMeasure univ := lintegral_const _

/-- Let `W` be a `ψ_U`-equivariant function on the Bessel group of `Y`, and let `y` be an
automorphic function of rapid decay on `U(V')(𝔸)`. Write `Y.unfoldStep Y' α Φ W h` for the integral
of `W r * Y.constTermAtStringMap Y' α Φ r h` over the Bessel group of `Y` modulo its rational
points. Then `h ↦ Y.unfoldStep Y' α Φ W h * y h` is integrable over `Y'.ratBessel \ U(V')(𝔸)`, and
its integral there equals `∫ W(r) ∫ θ(ω(r, h) Φ) y(h) dh dr`, where `ω = twistedPairWeil α`, `h`
runs over `V'.Γ \ U(V')(𝔸)` and `r` over the Bessel group of `Y` modulo its rational points. -/
lemma integral_besselGroup_unfold (hW : Y.IsEquivariant W) {y : G E ε' → ℂ}
    (hy : V'.IsAutomorphic y) (hy_rapid : V'.IsRapid y) :
    Integrable (fun h : G E ε' ↦ Y.unfoldStep Y' α Φ W h * y h) Y'.ratBessel.quotMeasure ∧
    ∫ r : Y.besselGroup, W r * ∫ h : G E ε',
        θ (V.hom V') (twistedPairWeil α (r.1, h) Φ) * y h ∂V'.quotMeasure ∂Y.besselMeasure =
      ∫ h : G E ε', Y.unfoldStep Y' α Φ W h * y h ∂Y'.ratBessel.quotMeasure := by
  -- Exchange the two integrals, write the period over the Bessel group as a sum over cosets
  -- (`hasSum_unfoldStep`), and unfold that sum.
  have y_cont : Continuous y := hy.continuous
  have unfold_cont : Continuous (Y.unfoldStep Y' α Φ W) := continuous_unfoldStep hW
  let k (q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) (h : G E ε') : ℂ :=
    Y.unfoldStep Y' α Φ W ((q.out : G E ε')⁻¹ * h) * y h
  have k_meas (q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) : Measurable (k q) :=
    Continuous.measurable (by fun_prop)
  have k_sum (h : G E ε') : ∑' q : (univ : Set (V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ)), k q h =
      (∫ r : Y.besselGroup, W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ)
        ∂Y.besselMeasure) * y h :=
    (tsum_univ fun q ↦ k q h).trans ((hasSum_unfoldStep Y' α Φ hW h).mul_right (y h)).tsum_eq
  -- The term of a coset may be read at any representative, so `V'.Γ` permutes the terms.
  have k_eq (δ : V'.Γ) (h : G E ε') :
      k δ h = Y.unfoldStep Y' α Φ W ((δ : G E ε')⁻¹ * h) * y h := by
    have h_mem : (δ : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ).out⁻¹ * δ ∈
        Y'.ratBessel.subgroupOf V'.Γ := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    simpa [k, mul_assoc] using
      congrArg (· * y h) (unfoldStep_rat_mul _ h_mem ((δ : G E ε')⁻¹ * h))
  have k_smul (δ : V'.Γ) (q : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) (h : G E ε') :
      k (δ • q) (δ * h) = k q h := by
    rw [← Quotient.mk_smul_out, k_eq]
    simp [k, mul_assoc, hy.rat_mul _ δ.2]
  have k_one : k (1 : V'.Γ) = fun h : G E ε' ↦ Y.unfoldStep Y' α Φ W h * y h :=
    funext fun h ↦ by simpa using k_eq 1 h
  have stab_eq : (stabilizer V'.Γ ((1 : V'.Γ) : V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ)).map
      V'.Γ.subtype = Y'.ratBessel := by
    rw [stabilizer_quotient, subgroupOf_map_subtype, inf_of_le_left inf_le_left]
  have finite : ∫⁻ h, ∑' q, ‖k q h‖ₑ ∂V'.quotMeasure < ∞ := by
    obtain ⟨c, bound⟩ := exists_tsum_enorm_unfoldStep_mul_le Y' α Φ hW hy_rapid
    grw [bound]
    -- `withDensity_apply` would unfold the quotient measure, whose total mass is finite.
    simp [mul_lt_top_iff, -withDensity_apply]
  have : Countable (V'.Γ ⧸ Y'.ratBessel.subgroupOf V'.Γ) := Quotient.countable
  obtain ⟨integrable, unfolded, -⟩ := integral_tsum_orbit_of_lt_top_or_integrable (μ := volume)
    (D := univ)
    val_injective V'.Γ.range_subtype k_meas k_smul stab_eq (fun q ↦ by simp [orbit_eq_univ])
    (.inl finite)
  simp only [k_sum, k_one] at integrable unfolded
  have product_integrable : Integrable (Function.uncurry fun h (r : Y.besselGroup) ↦
      W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ) * y h)
      (V'.quotMeasure.prod Y.besselMeasure) := by
    have W_cont : Continuous W := hW.continuous
    obtain ⟨c, bound⟩ := exists_tsum_enorm_classTerm_mul_le Y' α Φ hW hy_rapid
    refine ⟨(Continuous.measurable (by fun_prop)).aestronglyMeasurable,
      .of_bounded_enorm (C := c) coe_ne_top (.of_forall fun ⟨h, r⟩ ↦ ?_)⟩
    rw [Function.uncurry_apply_pair, ← tsum_classTerm Y' α Φ, ← tsum_mul_right]
    exact enorm_tsum_le_tsum_enorm.trans (bound h univ r)
  have fubini : ∫ r : Y.besselGroup, W r * ∫ h : G E ε',
        θ (V.hom V') (twistedPairWeil α (r.1, h) Φ) * y h ∂V'.quotMeasure ∂Y.besselMeasure =
      ∫ h : G E ε', (∫ r : Y.besselGroup, W r * θ (V.hom V') (twistedPairWeil α (r.1, h) Φ)
        ∂Y.besselMeasure) * y h ∂V'.quotMeasure := by
    simp only [← integral_const_mul, ← mul_assoc, ← integral_integral_swap product_integrable,
      integral_mul_const]
  exact ⟨integrable, fubini.trans unfolded⟩

end New.Grading

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.Rows
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Spaces Y_j and W_j, the forms on them, and the target parameter

This file treats the hermitian spaces Y_j and W_j and the forms on them, for admissible data
`New.Data` and a tame character ϑ with modulus Q. The chosen places are the prime divisors of
`New.Data.piM`, written π̄₀π̄₁ as one symbol, with conjugate `New.Data.piMBar` written π₀π₁. These
are one half of the places above M = p₀p₁, and N = ππ̄ is the level. The target parameter ς
(`New.Data.targetParameter`) is a staircase whose lower steps are at least the gap h = 2h₂ apart, so
the spaces of forms `New.Data.principalForms` are finite-dimensional. This file also sets up the
levels and Weil representation data along the spaces Y_j, the gaps of the target parameter, and the
Harish-Chandra parameters on the descent pairs (W_j, V_j).

## Main definitions and results

* `New.Data.spaceY`: the spaces Y_j with their lattices; `New.Data.spaceW`: the diagonal spaces W_j.
* `New.Data.goodForms`: the image of the idempotent e₀ on forms of principal level at the chosen
  places.
* `New.Data.isCuspKernel_typeKernel_paramW`: for signs such that entries of ς at indices of opposite
  sign differ by at least h, the kernel of this parameter (`New.Data.paramW` = 2ς) is a cusp kernel
  of order h₂.
* `New.Data.paramsCorrespond_descentPair`, `New.Data.fitsParams_descentPair`: the parameters on W_j
  and V_j correspond, by insertion of the block of the centre −w_j, and the descent pair (W_j, V_j)
  satisfies `New.DescentPair.FitsParams`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Data.TameChar`: a character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q
  of places of norm prime to MN, Q disjoint from its conjugate.
* `New.Data.liftWeight`: the weight w_j = κ(σ) + j·h + h₂ at the infinite place σ, with
  κ = `New.Data.weight`, h the gap and h₂ half the gap.
-/

noncomputable section

namespace New.Data

open _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Seesaw

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-! ### Sizes and places -/

/-! ### Ideles, lattices and spaces -/

/-! ### Forms and descent pairs -/

/-- The complex dimension of the space of target forms (`New.Data.targetForms`), the good forms on
Y₀. -/
abbrev targetDim : ℕ := Module.finrank ℂ D.targetForms

end New.Data

namespace New.Data

/-!
## Levels and Weil representation data along the chain of spaces

* `New.Data.levelY`: the integral points of `U(Y_j)` that reduce to 1 at all level places
  `New.Data.levelPlaces` (the chosen places above p₀p₁ and those of Q).
* `New.Data.LevelReductionsY`: the group of families of reductions at the level places.
* `New.Data.pointDatumY`: the datum named by the indicator of the inclusion `Y_j → Y_{j+1}` modulo
  the level places `New.Data.levelPlaces`.
-/

/-!
## Gaps of the target parameter and finiteness of spaces of forms

* `New.Data.hasGap_signsY_paramW`, `New.Data.hasGap_paramW`: for the signs of Y₀ and of W_j, entries
  of ς at indices of opposite sign differ by at least h (`New.HCParam.HasGap`).
-/

/-!
## Harish-Chandra parameters on the seesaw spaces and descent pairs

* `New.Data.isHCParam_paramY`: the parameters on Y_m are those of the weight of the algebraic forms
  on this space.

Parameters are doubled so as to be integers.
-/

section Parameters

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Fintype _root_.GRHReadable.New.Exchange

attribute [-grind] m_even

end Parameters

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Multiplicities.HeckeEigensystems
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.Representation end GRHReadable.Representation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Spherical Hecke operators away from the level, and eigensystems

The level `M` is the product of the primes `D.levelPrime 0`, `D.levelPrime 1`, and `D.chosenPlace`
runs through the chosen places above it. The spherical Hecke operators away from `M` form an algebra
that acts at once on the forms `D.principalForms V` of principal level for all hermitian spaces `V`.
It commutes with the finite group `D.chosenGL`, so it acts on the good forms `D.goodForms V`, the
image of the idempotent `D.e₀`.

## Main definitions and results

* `New.Data.sphericalAlgebra`, `New.Data.heckeAlgebra`: the spherical elements of the group algebra
  and the operators that they give; `New.Data.heckeOnGood` is the action on good forms.
* `New.Data.heckeOperator`: the operators `T_{w,i}` at the places `New.Data.IsSplitOffLevel`, as
  members of the Hecke algebra; `New.Data.principalHeckeSplit` is the operator on one space.
* `New.Data.eigenPart`: the part with a given eigensystem. The parts are independent
  (`New.Data.iSupIndep_eigenPart`), and in finite dimension they span the forms
  (`New.Data.iSup_eigenPart_eq_top`).
* `New.Data.exists_hecke_proj_eigenPart`: a Hecke operator that is `1` on one part and `0` on
  finitely many others.

Notions from other files:
* `New.Data.principalForms`: the forms on `V` of archimedean type `typeKernel D.paramW s` that are
  fixed by the principal level `J_M = D.chosenLevel` at the chosen places; `V.formRep` is the
  action of the finite adelic unitary group `G_f = Gf E n` on forms, and `K₀ = stdLevel E n` is its
  standard maximal compact subgroup.
* `New.heckeSplit`: the Hecke operator `T_{w,i}` at a split place `w`, of the double coset of
  `diag (ϖ 1_i, 1)`.
* `New.universalLevelAlgebra`: the elements of a group algebra that keep the vectors of a given
  level in every representation.
-/

noncomputable section

namespace New

open _root_.Submodule _root_.MonoidAlgebra _root_.GRHReadable.Representation _root_.Representation _root_.GRHReadable.New.Gf _root_.Module _root_.ComplexOrder

namespace Data

variable {P : Parameters} (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)

/-- An element `a` of the group algebra of `G^M = D.offLevelGroup`, the elements of the finite
adelic unitary group `G_f` that are `1` at the chosen places above the level `M`, is spherical away
from `M` as soon as it keeps the vectors fixed by `K₀ ∩ G^M` in every representation of `G^M`. -/
lemma mem_sphericalAlgebra_of_mem_universalLevelAlgebra {a : ℂ[D.offLevelGroup]}
    (ha : a ∈ universalLevelAlgebra ((stdLevel D.E D.RowIndex).subgroupOf D.offLevelGroup)) :
    a ∈ D.sphericalAlgebra :=
  D.mem_sphericalAlgebra.2
    (mapDomain_mem_universalLevelAlgebra levelOf_le_stdLevel inf_trivialOn_le_levelOf ha)

/-- Let `G^M = D.offLevelGroup` be the group of the elements of `G_f` that are `1` at the chosen
places, the prime divisors of `D.piM`. Let `a` be a spherical element of its group algebra. Then `a`
gives a member `T` of the Hecke algebra `D.heckeAlgebra`. On each hermitian space `V` with signs `s`
at the infinite places, `T` acts on `D.principalForms V` as `a` does through `V.formRep`. -/
lemma exists_heckeAlgebra_eq_asAlgebraHom {a : ℂ[D.offLevelGroup]} (ha : a ∈ D.sphericalAlgebra) :
    ∃ T : D.heckeAlgebra,
      ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) (y : D.principalForms V),
        (T.val V y).val = (V.formRep (typeKernel D.paramW s)).asAlgebraHom
          (mapDomain D.offLevelGroup.subtype a) y := by
  have h_level {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) :
      mapDomain D.offLevelGroup.subtype a ∈
        levelAlgebra (V.formRep (typeKernel D.paramW s)) D.chosenLevel :=
    universalLevelAlgebra_le _ _ (D.mem_sphericalAlgebra.1 ha)
  let T {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) : End ℂ (D.principalForms V) :=
    ((V.formRep (typeKernel D.paramW s)).asAlgebraHom
      (mapDomain D.offLevelGroup.subtype a)).restrict (mem_levelAlgebra.1 (h_level V))
  -- By the definition of the restriction, each operator of this family acts as the element.
  exact ⟨⟨T, D.mem_heckeAlgebra.2 ⟨a, ha, fun _ _ ↦ rfl⟩⟩, fun _ _ ↦ rfl⟩

/-- Let `w` be a split place of `D.E` such that neither `w` nor its conjugate is a chosen place
above the level `M`, and let `T_{w,i}` be the Hecke operator of the double coset of
`diag (ϖ 1_i, 1)` at `w`. The family of its restrictions `D.principalHeckeSplit V hw i` to the forms
of principal level, as `V` runs over the hermitian spaces, lies in `D.heckeAlgebra`: one spherical
element of the group algebra of `D.offLevelGroup` gives all of them. -/
lemma principalHeckeSplit_mem_heckeAlgebra {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ) :
    (fun {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) ↦ D.principalHeckeSplit V hw i) ∈
      D.heckeAlgebra := by
  -- One element `a` of the group algebra of `G^M` acts as `T_{w,i}` in every representation.
  obtain ⟨a, ha⟩ : ∃ a : ℂ[D.offLevelGroup], ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (Gf D.E D.RowIndex) W),
      ρ.asAlgebraHom (mapDomain D.offLevelGroup.subtype a) = heckeSplit ρ hw.isSplit i :=
    D.exists_asAlgebraHom_eq_heckeSplit hw i
  have h_sph : a ∈ D.sphericalAlgebra := by
    refine D.mem_sphericalAlgebra.2 (mem_universalLevelAlgebra.2 fun W _ _ ρ ↦
      mem_levelAlgebra.2 fun y hy ↦ ?_)
    have hy_sph : y ∈ sphericalAt ρ w :=
      levelSpace_anti (maxCompactAt_le_levelOf hw.notMem_conjClosure) hy
    rw [ha]
    exact heckeSplit_mem_levelSpace hw.isSplit i hy_sph levelOf_le_stdLevel hy
  exact D.mem_heckeAlgebra.2 ⟨a, h_sph, fun V y ↦ by rw [ha, coe_principalHeckeSplit_apply]⟩

open scoped _root_.Classical in
/-- The Hecke operator `T_{w,i}`, as a member of the Hecke algebra, for `x = (w, i)` with `w` split
and not above `M`; it is `0` at the other places. -/
def heckeOperator (x : FinPlace D.E × ℕ) : D.heckeAlgebra :=
  if hx : D.IsSplitOffLevel x.1 then
    ⟨fun V ↦ D.principalHeckeSplit V hx x.2, D.principalHeckeSplit_mem_heckeAlgebra hx x.2⟩
  else 0

/-- The part of the forms of principal level on `V` for the eigensystem `p`: the forms on which
each `D.heckeOperator (w, i)` acts by the scalar `p (w, i)`. -/
def eigenPart (p : FinPlace D.E × ℕ → ℂ) : Submodule ℂ (D.principalForms V) :=
  ⨅ x : FinPlace D.E × ℕ, ((D.heckeOperator x).val V).eigenspace (p x)

end Data

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Norms.AdjointThetaLift
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.DescentPair end GRHReadable.New.DescentPair
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The lift Θ_W, its adjoint and its norm

For a descent pair (`New.DescentPair`, a descent datum) with spaces W and V, the lift Θ_W is the
theta lift from forms on W to algebraic forms on V. The descent `New.DescentPair.normalizedDescent`
maps forms on V to functions on the adelic group of W; it is defined as a class sum and shown here
to be the adjoint of Θ_W. Both commute with the finite group of the chosen places. The finite datum
of the lift is the block datum modulo `π_M Q` times the vacuum, and the block datum is sharp for the
level `J_M`. For the pair `New.Data.descentPair D ϑ j`, which is `(W_j, V_j)` with a tame character
ξ = `ϑ`, the lift Θ_{j,ξ} = `New.Data.singleLift` goes from the forms of level `J_M` on W_j to the
definite space V_j.

## Main definitions and results

* `New.DescentPair.thetaLift`: the lift Θ_W from forms on W to forms on V. It is the lift
  `New.formLift` by the datum `New.DescentPair.fockDatum` of the highest vector, read as an
  algebraic form.
* `New.Data.singleLift`: the lift Θ_{j,ξ} on `New.Data.principalForms` on W_j. It is Θ_W for the
  pair `New.Data.descentPair` when 1 ≤ j ≤ m and 0 otherwise.
* `New.DescentPair.inner_thetaLift`: `New.DescentPair.normalizedDescent` is adjoint to
  `New.DescentPair.thetaLift`, for the Petersson product on `W` and the class sum product on `V`.
* `New.Data.coe_adjoint_singleLift`, `New.Data.normalizedDescent_eq_zero_iff`: the adjoint of
  Θ_{j,ξ} is the descent θ, so θ kills exactly the forms orthogonal to the lifts.
* `New.Data.singleLift_injective`, `New.Data.exists_hasSum_rallisTerm_inner_singleLift`: Θ_{j,ξ} is
  injective, and its Gram form is a constant `A` times the factor `New.DescentPair.gramFactor` of
  the pair times the sum of the terms `New.Data.rallisTerm`.
* `New.Data.exists_hasSum_inner_singleLift`: the same Gram form as a constant `c` times
  `New.DescentPair.twistFactor` times the sum of the terms `cosetTerm`.

Notions from other files:
* `New.Data.descentPair`: the pair of W_j, of rank r, and the definite space V_j, of rank r + t,
  with the character χ_j ξ = `New.Data.liftChar` of weight −κ_j and the places
  `New.Data.levelPlaces`.
* `New.Data.principalForms`: the forms of parameter λ^Y (twice it is `New.Data.paramW`) and level
  `J_M`, which is principal at the chosen places and maximal elsewhere.

## Relation to the literature

For every tame twist, the theta lift from U(W_j) to a definite unitary group of much larger rank is
injective, and its Gram form is a non-zero twist-free constant times an explicit count at the level
and the twist's conductor times a sum of Hecke operators. The Rallis inner product in the convergent
range, with small-support data giving injectivity at a level, is known in the literature. Related
work: J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic quotients, 1992;
Cossutta–Marshall, Theta lifting and cohomology growth in p-adic towers, arXiv 1106.2765, 2011;
Rallis, Injectivity properties of liftings associated to Weil representations, 1984; Rallis,
L-functions and the oscillator representation, 1987.
-/

noncomputable section

namespace New

/-!
## The theta lift of a descent pair as an equivariant map of forms

* `New.DescentPair.normalizedDescent_mul_eq_normalizedDescent_formAction`: the descent θ turns the
  action `New.DescentPair.formAction` into right translation by the stabiliser of the standard
  lattice.
* `New.DescentPair.thetaLift`, `New.Data.singleLift`: the lifts, with their equivariance.
-/

/-!
## Formulas for lift and descent, and the block datum

`M` is the family `chosenPlace` of chosen places and `Q` the family `twistPlace` of the places of
the twist.

* `New.DescentPair.blockFn`: the block datum as a function modulo `π_M Q`.
* `New.DescentPair.blockDatum_eq_vacuumDatum`: `New.DescentPair.blockDatum` is the vacuum datum of
  `New.DescentPair.blockFn`.
* `New.DescentPair.isSharpFn_blockFn`, `New.DescentPair.gramFactor_div_card`: the block datum is
  sharp, and the index of the level on `V` times its mass `New.DescentPair.blockMass` is `c_Q` times
  a factor of the chosen places.
-/

/-!
## The lift from W_j, adjoint to the descent

`Θ_{j,ξ}` with `ξ = ϑ`, or `Θ_j` for short, is the lift `D.singleLift ϑ j`, and
`J_M = levelOf D.chosenPlace ⊥` is the level of the forms `D.principalForms`.
-/

section AdjointLift

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Space _root_.GRHReadable.New.DescentPair _root_.GRHReadable.New.LevelPlaces _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.Function _root_.Function _root_.Sum _root_.GRHReadable.New.AutChar

attribute [local instance low] Fintype.ofFinite

namespace Data

variable {P : Parameters} (D : Data P)

section FixedTwist

variable (ϑ : D.TameChar)

/-- The matrix coefficient `⟨x, R y⟩` of `R = D.rallisOperator ϑ j V` is the sum of the terms
`mc(γ) ⟨x, γ y⟩` (`New.SiegelWeil.cosetTerm`). -/
lemma hasSum_inner_rallisOperator {s : D.RowIndex → ℤˣ} (j : ℕ) (V : Space D.E D.RowIndex s)
    (x y : D.principalForms V) :
    HasSum (cosetTerm (card (D.Y 1)) (D.descentPair ϑ j).charV
      (D.twistModulus ϑ 1).places.conjClosureᶜ x.val y.val)
      (inner ℂ x (D.rallisOperator ϑ j V y)) :=
  D.hasSum_cosetTerm_of_eq_liftSeries ϑ x (D.coe_rallisOperator_apply ϑ j V y)

end FixedTwist

end Data

end AdjointLift

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.EdgePairEvaluation
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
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
# Finite zero terms and the evaluation of pairs of edges in the tower of spaces `Y_k`

For a splitting `D` of a hermitian space `V`, the zero term `D.zeroTerm` along its isotropic frame
is split into a real and a finite part, `New.Seesaw.zeroTermFin D`. For spaces presented by
`New.Grading` as a definite part plus a string of basis vectors, the part of grade zero gives
splittings. On `V⁻ ⊕ V''` this leads to a splitting down to `Hom (X', X⁻ ⊕ X'')` and an evaluation
of finite data, and both are equivariant for `New.Seesaw.tripleWeil`. This evaluation is then
applied to the tower `New.Data.spaceY k`, `k ≤ m = 2 ϱ + 2`, two lifts at a time; here `m` and `ϱ`
are the natural numbers `New.Data.m` and `New.Data.ϱ`.

## Main definitions and results

Throughout, a *string* of a grading is the block of basis vectors outside the definite part, and
`DoubleLiftData` records two successive steps `Y → Y' → Y''` where the first step makes the string
one shorter and the second, unless the string is already empty, makes it shorter by one.

* `New.Seesaw.zeroTermFin`: the finite part of the zero term. It obeys the law of the zero term for
  finite points of the parabolic subgroup (`New.Seesaw.zeroTermFin_omega`) and is not zero at the
  vacuum (`New.Seesaw.zeroTermFin_vacElem_ne_zero`).
* `New.Seesaw.GradeZeroPart`, `New.Seesaw.GradeZeroPart.splitting`: the part of grade zero, and the
  splitting it gives.
* `New.Seesaw.DoubleLiftData`: the part of grade zero of `V⁻ ⊕ V''` is `X⁻ ⊕ X''` plus hyperbolic
  planes. `New.Seesaw.middleDoubleLift` (one plane) and `New.Seesaw.lastDoubleLift` (none) are the
  two instances.
* `New.Seesaw.DoubleLiftData.splitting`, `New.Seesaw.DoubleLiftData.finEval`: the splitting down to
  `Hom (X', X⁻ ⊕ X'')` and the evaluation of finite data.
  `New.Seesaw.DoubleLiftData.zeroTerm_splitting_tripleWeil` and
  `New.Seesaw.DoubleLiftData.finEval_arrowProduct_equivariant` show that both are equivariant.
* `New.Data.doubleLiftEvalY`: the evaluation of the pair `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, by
  `New.Seesaw.middleDoubleLift` for `i < ϱ` and `New.Seesaw.lastDoubleLift` for `i = ϱ`.
* `New.Data.translatedPointDatumY`, `New.Data.evaluatedDatum`: the data `New.Data.pointDatumY` moved
  by finite adelic points of the unitary groups, and their evaluation.

Notions from other files:
* `New.Space E n s`: a hermitian space with a point, given by a matrix `J` over `E` and `x` in
  `GL_n(𝔸)` with `xᴴ J x` equal to `diag s` at the infinite places and `1` at the finite places.
  `𝒮 V` is its space of data, with the Weil operators `V.ω g` and the Heisenberg operators `V.ϱ y`.
* `New.Space.Splitting`: dual isotropic frames `l`, `k` with columns indexed by `p` and an isometry
  `i : V₀ → V` onto their orthogonal complement.
* `New.Space.Splitting.zeroTerm`: the bounded map `𝒮 V → 𝒮 V₀` that sends `f` to the function whose
  value at `y` is the mean of `f (i y + k b)` over `b` in `𝔸 ^ p` modulo `E ^ p`.
* `New.Space.finHeisenbergOp`: the Heisenberg operator of a finite adelic vector `x` on `𝒮 V`; it
  translates by `α x`, with `α` the finite idele of `New.WeilData`.
* `New.Data.spaceY`: the hermitian space `Y_k` with its adelic frame, chosen as in
  `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See `Lib.Weil.MixedModel.ZeroTerm` for
sources.
-/

noncomputable section

namespace New.Seesaw

/-!
## The finite part of the zero term and the support of its translates

* `New.Seesaw.zeroTermFin_mem_finitePart`, `New.Seesaw.exists_zeroTerm_rho_integrated_eq`:
  `zeroTermFin D` preserves the finite parts and computes `D.zeroTerm` on pure tensors.
* `New.Seesaw.exists_zeroTermFin_finHeisenbergOp_add`: its values on the finite translates of the
  vacuum.
* `New.Seesaw.mem_zeroTermLattice_iff_selfDualAddChar`,
  `New.Seesaw.exists_zeroTermFin_vacElem_eq_sum`: the lattice `New.Seesaw.zeroTermLattice D` is
  unimodular, and the value at the vacuum is a multiple of a sum of translates of the vacuum by
  vectors of this lattice.

`V.integrated v f` is the tensor of a real Fock vector `v` with `f`, `V.finHeisenbergOp x` the
Heisenberg operator of a finite adelic vector `x`, `V.finitePart` the span of the
`V.finHeisenbergOp x`-translates of the vacuum, and `New.stdLattice` the standard lattice `Ô ^ n`.
-/

section FiniteZeroTerm

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.stdLattice _root_.GRHReadable.New.Fock

variable {E n n₀ p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n₀]
  [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : Space E n s}
  {V₀ : Space E n₀ s₀} [WeilData E]

attribute [local simp] _root_.GRHReadable.New.Seesaw.zeroTermFin
/-- The lattice `L'` of `V₀ = I^⊥ / I`: the image of `L ∩ I^⊥`, where `L` is the standard lattice
of `V` and `I` is spanned by the columns of `k = D.isotropicBasisFin`. A vector of `I^⊥` is written
`i w + k b` with `i = D.iFin`, and `w` is its class. -/
noncomputable def zeroTermLattice (D : V.Splitting V₀ p) : AddSubgroup (n₀ → 𝔸f E) where
  carrier := {w : n₀ → 𝔸f E |
    ∃ b : p → 𝔸f E, D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b ∈ stdLattice E n}
  add_mem' := fun ⟨b, hb⟩ ⟨b', hb'⟩ ↦
    ⟨b + b', by simpa [mulVec_add, add_add_add_comm] using add_mem hb hb'⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨b, hb⟩ ↦ ⟨-b, by simpa [mulVec_neg, add_comm] using neg_mem hb⟩

section

omit [WeilData E]

attribute [local simp] _root_.GRHReadable.New.Seesaw.zeroTermFin
/-- With `g = 1`, `t = 1` and no component `a` along the dual frame `l`, `D.finFrameVector` is
`D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b`, the finite vector `i w + k b`. -/
lemma finFrameVector_zero (D : V.Splitting V₀ p) (w : n₀ → 𝔸f E) (b : p → 𝔸f E) :
    D.finFrameVector 1 1 0 w b = D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b := by
  simp [finFrameVector, frameAt, fromCols_map, iFin, isotropicBasisFin, add_comm]

/-- For the vector `D.finFrameVector 1 1 a w b = l a + i w + k b`, the coordinates `a` along the
dual frame `l` and `w` along `V₀` are its products with the columns of `k = D.isotropicBasisFin` and
of `i = D.iFin`. -/
lemma conjTranspose_isotropicBasisFin_iFin_mulVec_finFrameVector (D : V.Splitting V₀ p)
    (a b : p → 𝔸f E) (w : n₀ → 𝔸f E) :
    D.isotropicBasisFinᴴ *ᵥ D.finFrameVector 1 1 a w b = a ∧
      D.iFinᴴ *ᵥ D.finFrameVector 1 1 a w b = w := by
  have h_coord : ((D.frameAt 1 1).map snd)ᴴ *ᵥ D.finFrameVector 1 1 a w b = b ⊕ᵥ a ⊕ᵥ w :=
    D.adjoint_mulVec_finFrameVector 1 1 a w b
  generalize D.finFrameVector 1 1 a w b = z at h_coord ⊢
  obtain ⟨⟨-, h_dual⟩, h_class⟩ :
      ((D.lAdelic.map snd)ᴴ *ᵥ z = b ∧ D.isotropicBasisFinᴴ *ᵥ z = a) ∧ D.iFinᴴ *ᵥ z = w := by
    simpa [frameAt, fromCols_map, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Sum.elim_eq_iff] using h_coord
  exact ⟨h_dual, h_class⟩

/-- A finite adelic vector orthogonal to the columns of the isotropic frame
`k = D.isotropicBasisFin` has the form `i w + k b`, where `i = D.iFin` is the embedding of `V₀`. -/
lemma exists_eq_iFin_add_isotropicBasisFin_of_mulVec_eq_zero (D : V.Splitting V₀ p)
    {z : n → 𝔸f E} (hz : D.isotropicBasisFinᴴ *ᵥ z = 0) :
    ∃ (w : n₀ → 𝔸f E) (b : p → 𝔸f E), z = D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b := by
  obtain ⟨a, w, b, rfl⟩ := D.exists_eq_finFrameVector 1 1 z
  obtain ⟨h_dual, -⟩ : D.isotropicBasisFinᴴ *ᵥ D.finFrameVector 1 1 a w b = a ∧
      D.iFinᴴ *ᵥ D.finFrameVector 1 1 a w b = w :=
        conjTranspose_isotropicBasisFin_iFin_mulVec_finFrameVector D a b w
  obtain rfl : a = 0 := h_dual.symm.trans hz
  exact ⟨w, b, finFrameVector_zero D w b⟩

end

/-- The finite zero term of the vacuum translated by `y` is `0` unless `y = i w + k b + l` with `l`
in the standard lattice, where `i = D.iFin` embeds `V₀` and `k = D.isotropicBasisFin` is the
isotropic frame. -/
lemma exists_eq_add_of_zeroTermFin_ne_zero (D : V.Splitting V₀ p) {y : n → 𝔸f E}
    (h_ne : zeroTermFin D (V.finHeisenbergOp y V.vacElem) ≠ 0) :
    ∃ l ∈ stdLattice E n, ∃ (w : n₀ → 𝔸f E) (b : p → 𝔸f E),
      y = D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l := by
  obtain ⟨l, hl, h_perp⟩ : ∃ l ∈ stdLattice E n, D.isotropicBasisFinᴴ *ᵥ (y - l) = 0 := by
    simpa using exists_sub_orthogonal_of_zeroTermFin_ne_zero D 1 1 h_ne (by simp)
      fun x hx ↦ by rw [one_mulVec, finHeisenbergOp_vacElem hx]
  obtain ⟨w, b, h_sub⟩ := exists_eq_iFin_add_isotropicBasisFin_of_mulVec_eq_zero D h_perp
  exact ⟨l, hl, w, b, by rw [← h_sub, sub_add_cancel]⟩

/-- For `y = i w + k b + l` with `l` in the standard lattice, `i = D.iFin` and
`k = D.isotropicBasisFin`, the finite zero term of the vacuum translated by `y` is a root of unity
times the translate by `w` of the finite zero term of the vacuum. -/
lemma exists_zeroTermFin_finHeisenbergOp_add (D : V.Splitting V₀ p) (w : n₀ → 𝔸f E)
    (b : p → 𝔸f E) {l : n → 𝔸f E} (hl : l ∈ stdLattice E n) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      zeroTermFin D (V.finHeisenbergOp (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l) V.vacElem) =
        ζ • V₀.finHeisenbergOp w (zeroTermFin D V.vacElem) := by
  obtain ⟨ζ, hζ, h_shift⟩ : ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      V.finHeisenbergOp (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l) V.vacElem =
        ζ • V.finHeisenbergOp (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l + -l) V.vacElem :=
    exists_finHeisenbergOp_add_vacElem V _ (neg_mem hl)
  refine ⟨ζ, hζ, ?_⟩
  rw [h_shift, add_neg_cancel_right, map_smul,
    zeroTermFin_finHeisenbergOp_finFrameVector D b (finFrameVector_zero D w b).symm]

/-- For a splitting `D` of `V` over `V₀`, the translations by vectors of the lattice
`zeroTermLattice D` of `V₀` fix the value of the finite zero term `zeroTermFin D` at the vacuum. -/
lemma finHeisenbergOp_zeroTermFin_vacElem (D : V.Splitting V₀ p) {x : n₀ → 𝔸f E}
    (hx : x ∈ zeroTermLattice D) :
    V₀.finHeisenbergOp x (zeroTermFin D V.vacElem) = zeroTermFin D V.vacElem := by
  obtain ⟨b, hb⟩ := hx
  rw [← zeroTermFin_finHeisenbergOp_finFrameVector D b (finFrameVector_zero D x b).symm,
    finHeisenbergOp_vacElem hb]

section

omit [WeilData E]

attribute [local simp] _root_.GRHReadable.New.Seesaw.zeroTermFin
/-- Let `i = D.iFin` be the embedding of `V₀` and `k = D.isotropicBasisFin` the isotropic frame. For
`B = i g + k c` with `g` unitary, the adjoint of `B` sends `i w + k b` to `g⁻¹ w`. -/
lemma conjTranspose_mulVec_iFin_add_isotropicBasisFin {D : V.Splitting V₀ p} {g : Gf E n₀}
  {c : Matrix p n₀ (𝔸f E)}
    {B : Matrix n n₀ (𝔸f E)} (hB_def : B = D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin
      * c)
    (w : n₀ → 𝔸f E) (b : p → 𝔸f E) :
    Bᴴ *ᵥ (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b) = (↑g⁻¹ : Matrix n₀ n₀ (𝔸f E)) *ᵥ w := by
  obtain ⟨h_perp, h_class⟩ : D.isotropicBasisFinᴴ *ᵥ D.finFrameVector 1 1 0 w b = 0 ∧
      D.iFinᴴ *ᵥ D.finFrameVector 1 1 0 w b = w :=
        conjTranspose_isotropicBasisFin_iFin_mulVec_finFrameVector D 0 b w
  rw [← finFrameVector_zero, hB_def, U.inv_val_eq_conjTranspose]
  simp [add_mulVec, ← mulVec_mulVec, h_perp, h_class]

end

end FiniteZeroTerm

/-!
## Grade zero parts and equivariant splittings of the seesaw

Three hermitian spaces `V, V', V''` are each presented (`New.Grading`) as a definite part `X`, `X'`,
`X₀` plus a string of basis vectors. They are graded by `New.Grading.gradeOf`, which is zero on the
definite part. The three unitary groups act on data on `Hom (V', V⁻ ⊕ V'')` by
`New.Seesaw.tripleWeil`. For a splitting `D` of a space (`New.Space.Splitting`), `D.zeroTerm` is the
constant term along its isotropic frame, and `New.Seesaw.zeroTermFin D` is its finite part.
-/

end New.Seesaw

/-! ## Gradings of the Y_k and evaluation of consecutive pairs of edges -/

namespace New.Data

open _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.WeilData _root_.NeZero

variable {P : Parameters} {D : Data P}

/-- For finite adelic points `y k` of the unitary groups, the datum `New.Data.pointDatumY ϑ k` on
Hom(Y_k, Y_{k+1}) moved by `(y k, y (k + 1))` under the finite Weil representation
`New.Seesaw.liftWeilFin` with the character `D.chainChar ϑ (k + 1)` of lift `k + 1`. -/
def translatedPointDatumY (ϑ : D.TameChar) (y : ∀ _ : ℕ, _) (k : ℕ) :=
  liftWeilFin (D.chainChar ϑ (k + 1)) (y k, y (k + 1)) (pointDatumY ϑ k)

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.LevelIdeles
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Valuations of the chosen ideles, and lattices and levels at the chosen places

Facts at the finite places about the chosen data `D : New.Data P` and a tame character `ϑ`. The
notions used:
* `New.Data.piM` is the integer `π̄₀ π̄₁` of `E`, whose product with its conjugate is `M = p₀ p₁`
  (`New.Data.M`). The chosen places are the prime divisors of `π̄₀ π̄₁`.
* `New.Data.chosenIdele` is a finite idele that generates the ideal `(π̄₀ π̄₁)` and is `1` away from
  the chosen places.
* `New.Data.ideleA` is the idele `a = α / star chosenIdele`, with `α` the idele of the Weil data.
* `New.Data.gradingY k` presents the hermitian space `Y_k = New.Data.spaceY k` as an orthonormal
  part plus a string of `2 ϱ + 1 - k` vectors.
* `New.levelOf w H` is the group of integral elements of the finite adelic unitary group whose
  reductions at the places `w i` form an element of `H`.

## Main definitions and results

* `New.Data.v_chosenIdele`: `New.Data.chosenIdele` has the valuations of `π̄₀ π̄₁` at every finite
  place.
* `New.Data.v_gradingY_genericConst_eq_ideleA_mul_star`: the constant of the grading
  `New.Data.gradingY` has the valuations of `a ā`.
* `New.Data.spansLattice_gradingY`: the graded space `Y_k` carries the lattice with basis
  `New.gradedLatticeBasis`.
* `New.Data.chosenLevel_inf_trivialOn_le`: elements of principal level `π̄₀ π̄₁` that are `1` at the
  places `ϑ.Q` lie in the trivial level at the places `New.Data.levelPlaces`.

## Relation to the literature

These are auxiliary facts about the data `New.Data`; no external source is cited.
-/

namespace New.Data

open _root_.GRHReadable.New.Rows _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.WeilData _root_.Valued _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.Gf _root_.GRHReadable.New.stdLevel
open scoped _root_.NumberField

variable {P : Parameters} (D : Data P)

/-- At each finite place `w` of `E`, the finite idele `D.chosenIdele` has the same valuation `v` as
`D.piM`, an integer of `K` of norm `p₀ p₁` viewed in `E`, whose ideal the idele generates. -/
lemma v_chosenIdele (w : FinPlace D.E) :
    v (D.chosenIdele.val w) = v ((algebraMap (𝓞 D.E) (Ô D.E) D.piM).val w) :=
  calc v (D.chosenIdele.val w) = .exp (-multiplicity w.asIdeal (span {D.piM})) :=
        D.valued_chosenIdele w
    _ = w.intValuation D.piM := (w.intValuation_eq_exp_neg_multiplicity D.piM_ne_zero).symm
    _ = v (algebraMap D.E (LocField w) D.piM) := (v_algebraMap_eq_intValuation D.piM).symm
    _ = v ((algebraMap (𝓞 D.E) (Ô D.E) D.piM).val w) := rfl

/-- Let `D` be admissible data, with field `E = D.E` and level `M = D.M = p₀ p₁`, a natural number.
At each finite place `w` of `E`, with `v` the valuation of the completion of `E` at `w`, the norm
`α ᾱ` of the finite idele `α = WeilData.α` in the Weil data of `E` has the valuation of `a ā M`.
Here `a = D.ideleA = α / star D.chosenIdele`, and `D.chosenIdele` generates an ideal whose product
with its conjugate is `(M)`. -/
lemma v_alpha_mul_star_eq_ideleA_norm_mul_M (w : FinPlace D.E) :
    v (((WeilData.α (E := D.E)).val * star (WeilData.α (E := D.E)).val) w) =
      v ((D.ideleA.val * star D.ideleA.val) w) * w.valuation D.E (D.M : D.E) := by
  have h_α : D.ideleA.val * (star D.chosenIdele).val = (WeilData.α (E := D.E)).val := by
    rw [← Units.val_mul, ideleA, div_mul_cancel]
  have h_piM_mul_star : ((D.piM * star D.piM : 𝓞 D.E) : D.E) = D.M := by
    rw [D.piM_mul_star]
    rfl
  -- `D.chosenIdele` has the valuations of `D.piM`, whose norm is `M`.
  have h_norm : v ((D.chosenIdele * star D.chosenIdele.val) w) =
      w.valuation D.E (D.M : D.E) := by
    simp [← h_piM_mul_star, v_chosenIdele]
  rw [← h_α, ← h_norm]
  simp [mul_assoc, mul_comm, mul_left_comm]

/-- Let `D` be admissible data, with field `E = P.E D.towerExp`, level `M = D.M = p₀ p₁` and
`D.m = 2 ϱ + 2` lifts (`ϱ = D.ϱ`), and let `k ≤ 2 ϱ + 1`, that is `k < D.m`. The grading
`D.gradingY k` presents the hermitian space `Y_k = D.spaceY k` over `E` as an orthonormal part plus
a string of `2 ϱ + 1 - k` vectors with antidiagonal Gram matrix, and carries the constant
`genericConst = -(j M δ_E)⁻¹` of `E`. At each finite place `w` of `E`, with `v` the valuation of
the completion at `w`, this constant has the valuation of `a ā`.
Here `j` and `α` are the purely imaginary element and the finite idele of the Weil data of `E`,
`δ_E = P.deltaE D.towerExp` generates the different of `E`, and
`a = D.ideleA = α / star D.chosenIdele`. -/
lemma v_gradingY_genericConst_eq_ideleA_mul_star {k : ℕ} {hk : k ≤ 2 * D.ϱ + 1} (w : FinPlace D.E) :
    v (((D.gradingY k hk).genericConst.val : 𝔸f D.E) w) =
      v ((D.ideleA.val * star D.ideleA.val) w) := by
  let j : D.E := WeilData.j
  let α : (𝔸f D.E)ˣ := WeilData.α
  -- The order of `j α ᾱ` is minus the order of the different, which `δ_E` generates, so
  -- `j α ᾱ δ_E` is a unit at `w`. As `α ᾱ` has the valuation of `a ā M`, so is `j M δ_E a ā`.
  have h_deltaE : w.valuation D.E (P.deltaE D.towerExp) =
      .exp (-multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E))) := by
    rw [w.valuation_of_algebraMap, differentIdeal_eq_span_deltaE,
      w.intValuation_eq_exp_neg_multiplicity
        (ne_zero_of_differentIdeal_eq_span differentIdeal_eq_span_deltaE)]
  have h_unit : v ((algebraMap D.E (𝔸f D.E) j * α.val * star α.val : 𝔸f D.E) w) *
      w.valuation D.E (P.deltaE D.towerExp) = 1 := by
    refine (congrArg₂ HMul.hMul (v_weilData_j_mul_alpha_mul_star w) h_deltaE).trans ?_
    rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have h_genericConst : v (((D.gradingY k hk).genericConst.val : 𝔸f D.E) w) =
      (w.valuation D.E j * (w.valuation D.E (D.M : D.E) * w.valuation D.E
        (P.deltaE D.towerExp)))⁻¹ := by
    change v (algebraMap D.E (LocField w) (-(j * (D.M * P.deltaE D.towerExp) : D.E)⁻¹)) = _
    rw [v_algebraMap_eq_valuation, Valuation.map_neg, map_inv₀, map_mul, map_mul]
  refine h_genericConst.trans (inv_eq_of_mul_eq_one_right ?_)
  calc w.valuation D.E j * (w.valuation D.E (D.M : D.E) * w.valuation D.E (P.deltaE D.towerExp)) *
        v ((D.ideleA.val * star D.ideleA.val) w)
    _ = w.valuation D.E j * v ((α.val * star α.val : 𝔸f D.E) w) *
        w.valuation D.E (P.deltaE D.towerExp) := by
        rw [D.v_alpha_mul_star_eq_ideleA_norm_mul_M]
        ac_rfl
    _ = 1 := by simpa [v_algebraMap_eq_valuation, mul_assoc] using h_unit

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.AuxiliaryForms.SpanningForms
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Denominators and sizes on the last path, and the auxiliary forms

Let `Ξ = New.Data.lastPathPeriod Ψ y` be the sum attached to the last path. Its denominators are
small at the primes that do not divide `Nm Q` and, for the trivial twist, its conjugates are small.
Going back through the turns to the first path, and reading the values of a form from its pairings
with delta forms, we get integrality and size for the chain of lifts from `Y₀` to `Y_m` on the
restrictions of short forms. Throughout, `ϑ` is an `m`-fold twist, `Q` is its finite set of places,
`ϑ.normQ` is `Nm Q`, and sizes are measured by the parameters `x = D.x` and `b = D.b`. The
modulus `𝔪 = gridModulus ϑ` of the twist is the product of the chosen places to the power
`D.natB` (the number `b` as a natural number), times `Q`. The other numbers of the data that occur
are the level `D.M`, the order `D.q₁` of the root of unity that generates `E` over
`K = ℚ(√-P.d)`, the prime `P.d`, the ranks `D.n j` and the parameter `D.r`; at most
`D.natB * D.r ^ 4` boxes occur in each diagram of a weight on the last path.

## Main definitions and results

* `New.Data.exists_mul_lastPathPeriod_mem_embValRing`, `New.Data.norm_lastPathPeriod_le`:
  denominators and conjugates of `Ξ`.
* `New.Data.exists_integral_lowerChainUpTo_eq_lastPathPeriod`: the index of the level times the
  pairing with the chain of lifts of a restriction is a constant multiple of `Ξ` divided by the
  constants of the turns.
* `New.Data.exists_dualPairing_eq_mul_lastPathPeriod`: the values of the chain of lifts, read by
  delta forms, with one constant for all twists, points and forms.
* `New.Data.exists_span_short_lifts_eq_top`: the space of forms on `Y₀` is spanned by forms with two
  properties: for every twist their scaled lifts are integral at the primes not dividing `Nm Q`, and
  for the trivial twist the conjugates of their lifts are small. The passage to target forms is
  `New.Data.exists_span_isAuxiliaryForm_eq_top`, in `New.Determinant.Twist.LongForms`.

Notions from other files:
* `New.Data.lastPathPeriod Ψ y`: the sum over the tuples of matrices `S` of `Ψ S` times the pairing
  of the lifts of the two forms `y` along the halves of the last path, integrated over the finite
  points of `Y^m_m`.
* `New.Data.gridLevelForms m`: the forms of level `J(𝔟)` on `Ỹ^m_0`, where the half `true` of the
  last path starts; `𝔟` is generated by `New.Data.gridLevelGen`.
* `New.Data.levelY ϑ m`: the level `J(𝔪₀)` on `Y_m`, where `𝔪₀` is the product of the chosen places
  and `Q`.
* `New.weylGauge κ e g v`: the largest `p`-adic absolute value of a coordinate of `g⁻¹ v`.
* `New.weylNormSq v`: the squared norm of `v` for the integral Gram matrix of the Weyl module.
* `New.Data.lowerChain ϑ`: the chain of lifts, that is the composite of the `m` theta lifts from
  `Y₀` to `Y_m`, with values in algebraic forms. `New.Data.lowerChainAtLevel ϑ` is the same map with
  values in the forms of the last level and its character; `levelY ϑ m` fixes these forms.
-/

noncomputable section

namespace New.Data

open _root_.Real _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Submodule _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.GRHReadable.New.Space _root_.GRHReadable.New.Rows _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function

variable {P : Parameters} (D : Data P)

/-! ### Denominators on the last path -/

/-! ### Sizes on the last path -/

/-! ### Going back through the turns -/

/-! ### Values of a form from its pairings -/

/-- The integer matrix of the invariant pairing of the dual weight on `Y_m`, that of the conjugate
forms, with the weight on `Y_m`. -/
def dualPairing : Matrix (WeylIndex (D.Y D.m) (D.lastPathColumns false))
    (WeylIndex (D.Y D.m) D.columnsY) ℤ :=
  (exists_isDualPairing_of_isHCParam D.isHCParam_paramY
    (D.isHCParam_lastPathColumns false zero_le)).choose

/-! ### Integrality and size of the values -/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Multiplicities.EqualMultiplicities
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.Representation end GRHReadable.Representation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Equality of multiplicities

The spaces `Y_0, W_1, …, W_m` share the group `G_fin`, the level and the parameter, and differ only
in their signs at the real places. Let `V`, `V'` be two hermitian spaces for whose signs the
parameter `New.Data.paramW` has gap `D.gap`. Then a spherical Hecke operator away from the level `M`
has the same trace on their good forms. The equality of traces is deduced from the comparison of
traces for a test function that is cuspidal at one split place (`New.trace_eq_of_isCuspidalAt`).

## Main definitions and results

* `New.Data.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm`: the sums of scalar multiples of
  the Rallis series on two spaces are the same multiples of matrix coefficients of one element of
  the Hecke algebra.
* `New.Data.trace_heckeOnGood_eq`, `New.Data.charpoly_heckeOnGood_eq`,
  `New.Data.det_heckeOnGood_eq`: equal traces, characteristic polynomials and determinants.
* `New.Data.rallisOnGood`, `New.Data.det_rallisOnGood_eq`: the Rallis series preserves the good
  forms and has the same determinant on the good forms of both spaces.
* `New.Data.finrank_goodForms_inf_eigenPart_eq`: each eigensystem has the same multiplicity.
* `New.Data.targetDim_eq_finrank_goodForms_spaceW`: the good forms on `Y_0` and on `W_j` have the
  same dimension.

Notions from other files:
* `New.Data.principalForms`: the forms fixed by the principal level `D.chosenLevel` at the chosen
  places above `M`.
* `New.Data.principalRep`: the action on them of `D.chosenGL = ∏ GL_r(𝔽_w)`, over the chosen places
  w.
* `New.Data.goodForms`: the image of the idempotent `D.e₀` on these forms.
* `New.Data.heckeAlgebra`, `New.Data.eigenPart`: the spherical Hecke operators away from `M`, and
  the part with a given eigensystem.
* `New.HCParam.HasGap`: entries of the parameter with different signs are at least `h` apart.

## Relation to the literature

The equality of traces is the analogue of the Jacquet–Langlands correspondence for a quaternion
algebra that is ramified exactly at the real places. Related work: Harris–Labesse, Conditional base
change for unitary groups, 2004; Labesse, Changement de base CM et séries discrètes, 2011.
-/

namespace New

namespace Data

open _root_.Module _root_.Submodule _root_.LinearMap _root_.GRHReadable.New.Gf _root_.MonoidAlgebra _root_.GRHReadable.Representation _root_.Representation

variable {P : Parameters} (D : Data P) {s s' : D.RowIndex → ℤˣ}

/-- Let `γ` be a finite point of the unitary group whose component is `1` at each place
`D.chosenPlace x`. There is a spherical Hecke operator `p` away from these places with
`⟪z, p y⟫ = ⟪z, γ y⟫` for every space `W` and all forms `z`, `y` on `W` of principal level. -/
lemma exists_heckeAlgebra_inner_eq_inner_translate {γ : Gf D.E D.RowIndex}
    (hγ : γ ∈ D.offLevelGroup) :
    ∃ p : D.heckeAlgebra, ∀ {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s)
      (z y : D.principalForms W),
      inner ℂ z (p.val W y) = inner ℂ z.val (W.formRep (typeKernel D.paramW s) γ y) := by
  -- The operator is the mean of the translations by `k γ` over the cosets `k H` in
  -- `K = K₀ ∩ G^M`. The group `H = K ∩ γ K γ⁻¹` is open in the compact group `K`.
  let g : D.offLevelGroup := ⟨γ, hγ⟩
  let K : Subgroup D.offLevelGroup := (stdLevel D.E D.RowIndex).subgroupOf D.offLevelGroup
  let H : Subgroup K := (K.comap (MulAut.conj g⁻¹).toMonoidHom).subgroupOf K
  have h_closed : IsClosed (D.offLevelGroup : Set (Gf D.E D.RowIndex)) := by
    have h_eq : (D.offLevelGroup : Set (Gf D.E D.RowIndex)) =
        ⋂ w ∈ Set.range D.chosenPlace, {k | k.atPlace w = 1} := Set.ext fun k ↦ by
          simp [mem_trivialOn]
    rw [h_eq]
    exact isClosed_biInter fun w _ ↦ isClosed_eq (continuous_atPlace w) continuous_const
  have h_compact : IsCompact (K : Set D.offLevelGroup) :=
    h_closed.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_stdLevel
  have h_open : IsOpen (K.comap (MulAut.conj g⁻¹).toMonoidHom : Set D.offLevelGroup) :=
    (IsTopologicalGroup.continuous_conj g⁻¹).isOpen_preimage _
      (isOpen_stdLevel.preimage continuous_subtype_val)
  have h_fin := H.fintypeOfIndexNeZero (h_compact.relIndex_ne_zero h_open)
  let a : ℂ[D.offLevelGroup] := ∑ q : K ⧸ H, .single (q.out * g) 1
  have h_act {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ D.offLevelGroup M)
      (y : M) : ρ.asAlgebraHom a y = ∑ q : K ⧸ H, ρ (q.out * g) y := by
    simp [a]
  -- As `k γ y` depends only on the coset `k H`, left translation by `K` permutes the terms.
  have ha : a ∈ D.sphericalAlgebra := by
    refine D.mem_sphericalAlgebra_of_mem_universalLevelAlgebra (mem_universalLevelAlgebra.2
      fun M _ _ ρ ↦ mem_levelAlgebra.2 fun y hy ↦ ?_)
    have h_inv (k h : K) (hh : h ∈ H) : ρ ((k * h).val * g) y = ρ (k.val * g) y := by
      have h_mem : g⁻¹ * h * g ∈ K := by simpa [H, Subgroup.mem_subgroupOf] using hh
      have h_fix : ρ (g⁻¹ * h * g) y = y := by simpa using mem_levelSpace.1 hy ⟨g⁻¹ * h * g, h_mem⟩
      have h_mul : (k * h).val * g = k.val * g * (g⁻¹ * h * g) := by simp [mul_assoc]
      rw [h_mul, map_mul, End.mul_apply, h_fix]
    rw [h_act]
    simpa using sum_mul_out H (fun k : K ↦ ρ (k * g) y) h_inv
  -- The operator `p` acts as `a` on the forms of every space.
  obtain ⟨p, hp⟩ := D.exists_heckeAlgebra_eq_asAlgebraHom ha
  refine ⟨(h_fin.card : ℂ)⁻¹ • p, fun {s} W z y ↦ ?_⟩
  -- All terms have the same inner product with `z`, as `K` acts unitarily and fixes `z`.
  set π := W.formRep (typeKernel D.paramW s)
  have h_term (k : K) (u : W.Form (typeKernel D.paramW s)) :
      inner ℂ z.val (π k.val u) = inner ℂ z.val u := by
    have h_fix : π k.val z.val = z.val := mem_levelSpace_iff_forall_apply_eq.1 z.prop _
      (inf_trivialOn_le_levelOf ⟨k.prop, k.val.prop⟩)
    rw [← W.inner_formRep k.val z.val u, h_fix]
  have h_sum : inner ℂ z (p.val W y) = h_fin.card * inner ℂ z.val (π γ y) := by
    rw [coe_inner, hp, asAlgebraHom_mapDomain, h_act, inner_sum]
    simp [π, g, h_term]
  exact (inner_smul_right z (p.val W y) _).trans <| by simp [h_sum, Fintype.card_ne_zero]

/-- A term `D.rallisTerm ϑ j W z y i` of Rallis' inner product formula is a vacuum coefficient of
the Weil representation times `⟪z, γ y⟫`, for a representative `γ` of `i`, over the number of
matrices modulo the modulus of the twist. It is a matrix coefficient `⟪z, p y⟫` of a spherical Hecke
operator `p` away from the level `D.M`, the same for all spaces `W`. -/
lemma exists_rallisTerm_eq_inner (ϑ : D.TameChar) (j : ℕ)
    (i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ) :
    ∃ p : D.heckeAlgebra, ∀ {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s)
      (z y : D.principalForms W), D.rallisTerm ϑ j W z y i = inner ℂ z (p.val W y) := by
  -- The term is a scalar times a matrix coefficient of a representative `γ`, which is supported
  -- away from the places of the modulus, so trivial above `M`.
  let γ : Gf D.E D.RowIndex := SiegelWeil.cosetRep i
  have h_off : γ ∈ D.offLevelGroup := mem_trivialOn.2 fun w ⟨x, hx⟩ ↦ by
    have hw : w ∈ (D.twistModulus ϑ 1).places := (Rows.places_levelModulus ..).ge ⟨.inl x, hx⟩
    simp [γ, mem_supportedOn.1 (SiegelWeil.cosetRep i).prop, hw]
  obtain ⟨p, hp⟩ := D.exists_heckeAlgebra_inner_eq_inner_translate h_off
  let coeff : ℂ := SiegelWeil.vacuumCoeff (Fintype.card (D.Y 1)) (D.descentPair ϑ j).charV γ /
    Fintype.card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing)
  refine ⟨coeff • p, fun {s} W z y ↦ ?_⟩
  calc D.rallisTerm ϑ j W z y i
      = coeff * inner ℂ z.val (W.formRep (typeKernel D.paramW s) γ y) := by
        rw [rallisTerm, SiegelWeil.cosetTerm, mul_div_right_comm]
    _ = inner ℂ z (coeff • p.val W y) := by rw [← hp, inner_smul_right]

variable (V : Space D.E D.RowIndex s) (V' : Space D.E D.RowIndex s')

/-- Let the doubled parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`: at each
infinite place its entries are distinct and have the parity of `card D.RowIndex - 1`, and entries
with different signs are at least `2 * D.gap` apart. Let `D.rallisTerm ϑ j` be the terms of Rallis'
inner product formula for the tame character `ϑ` and the descent pair `D.descentPair ϑ j`. Suppose
that for all forms `z`, `y` of principal level the series of these terms times `a` sums to `B z y`
on `V`, and times `a'` sums to `B' z y` on `V'`. Then one spherical Hecke operator `p` gives
`B z y = a ⟪z, p y⟫` on `V` and `B' z y = a' ⟪z, p y⟫` on `V'`. -/
lemma exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm
    [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap]
    (ϑ : D.TameChar) (j : ℕ) {a a' : ℂ}
    {B : D.principalForms V → D.principalForms V → ℂ}
    {B' : D.principalForms V' → D.principalForms V' → ℂ}
    (hB : ∀ z y : D.principalForms V, HasSum
      (fun i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ ↦
        a * D.rallisTerm ϑ j V z y i) (B z y))
    (hB' : ∀ z y : D.principalForms V', HasSum
      (fun i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ ↦
        a' * D.rallisTerm ϑ j V' z y i) (B' z y)) :
    ∃ p : D.heckeAlgebra,
      (∀ z y : D.principalForms V, B z y = a * inner ℂ z (p.val V y)) ∧
      ∀ z y : D.principalForms V', B' z y = a' * inner ℂ z (p.val V' y) := by
  -- The pairs `(a ⟪z, p y⟫, a' ⟪z, p y⟫)` of functions of `z`, `y` with one `p` in `D.heckeAlgebra`
  -- make a finite-dimensional, hence closed, subspace `N`; it contains every pair of terms of the
  -- two series, so it contains the pair of sums.
  -- `matrixCoeff W` sends an operator `T` to its matrix coefficients `(z, y) ↦ ⟪z, T y⟫`.
  let matrixCoeff {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) :
      End ℂ (D.principalForms W) →ₗ[ℂ] D.principalForms W → D.principalForms W → ℂ :=
    .pi fun z ↦ .pi fun y ↦ innerₛₗ ℂ z ∘ₗ applyₗ y
  let ev {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) :
      D.heckeAlgebra →ₗ[ℂ] End ℂ (D.principalForms W) :=
    { toFun p := p.val W, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let pairs := range ((ev V).prod (ev V'))
  let N := pairs.map ((a • matrixCoeff V).prodMap (a' • matrixCoeff V'))
  -- Finiteness is given explicitly, as instance search for it is too slow on these types.
  have : Module.Finite ℂ (End ℂ (D.principalForms V)) := Module.Finite.linearMap ℂ ℂ _ _
  have : Module.Finite ℂ (End ℂ (D.principalForms V')) := Module.Finite.linearMap ℂ ℂ _ _
  have : Module.Finite ℂ pairs := FiniteDimensional.finiteDimensional_submodule pairs
  have : Module.Finite ℂ N := Module.Finite.map pairs _
  have h_term (i : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex
    (D.twistModulus ϑ 1).places.conjClosureᶜ) :
      (fun z y ↦ a * D.rallisTerm ϑ j V z y i, fun z y ↦ a' * D.rallisTerm ϑ j V' z y i) ∈ N := by
    obtain ⟨p, hp⟩ := D.exists_rallisTerm_eq_inner ϑ j i
    refine mem_map.2 ⟨(p.val V, p.val V'), mem_range.2 ⟨p, by simp [ev]⟩, ?_⟩
    ext <;> simp [matrixCoeff, hp]
  have h_sum : HasSum (fun i ↦ (fun z y ↦ a * D.rallisTerm ϑ j V z y i,
      fun z y ↦ a' * D.rallisTerm ϑ j V' z y i)) (B, B') :=
    (Pi.hasSum.2 fun z ↦ Pi.hasSum.2 (hB z)).prodMk (Pi.hasSum.2 fun z ↦ Pi.hasSum.2 (hB' z))
  have h_mem : (B, B') ∈ N := N.closed_of_finiteDimensional.mem_of_tendsto h_sum
    (.of_forall fun t ↦ sum_mem fun i _ ↦ h_term i)
  obtain ⟨T, h_hecke, h_image⟩ := h_mem
  obtain ⟨p, hp⟩ : ∃ p : D.heckeAlgebra, (ev V).prod (ev V') p = T := mem_range.1 h_hecke
  obtain ⟨hB_eq, hB'_eq⟩ :
      a • matrixCoeff V (p.val V) = B ∧ a' • matrixCoeff V' (p.val V') = B' := by
    rw [← hp] at h_image
    simpa [ev] using h_image
  refine ⟨p, fun z y ↦ ?_, fun z y ↦ ?_⟩
  · simp [← hB_eq, matrixCoeff]
  · simp [← hB'_eq, matrixCoeff]

/-- Let the parameter `D.paramW` have gap `D.gap` for the signs of `V` and of `V'`. One spherical
Hecke operator acts on the forms of principal level of both spaces as `D.rallisOperator ϑ j`, the
operator whose matrix coefficient `⟪z, R y⟫` is the series of Rallis' formula for the tame
character `ϑ` and the descent pair `D.descentPair ϑ j` without its normalisation: the sum over the
cosets `i` of `N` times `D.rallisTerm ϑ j V z y i`, where `N` is the number of matrices over the
residue ring of `D.twistModulus ϑ 1` with rows `D.Y 1` and columns `D.RowIndex`. -/
theorem exists_hecke_eq_rallisOperator [hs : ∀ v : D.Φ, (toHCParam s (D.paramW v)).HasGap D.gap]
    [hs' : ∀ v : D.Φ, (toHCParam s' (D.paramW v)).HasGap D.gap] (ϑ : D.TameChar) (j : ℕ) :
    ∃ p : D.heckeAlgebra,
      p.val V = D.rallisOperator ϑ j V ∧ p.val V' = D.rallisOperator ϑ j V' := by
  let N : ℂ := Fintype.card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing)
  -- The terms `rallisTerm` are those of the series divided by `N`.
  have h_sum {s : D.RowIndex → ℤˣ} (W : Space D.E D.RowIndex s) (z y : D.principalForms W) :
      HasSum (fun i ↦ N * D.rallisTerm ϑ j W z y i) (inner ℂ z (D.rallisOperator ϑ j W y)) :=
    (D.hasSum_inner_rallisOperator ϑ j W z y).congr_fun fun i ↦ mul_div_cancel₀ _ NeZero.out
  obtain ⟨p, hp, hp'⟩ := D.exists_heckeAlgebra_eq_mul_inner_of_hasSum_rallisTerm V V' ϑ j (h_sum V)
    (h_sum V')
  refine ⟨N • p, LinearMap.ext fun y ↦ ext_inner_left ℂ fun z ↦ ?_,
    LinearMap.ext fun y ↦ ext_inner_left ℂ fun z ↦ ?_⟩
  · exact (inner_smul_right z (p.val V y) N).trans (hp z y).symm
  · exact (inner_smul_right z (p.val V' y) N).trans (hp' z y).symm

end Data

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Objects.PoincareMap
attribute [-instance] _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Poincaré map

The Poincaré map `𝒫 = D.poincareAt g t : 𝒜(X₀) → 𝒜(Y₀)` sends a source form `φ` to the form that
represents the Bessel period of `φ` in the Petersson inner product.

Notions from other files:
* `V.Form e`: the automorphic forms of archimedean type `e` on the adelic unitary group
  `G E s = GInf E s × Gf E n` of `V`; `V.quotMeasure` integrates over the quotient by the rational
  points, and `HasLevel z J` says that `z` is right invariant under `J ⊆ Gf E n`.
* `D.SourceForm` is the space `𝒜(X₀)` of algebraic forms on the definite unitary group of `X₀`,
  with values in a Weyl module and of level `D.levelX 0`. `D.principalForms (D.spaceY 0)` is the
  space `𝒜(Y₀)` of forms on the group `G₀` of `Y₀` whose archimedean type is the discrete series of
  doubled parameter `D.paramW` and whose level is `J_M = D.chosenLevel`, the group of integral
  finite adelic points that reduce to `1` at every prime divisor of `D.piM`.
* `Y.besselGroup` is the adelic Bessel subgroup `R(𝔸)` of a grading `Y`, and `Y.besselMeasure`
  integrates over `[R] = R(F) \ R(𝔸)`. For `Y = D.gradingY 0` the group is written `R₀`.
* `Y.sourceFn t φ` is the function `𝒲_φ (u h) = ψ_U (u) · t (ρ (h_∞⁻¹) φ (h_f))` on `R(𝔸)`. Here
  `u` is unipotent, `h` lies in the unitary group of `X`, `ψ_U` is the generic character,
  `ρ = conjWeylRep` is the action on the values of `φ`, and `t` is a linear form on these values.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate
noncomputable section
namespace New

namespace Space
variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {e : GInf E s → ℂ}

/-- Let `y` be a form of level `K` and `z` any form. The integral against `y` of the sum of the
translates of `z` under representatives of `K / (J ∩ K)` is `[K : J ∩ K]` times the integral of
`z · y`, both over the quotient of `G` by its rational points. -/
lemma Form.integral_levelTrace_mul {J : Subgroup (Gf E n)} (K : Subgroup (Gf E n))
    [Fintype (K ⧸ J.subgroupOf K)] {e' : GInf E s → ℂ} (z : V.Form e) {y : V.Form e'}
    (hy : HasLevel y K) :
    ∫ x : G E s, z.levelTrace J K x * y x ∂V.quotMeasure =
      J.relIndex K * ∫ x : G E s, z x * y x ∂V.quotMeasure := by
  have h_aut : V.IsAutomorphic fun x ↦ z x * y x :=
    z.2.toIsAutomorphic.map₂ y.2.toIsAutomorphic (fun a b ↦ a * b) (by fun_prop)
  -- The integral is invariant under right translation, which fixes `y`.
  have h_term (k : K) : ∫ x, z (x * (1, (k : Gf E n))) * y x ∂V.quotMeasure =
      ∫ x, z x * y x ∂V.quotMeasure := by
    rw [← (integral_comp_mul_right (1, (k : Gf E n)) h_aut.rat_mul h_aut.continuous).1]
    simp only [hy k k.2]
  have h_int (k : K) : Integrable (fun x ↦ z (x * (1, (k : Gf E n))) * y x) V.quotMeasure :=
    (z.2.comp_mul_right k).memLp.integrable_mul y.2.memLp
  simp only [levelTrace_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun q _ ↦ h_int q.out]
  simp [h_term, Subgroup.relIndex, Subgroup.index]

end Space

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.NeighbourLattice
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Seesaw.PairIndex end GRHReadable.New.Seesaw.PairIndex
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The neighbour lattice of a pair of edges

Take definite spaces with bases indexed by `X ⊕ Unit`, `X'` and `X'' ⊕ Unit`, written `X`, `X'`,
`X''` for short, and let `e` and `e''` be the last basis vectors of the first and of the third. An
explicit unitary carries the standard lattice of `Hom (X', X⁻ ⊕ X'')` to `neighbourLattice`. Away
from `N` this lattice is the standard one with scaled rows. Above `N` it is a neighbour of the
standard lattice, and the translations `neighbourTranslation` represent it modulo its integral
points. The sums `neighbourCosetRep` of these and of scaled rows away from `N` represent the whole
lattice modulo its integral points.

Notions from other files:
* `𝔸f E` is the ring of finite adeles of the CM field `E` and `Ô E` its subring of integral adeles;
  `star` is complex conjugation and `idem S` is the adele that is `1` on `S` and `0` off it.
* `IsSplitLevel P N`: the places above the prime `N` are those in `P` and their conjugates, all
  split of degree one and unramified.
* `IsSplitSquarefree P N π`: the idele `π` is a uniformiser on `P` and a unit elsewhere,
  `N = π π̄`, and `P` does not meet its conjugate.
* `stdLattice E ι` consists of the vectors with integral entries, `integralBox ι S` of those whose
  entries are integral at the places of `S`; `S.conjClosure` is `S` with its conjugate places.
* `residueOverN y` is the adele `y / N` at `P`, for residues `y` modulo `N` at the places of `P`.
* `Gf E ι` is the group of unitary matrices over `𝔸f E` with rows and columns indexed by `ι`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

namespace New.Seesaw

noncomputable section

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.WeilData _root_.Kronecker _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Weil _root_.Valued _root_.GRHReadable.New.stdLattice

/-- The index of the last basis vector `e` of the first space. -/
abbrev PairIndex.lastSource {X X'' : Type} : PairIndex X X'' := Sum.inl (Sum.inr ())

/-- The index of the last basis vector `e''` of the second space. -/
abbrev PairIndex.lastTarget {X X'' : Type} : PairIndex X X'' := Sum.inr (Sum.inr ())

open _root_.GRHReadable.New.Seesaw.PairIndex

section Neighbour

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E]

/-- The gluing conditions on a vector `x` of `X⁻ ⊕ X''` and an adele `c`, which in the application
is the coefficient of an isotropic vector: `x` is integral except at `e` and `e''`, where it has
denominator at most `π̄`, and its entries there, divided by `π`, are congruent to `c` and `η̄ c`. -/
structure IsNeighbourVector (π : (𝔸f E)ˣ) (δ c : 𝔸f E) (x : PairIndex X X'' → 𝔸f E) : Prop where
  /-- The coefficient `c` is unchanged by `δ`. -/
  mul_coeff : δ * c = c
  /-- The entries other than those at `e` and `e''` are integral. -/
  mem_of_ne (i : PairIndex X X'') (h_source : i ≠ lastSource) (h_target : i ≠ lastTarget) :
    x i ∈ Ô E
  /-- All entries have denominator at most `π̄`. -/
  star_mul_mem (i : PairIndex X X'') : star (π : 𝔸f E) * x i ∈ Ô E
  /-- The entry at `e`, divided by `π`, differs from `c` by an integral adele. -/
  sub_source_mem : c - ↑π⁻¹ * x lastSource ∈ Ô E
  /-- The entry at `e''`, divided by `π`, differs from `η̄ c` by an integral adele, where `η` is the
  unit `normNegOne` of norm `-1`. -/
  sub_target_mem : star (normNegOne (E := E) : 𝔸f E) * c - ↑π⁻¹ * x lastTarget ∈ Ô E

/-- The factors `κ` by which the rows of the standard lattice are scaled at the places dividing
`β` and `β̄`: each is `1` or a fixed adele `δ` of norm one, and nothing happens above `N`. In the
application `β β̄` is the auxiliary level `M` and `δ` generates the ideal `(β / β̄)`. -/
structure IsScalingAtM (N : ℕ) (β : Ô E) (δ : 𝔸f E) (κ : PairIndex X X'' → 𝔸f E) : Prop where
  /-- `δ` has norm one. -/
  mul_star_self_eq_one : δ * star δ = 1
  /-- `δ` is `1` above `N`. -/
  apply_eq_one (w : FinPlace E) (hw : ↑N ∈ w.asIdeal) : δ w = 1
  /-- `β` is a unit above `N`. -/
  v_eq_one (w : FinPlace E) (hw : ↑N ∈ w.asIdeal) : v ((β : 𝔸f E) w) = 1
  /-- Each factor is `1` or `δ`. -/
  eq_one_or_eq (b : PairIndex X X'') : κ b = 1 ∨ κ b = δ
  /-- Each factor has denominator at most `β̄`. -/
  star_mul_mem (b : PairIndex X X'') : star (β : 𝔸f E) * κ b ∈ Ô E
  /-- The factors on `X⁻` have denominator at most `β`, those on `X''` at most `β̄`. -/
  selfOrConj_mul_mem (b : PairIndex X X'') : selfOrConj β b * κ b ∈ Ô E

variable [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']

variable (X X'') (P : Finset (FinPlace E)) (π : (𝔸f E)ˣ)

/-- The vector `ρ = e + η̄ j̄ e''`, where `j` is the idempotent of `P` and `η` the unit of norm
`-1`. It is `e` except at the places conjugate to `P`, where it is `e + η̄ e''`. It has norm one
when `P` is disjoint from its conjugate. -/
def neighbourAxis : PairIndex X X'' → 𝔸f E :=
  (0 ⊕ᵥ fun _ ↦ 1) ⊕ᵥ (0 ⊕ᵥ fun _ ↦ star ((normNegOne (E := E) : 𝔸f E) * idem P))

/-- The matrix `γ = 1 + A ρ ρ*`. When `P` is disjoint from its conjugate, so that `ρ` has norm one,
it scales `ρ` by `1 + A` and fixes its orthogonal complement; its columns then span a neighbour at
`N` of the standard lattice. -/
def neighbourMatrix : Matrix (PairIndex X X'') (PairIndex X X'') (𝔸f E) :=
  1 + neighbourScale P π • vecMulVec (neighbourAxis X X'' P) (star (neighbourAxis X X'' P))

/-- The coefficient of the isotropic vector that goes with each column of `neighbourMatrix`; it is
zero except for the columns of `e` and `e''`. -/
def neighbourCoeff : PairIndex X X'' → 𝔸f E :=
  (0 ⊕ᵥ fun _ ↦ neighbourScale P π * (↑π⁻¹ : 𝔸f E) * star (idem P)) ⊕ᵥ
    (0 ⊕ᵥ fun _ ↦ neighbourScale P π * (↑π⁻¹ : 𝔸f E) * ((normNegOne (E := E) : 𝔸f E) * idem P))

end Neighbour

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] {N : ℕ} {P : Finset (FinPlace E)}

section Unitary

variable {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}

section Relations

omit [WeilData E] [Fintype X] [Fintype X'] [Fintype X'']

/-- Every scaling factor has norm one. -/
lemma IsScalingAtM.apply_mul_star_eq_one (hκ : IsScalingAtM N β δ κ) (i : PairIndex X X'') :
    κ i * star (κ i) = 1 := by
  rcases hκ.eq_one_or_eq i with h | h <;> simp [h, hκ.mul_star_self_eq_one]

/-- If the places above `N` are `P` and its conjugate, the scaling adele `δ`, which is `1` above
`N`, is `1` at `P`. -/
lemma IsScalingAtM.idem_mul [Fact N.Prime] (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) : idem P * δ = idem P := by
  ext w
  by_cases hw : w ∈ P <;> simp [hw, hκ.apply_eq_one, hP.natCast_mem_iff]

/-- If the places above `N` are `P` and its conjugate, the scaling adele `δ`, which is `1` above
`N`, is `1` at the places conjugate to `P`. -/
lemma IsScalingAtM.star_idem_mul [Fact N.Prime] (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) : star (idem P) * δ = star (idem P) := by
  rw [star_idem]
  ext w
  by_cases hw : star w ∈ P
  · simp [hκ.apply_eq_one w ((hP.natCast_mem_iff w).2 (Or.inr hw))]
  · simp [hw]

end Relations

section Entries

omit [Fintype X] [Fintype X'] [Fintype X'']

omit [WeilData E] in
/-- Let `π` be split squarefree for `N` at the finite set of places `P` (`IsSplitSquarefree`):
`N = π π̄`, the idele `π` is a uniformiser at each place of `P` and a unit at all others, and no
place of `P` has its conjugate in `P`. For `A = neighbourScale P π` the adele `1 + A`, which is `π`
at `P`, `π̄⁻¹` at the conjugate places and `1` elsewhere, has norm one: its product with its own
conjugate is `1`. -/
lemma star_one_add_neighbourScale_mul (hπ : IsSplitSquarefree P (N : E) π) :
    star (1 + neighbourScale P π) * (1 + neighbourScale P π) = 1 := by
  -- For an idempotent `e`, the map `u ↦ 1 + e (u - 1)` takes inverses to inverses.
  have h_inv {e u u' : 𝔸f E} (he : e * e = e) (hu : u * u' = 1) :
      (1 + e * (u - 1)) * (1 + e * (u' - 1)) = 1 := by
    linear_combination (u - 1) * (u' - 1) * he + e * hu
  have h_factor : 1 + neighbourScale P π =
      (1 + idem P * ((π : 𝔸f E) - 1)) * (1 + star (idem P) * (star (↑π⁻¹ : 𝔸f E) - 1)) := by
    rw [neighbourScale]
    linear_combination
      -((π : 𝔸f E) - 1) * (star (↑π⁻¹ : 𝔸f E) - 1) * idem_mul_star hπ.isConjDisjoint
  calc star (1 + neighbourScale P π) * (1 + neighbourScale P π)
    _ = (1 + idem P * ((π : 𝔸f E) - 1)) * (1 + idem P * ((↑π⁻¹ : 𝔸f E) - 1)) *
        ((1 + star (idem P) * (star (π : 𝔸f E) - 1)) *
          (1 + star (idem P) * (star (↑π⁻¹ : 𝔸f E) - 1))) := by
      simp only [h_factor, star_add, star_sub, star_mul', star_one, star_star]
      ring
    _ = 1 := by simp [h_inv, idem_mul_self, star_idem_mul_self, π.mul_inv, star_mul_star_inv π]

lemma neighbourAxis_mem (i : PairIndex X X'') : neighbourAxis X X'' P i ∈ Ô E := by
  rcases i with (i | i) | (i | i) <;>
    simp [neighbourAxis, zero_mem, one_mem, star_mem_Ô, mul_mem, idem_mem_Ô]

/-- The entries of `γ = 1 + A ρ ρ*`, where `A = neighbourScale P π` and
`ρ = neighbourAxis X X'' P`. -/
lemma neighbourMatrix_apply [DecidableEq X] [DecidableEq X''] (i m : PairIndex X X'') :
    neighbourMatrix X X'' P π i m = (if i = m then 1 else 0) +
      neighbourScale P π * (neighbourAxis X X'' P i * star (neighbourAxis X X'' P m)) := by
  simp [neighbourMatrix, vecMulVec_apply, one_apply]

/-- Off `P` and its conjugate, `γ = neighbourMatrix X X'' P π` is the identity. -/
lemma neighbourMatrix_apply_of_notMem [DecidableEq X] [DecidableEq X'']
    {w : FinPlace E} (hw : w ∉ P) (hw_star : star w ∉ P) (i m : PairIndex X X'') :
    evalAt w (neighbourMatrix X X'' P π i m) = if i = m then 1 else 0 := by
  rw [neighbourMatrix_apply, map_add, map_mul, neighbourScale_apply_of_notMem hw hw_star]
  split_ifs <;> simp

/-- The coefficient `neighbourCoeff X X'' P π m` attached to each column `m` of `neighbourMatrix`
has component `0` at every place `w` outside `P` and its conjugate. -/
lemma neighbourCoeff_apply_of_notMem {w : FinPlace E} (hw : w ∉ P) (hw_star : star w ∉ P)
    (m : PairIndex X X'') : evalAt w (neighbourCoeff X X'' P π m) = 0 := by
  rcases m with (m | m) | (m | m) <;>
    simp only [neighbourCoeff, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero, map_mul,
      neighbourScale_apply_of_notMem hw hw_star, zero_mul]

/-- Let `P` and its conjugates be the places above the prime `N` (`IsSplitLevel`). Let `δ` be the
scaling adele of `IsScalingAtM`, which is `1` above `N`. Then multiplying by `δ` does not change the
coefficient `neighbourCoeff X X'' P π m` of the isotropic vector that goes with column `m` of
`neighbourMatrix`. -/
lemma mul_neighbourCoeff [Fact N.Prime] (hP : IsSplitLevel P N) (hκ : IsScalingAtM N β δ κ)
    (m : PairIndex X X'') :
    δ * neighbourCoeff X X'' P π m = neighbourCoeff X X'' P π m := by
  have h_scale : δ * neighbourScale P π = neighbourScale P π := by
    rw [neighbourScale]
    linear_combination ((π : 𝔸f E) - 1) * hκ.idem_mul hP +
      (star (↑π⁻¹ : 𝔸f E) - 1) * hκ.star_idem_mul hP
  rcases m with (m | m) | (m | m) <;> simp [neighbourCoeff, ← mul_assoc, h_scale]

/-- The coefficients of the isotropic vector are supported above `N`. -/
lemma idem_conjClosure_mul_neighbourCoeff (hπ : IsSplitSquarefree P (N : E) π)
    (m : PairIndex X X'') :
    idem (P : Set (FinPlace E)).conjClosure * neighbourCoeff X X'' P π m =
      neighbourCoeff X X'' P π m := by
  rw [idem_conjClosure_eq_add_star hπ.isConjDisjoint]
  rcases m with (m | m) | (m | m) <;>
    simp only [neighbourCoeff, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] <;>
    grind [idem_mul_self (P : Set (FinPlace E)), star_idem_mul_self (P : Set (FinPlace E)),
      idem_mul_star hπ.isConjDisjoint]

end Entries

/-- The inner product of `ρ = e + η̄ j̄ e''` with a vector `x` is the sum of the entry at `e` and
`η j` times the entry at `e''`, where `j` is the idempotent of `P` and `η` the unit of norm `-1`. -/
lemma star_neighbourAxis_dotProduct (x : PairIndex X X'' → 𝔸f E) :
    star (neighbourAxis X X'' P) ⬝ᵥ x =
      x lastSource + (normNegOne (E := E) : 𝔸f E) * idem P * x lastTarget := by
  simp [neighbourAxis, dotProduct, Fintype.sum_sum_type]

/-- The vector `ρ = neighbourAxis X X'' P` satisfies `star ρ ⬝ᵥ ρ = 1` when `π` is a split
squarefree idele for `N` at `P` (`hπ`), so that `P` is disjoint from its conjugate. -/
lemma star_neighbourAxis_dotProduct_self (hπ : IsSplitSquarefree P (N : E) π) :
    star (neighbourAxis X X'' P) ⬝ᵥ neighbourAxis X X'' P = 1 := by
  rw [star_neighbourAxis_dotProduct]
  simp only [neighbourAxis, Sum.elim_inl, Sum.elim_inr, star_mul']
  -- The product at `e''` has the factor `j j̄ = 0`.
  grind [idem_mul_star hπ.isConjDisjoint]

/-- Multiplication by `γ = neighbourMatrix X X'' P π` adds to a vector `x` the multiple `A ⟨ρ, x⟩ ρ`
of `ρ`. Here `A` is `neighbourScale P π`, `ρ` is `neighbourAxis X X'' P`, and `⟨ρ, x⟩ = x
lastSource + normNegOne * idem P * x lastTarget`. -/
lemma neighbourMatrix_mulVec [DecidableEq X] [DecidableEq X'']
    (x : PairIndex X X'' → 𝔸f E) (i : PairIndex X X'') :
    (neighbourMatrix X X'' P π *ᵥ x) i = x i + neighbourScale P π *
      (x lastSource + (normNegOne (E := E) : 𝔸f E) * idem P * x lastTarget) *
        neighbourAxis X X'' P i := by
  simp [neighbourMatrix, add_mulVec, smul_mulVec, vecMulVec_mulVec, star_neighbourAxis_dotProduct,
    mul_comm, mul_left_comm]

variable (X X'') in
/-- The matrix `γ` (`neighbourMatrix`) as a finite point of the unitary group, for a split
squarefree idele `π` for `N` at `P`. -/
def neighbourUnitary [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) : Gf E (PairIndex X X'') :=
  U.of isUnit_one (neighbourMatrix X X'' P π) <| by
    rw [mul_one]
    exact conjTranspose_mul_one_add_smul_vecMulVec (star_neighbourAxis_dotProduct_self hπ)
      (star_one_add_neighbourScale_mul hπ)

/-- The matrix of `neighbourUnitary` is `γ`. -/
lemma coe_neighbourUnitary [DecidableEq X] [DecidableEq X''] (hπ : IsSplitSquarefree P (N : E) π) :
    (neighbourUnitary X X'' hπ : Matrix (PairIndex X X'') (PairIndex X X'') (𝔸f E)) =
      neighbourMatrix X X'' P π :=
  rfl

omit [Fintype X] [Fintype X''] [WeilData E] in
/-- If `N` is prime, `P` is a split level for `N` (`IsSplitLevel P N`) and `κ` satisfies
`IsScalingAtM N β δ κ`, then each factor `κ i` is `1` at the places of `P`:
`idem P * κ i = idem P`. -/
lemma IsScalingAtM.idem_mul_apply [Fact N.Prime] (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) (i : PairIndex X X'') : idem P * κ i = idem P := by
  rcases hκ.eq_one_or_eq i with h | h <;> simp [h, hκ.idem_mul hP]

omit [Fintype X] [Fintype X''] [WeilData E] in
/-- If `N` is prime, `P` is a split level for `N` (`IsSplitLevel P N`) and `κ` satisfies
`IsScalingAtM N β δ κ`, then each factor `κ i` is `1` at the places conjugate to `P`:
`star (idem P) * κ i = star (idem P)`. -/
lemma IsScalingAtM.star_idem_mul_apply [Fact N.Prime] (hκ : IsScalingAtM N β δ κ)
    (hP : IsSplitLevel P N) (i : PairIndex X X'') : star (idem P) * κ i = star (idem P) := by
  rcases hκ.eq_one_or_eq i with h | h <;> simp [h, hκ.star_idem_mul hP]

variable [DecidableEq X] [DecidableEq X'']

/-- At a level prime `N` split as `P` and its conjugate, the matrix `γ` commutes with the diagonal
matrix of the scaling factors `κ`: it differs from `1` only above `N`, where all of these factors
are `1`. -/
lemma commute_neighbourMatrix_diagonal [Fact N.Prime] (hP : IsSplitLevel P N)
    (hκ : IsScalingAtM N β δ κ) : Commute (neighbourMatrix X X'' P π) (diagonal κ) := by
  have h_scale (i : PairIndex X X'') : neighbourScale P π * κ i = neighbourScale P π := by
    grind [neighbourScale, hκ.idem_mul_apply hP i, hκ.star_idem_mul_apply hP i]
  ext i m : 1
  rw [mul_diagonal, diagonal_mul]
  simp only [neighbourMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
  grind [h_scale i, h_scale m]

/-- The diagonal matrix of the factors `κ`, each of which has norm one, as a finite point of the
unitary group. -/
def scalingUnitary (hκ : IsScalingAtM N β δ κ) : Gf E (PairIndex X X'') :=
  U.of isUnit_one (diagonal κ) <| by simp [mul_comm (star _), hκ.apply_mul_star_eq_one]

section Lattices

variable (X')

/-- The unitary `(γ κ) ⊗ 1`. It carries the standard lattice of `Hom (X', X⁻ ⊕ X'')` to the lattice
that is the neighbour above `N` and has its rows scaled by `κ` elsewhere. -/
def latticeUnitary (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    Gf E (PairIndex X X'' × X') :=
  kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ * scalingUnitary hκ)

/-- The image of the standard lattice under `latticeUnitary`. For a pair of edges it is the lattice
`zeroTermLattice` of their splitting, by `DoubleLiftData.zeroTermLattice_splitting_eq`. -/
def neighbourLattice (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    AddSubgroup (PairIndex X X'' × X' → 𝔸f E) :=
  (stdLattice E (PairIndex X X'' × X')).map
    (DistribSMul.toAddMonoidHom (PairIndex X X'' × X' → 𝔸f E) (latticeUnitary X' hπ hκ))

/-- The elements of the lattice that vanish above `N`. -/
def awayLattice (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    AddSubgroup (PairIndex X X'' × X' → 𝔸f E) :=
  neighbourLattice X' hπ hκ ⊓ vanishingAbove (PairIndex X X'' × X') P

/-- The classes of `awayLattice` modulo its integral points. Only the rows scaled by `δ` can fail
to be integral. -/
abbrev AwayLatticeQuotient (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    Type :=
  awayLattice X' hπ hκ ⧸ (stdLattice E (PairIndex X X'' × X')).addSubgroupOf (awayLattice X' hπ hκ)

end Lattices

omit [WeilData E] in
/-- The element `scalingUnitary hκ ⊗ 1`, where `scalingUnitary hκ` is the diagonal matrix of the
factors `κ`, multiplies row `i.1` of a matrix `x` by `κ i.1`. -/
lemma kroneckerOne_scalingUnitary_smul (hκ : IsScalingAtM N β δ κ)
    (x : PairIndex X X'' × X' → 𝔸f E) (i : PairIndex X X'' × X') :
    (kroneckerOne X' (PairIndex X X'') (scalingUnitary hκ) • x) i = κ i.1 * x i := by
  rw [kroneckerOne_smul]
  exact mulVec_diagonal κ _ i.1

/-- At a level prime `N` split as `P` and its conjugate, the matrix of `latticeUnitary` is
`(diagonal κ * γ) ⊗ 1`, where `γ = neighbourMatrix X X'' P π`. -/
lemma coe_latticeUnitary [Fact N.Prime] (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ) :
    (latticeUnitary X' hπ hκ : Matrix (PairIndex X X'' × X') (PairIndex X X'' × X') (𝔸f E)) =
      (diagonal κ * neighbourMatrix X X'' P π) ⊗ₖ (1 : Matrix X' X' (𝔸f E)) := by
  rw [latticeUnitary, coe_kroneckerOne, ← (commute_neighbourMatrix_diagonal hP hκ).eq]
  rfl

/-- Acting by `latticeUnitary` means scaling the rows by `κ`, then acting by `γ ⊗ 1`. -/
lemma latticeUnitary_smul (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    (x : PairIndex X X'' × X' → 𝔸f E) :
    latticeUnitary X' hπ hκ • x =
      kroneckerOne X' (PairIndex X X'') (neighbourUnitary X X'' hπ) •
        fun i : PairIndex X X'' × X' ↦ κ i.1 * x i := by
  rw [latticeUnitary, map_mul, mul_smul, funext (kroneckerOne_scalingUnitary_smul hκ x)]

end Unitary

section AwayFromN

/-- Let `π` be split squarefree for `N` at `P`, and let `κ` be row factors that are `1` or a fixed
adele `δ` of norm one (`IsScalingAtM`). The unitary `latticeUnitary` is `(γ κ) ⊗ 1` for
`γ = neighbourMatrix X X'' P π`. On a matrix `x` that vanishes at `P` and its conjugate, where `γ`
acts trivially, it multiplies row `b` by `κ b`. -/
lemma latticeUnitary_smul_of_mem_vanishingAbove {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E}
    {κ : PairIndex X X'' → 𝔸f E} [DecidableEq X] [DecidableEq X'']
    (hπ : IsSplitSquarefree P (N : E) π) (hκ : IsScalingAtM N β δ κ)
    {x : PairIndex X X'' × X' → 𝔸f E} (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) :
    latticeUnitary X' hπ hκ • x = fun i : PairIndex X X'' × X' ↦ κ i.1 * x i := by
  have h_zero (i : PairIndex X X'' × X') : (idem P + star (idem P)) * x i = 0 := by
    simpa [← idem_conjClosure_eq_add_star hπ.isConjDisjoint] using
      congrFun (mem_vanishingAbove.1 hx) i
  have h_scale (i : PairIndex X X'' × X') : neighbourScale P π * x i = 0 := by
    grind [neighbourScale, h_zero i, idem_mul_self (P : Set (FinPlace E)),
      star_idem_mul_self (P : Set (FinPlace E)), idem_mul_star hπ.isConjDisjoint]
  ext1 i
  simp only [latticeUnitary_smul, kroneckerOne_smul, coe_neighbourUnitary, neighbourMatrix_mulVec]
  grind [h_scale (lastSource, i.2), h_scale (lastTarget, i.2)]

end AwayFromN

end

end New.Seesaw
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.NeighbourVacuum
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Seesaw.PairIndex end GRHReadable.New.Seesaw.PairIndex
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The vacuum of the neighbour lattice

The sum of the translates of the vacuum by the representatives of the neighbour lattice is computed
on the two edges of the pair. A representative is `neighbourTranslation X X'' y + t`, for residues
`y` and a vector `t` that vanishes above `N`. The translations by the `neighbourTranslation X X'' y`
add up to `doubleLiftGluing`, and they commute with the translations that vanish above `N`. So a
translate of the sum by such a vector is a sum of roots of unity times vectors `gluedTranslate`,
one for each class of the `t`. The result is
`isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep`.

Notions from other files:
* `PairIndex X X''`: the indices of a basis of `X⁻ ⊕ X''`, where each of the two definite spaces
  has a last basis vector.
* `neighbourTranslation X X'' y`: the matrix attached to residues `y` modulo `N` at the places of
  `P`, with `η ȳ / N` (`η` the unit of norm `-1`) in the row of the last basis vector of `X`,
  `-ȳ / N` in that of `X''`, and zero elsewhere. It is supported at the places conjugate to `P`.
* `vanishingAbove ι P`: the vectors that vanish at the places of `P` and their conjugates (for
  split `N`, the places above `N`).
* `AwayLatticeQuotient`, `neighbourCosetRep`: the classes, modulo the integral ones, of the
  elements of the neighbour lattice that vanish above `N`, and the sum
  `neighbourTranslation X X'' y + t` for a chosen representative `t` of such a class.
* `Z.finHeisenbergOp x`, `Z.vacElem`: the translation by a finite adelic vector `x` and the vacuum
  in the space `𝒮 Z`.
* `IsAdmissibleCombination v A n d p B z`: `z` is a finite combination of the `v x` with `x ∈ A`,
  whose coefficients times `d` are integral away from `n` and, if `p` holds, have absolute sum at
  most `B` under every automorphism of `ℂ`.
* `arrowTensor`: the map that joins data on `Hom(V, V')` and `Hom(V', V'')` to one datum on
  `Hom(V', V⁻ ⊕ V'')`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

namespace New.Seesaw

noncomputable section

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Weil _root_.Valued _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.stdLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Seesaw.PairIndex

section Translations

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] {N : ℕ} {P : Finset (FinPlace E)}
  {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}

variable (E X X' X'') in
/-- The space `Hom (X', (X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit))` of the standard spaces, the target of
`arrowTensor` for a pair of standard edges. -/
abbrev stdPairSpace : Space E (PairIndex X X'' × X') (homSigns 1 (-1 ⊕ᵥ 1)) :=
  (stdSpace E X').hom (flipSum (stdSpace E (X ⊕ Unit)) (stdSpace E (X'' ⊕ Unit)))

/-- There is a constant `C` such that, for every `n` prime to `N` and every proposition `p`, the map
`L` sends each translate of the vacuum of `Hom(V', V⁻ ⊕ V'')` by a matrix `y`, whose row `i` times
`d i` is integral away from `n`, to an admissible combination of the vectors
`C • gluedTranslate N P (t₁, t₂)`, where `β̄ t₁`, `β̄ t₂` are integral away from `n`. The
coefficients are integral away from `n` after multiplication by the number of classes of integral
matrices modulo `β`, and if `p` holds their absolute sum is at most `1` under every automorphism
of `ℂ`. -/
def IsAdmissibleEval {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype ι''] [DecidableEq ι''] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {V : Space E ι ε}
    {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} (N : ℕ) [Fact N.Prime] (P : Finset (FinPlace E))
    (β : Ô E) (L : 𝒮 (V'.hom (flipSum V V'')) →
      ((stdSpace E (X ⊕ Unit)).hom (stdSpace E X')).finitePart ⊗[ℂ]
        ((stdSpace E X').hom (stdSpace E (X'' ⊕ Unit))).finitePart)
    (d : ι ⊕ ι'' → 𝔸f E) : Prop :=
  ∃ C : ℂ, ∀ (n : ℕ) (p : Prop), N.Coprime n →
    ∀ y ∈ weightedTranslations n fun i : (ι ⊕ ι'') × ι' ↦ d i.1,
      IsAdmissibleCombination
        (fun t : (X' × (X ⊕ Unit) → 𝔸f E) × ((X'' ⊕ Unit) × X' → 𝔸f E) ↦
          C • gluedTranslate N P t)
        (translations (X' × (X ⊕ Unit)) n (star (β : 𝔸f E)) ×ˢ
          translations ((X'' ⊕ Unit) × X') n (star (β : 𝔸f E))) n
        (Nat.card (PairIndex X X'' × X' → Ô E ⧸ Ideal.span {β})) p 1
        (L ((V'.hom (flipSum V V'')).finHeisenbergOp y (V'.hom (flipSum V V'')).vacElem))

/-! ### Translations above `N` and away from `N` -/

omit [WeilData E] [Fintype X] [DecidableEq X] [Fintype X''] [DecidableEq X''] in
/-- If the scaling data `β`, `δ`, `κ` are away from `N` (`hκ`), then `β` is a unit above `N`, hence
so are `β̄` and every denominator `selfOrConj β b` (`β` on the first block, `β̄` on the second). -/
lemma v_selfOrConj_eq_one (hκ : IsScalingAtM N β δ κ) {ι ι' : Type} (b : ι ⊕ ι') {w : FinPlace E}
    (hw : ↑N ∈ w.asIdeal) : v (selfOrConj β b w) = 1 := by
  rw [selfOrConj]
  split_ifs
  exacts [hκ.v_eq_one w hw, (v_star_apply ..).trans (hκ.v_eq_one (star w) (by simpa using hw))]

end Translations

/-! ### The two edges of the pair -/

/-! ### The sum over the neighbour lattice -/

end

end New.Seesaw
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.AdmissibleEvaluation
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Grading end GRHReadable.New.Grading
namespace GRHReadable.New.Seesaw.DoubleLiftData end GRHReadable.New.Seesaw.DoubleLiftData
namespace GRHReadable.New.Seesaw.PairIndex end GRHReadable.New.Seesaw.PairIndex
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Finite evaluation of edge pairs takes translates of the vacuum to admissible combinations

This file proves that the finite evaluation of a pair of edges takes translates of the vacuum to
admissible combinations. It first gives a test for membership in the lattice of a graded space whose
string has odd length. For a pair of edges it then builds an integral matrix `latticeLift`, whose
adjoint kills the shift and keeps denominators, and uses it to identify the image `L'` of `L ∩ I^⊥`
in `I^⊥ / I` with the neighbour lattice. Here `L` is the lattice of the vacuum and `I` is the
isotropic subspace of the splitting. It follows that the evaluation of a translate of the vacuum is
`0` or a root of unity times a translate of the zero term of the vacuum, and that this zero term is
a nonzero multiple of the sum of the translates of the vacuum by representatives of `L'`. The two
conditions `LiftsNeighbours` and `MatchesDenominators` are checked for the middle double lift and
for the last double lift.

Notions from other files:
* A `Space` is a hermitian space over `E` with a point, an adelic basis that is orthonormal at the
  finite places; the columns of its finite part `V.xFin` span the lattice of `V`. The space `V⁻` is
  `V` with the form negated, and `flipSum V V''` is `V⁻ ⊕ V''`.
* `Grading V N (X ⊕ Unit) m` presents `V` as the orthonormal vectors `X ⊕ Unit` plus a string of `m`
  basis vectors, in which vector `i` pairs only with vector `m - 1 - i`, to `1`, or to `-N` if it is
  the middle vector; `Grading.SpansLattice` says that the point of `V` spans the lattice of the
  basis `gradedLatticeBasis`, in which, for odd `m`, the last vector of `X ⊕ Unit` is glued to the
  middle vector of the string.
* `DoubleLiftData`, called a pair of edges `Y → Y' → Y''`, is the data of two consecutive lifts
  between graded spaces `V`, `V'`, `V''`. It identifies the part of grade zero of `V⁻ ⊕ V''` with
  `(X ⊕ Unit)⁻ ⊕ (X'' ⊕ Unit)` plus hyperbolic planes.
* `IsNeighbourVector π δ c x` lists the congruences that glue the last entries of a vector `x`
  indexed by `PairIndex X X'' = (X ⊕ Unit) ⊕ (X'' ⊕ Unit)` to the coefficient `c`.
* `selfOrConj β` is the allowed denominator: `β` on the first block of indices, `β̄` on the second.
* `IsScalingAtM N β δ κ` says that each factor of `κ` is `1` or `δ`, that `δ` has norm one and is
  `1` above `N`, that `β` is a unit above `N`, and that the denominators of `κ` are bounded by `β`
  and `β̄`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

noncomputable section

namespace New.Seesaw

/-! ## Membership in a glued lattice -/

section AdmissibleEvaluation

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.WeilData _root_.Kronecker _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Weil _root_.Valued _root_.Prod _root_.GRHReadable.New.Grading _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.stdLattice _root_.GRHReadable.New.Seesaw.DoubleLiftData _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Seesaw.PairIndex

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']

section Lift

variable {ι ι' ι'' μ q : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] [Fintype μ] [DecidableEq μ] [Fintype q] [DecidableEq q]
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'}
  {V'' : Space E ι'' ε''} {N m m' m'' : ℕ} {Y : Grading V N (X ⊕ Unit) m}
  {Y' : Grading V' N (X' ⊕ Unit) m'}

namespace DoubleLiftData

-- `D` is a pair of edges `Y → Y' → Y''` between the graded spaces `V`, `V'`, `V''`, where `q`
-- indexes the hyperbolic planes in grade zero.
variable {Y'' : Grading V'' N μ m''}
  (P : Finset (FinPlace E))
  (π : (𝔸f E)ˣ)
  (u : unitary (𝔸f E))
  (κ : PairIndex X X'' → 𝔸f E)

variable (q) in
/-- The coefficients of the lifted columns at the second basis vectors of the planes. -/
def planeCoeff : Matrix q (PairIndex X X'') (𝔸f E) :=
  of fun _ j ↦ flipScale E * u * neighbourCoeff X X'' P π j

variable (q Y Y' Y'') in
/-- The coordinates, in the isotropic frame of the splitting of `Hom (V', V⁻ ⊕ V'')`, of the
isotropic part of the columns of `latticeLift` (see `latticeLift_eq_latticeUnitary_add_isotropic`):
zero at the indices of positive grade and `planeCoeff ⊗ 1` at the planes. -/
def isotropicCoeff :
    Matrix ({r : (ι ⊕ ι'') × ι' // 0 < (Y.gradeOf ⊕ᵥ Y''.gradeOf) r.1 - Y'.gradeOf r.2} ⊕
      q × (X' ⊕ Unit)) (PairIndex X X'' × (X' ⊕ Unit)) (𝔸f E) :=
  fromRows 0 (planeCoeff q P π u ⊗ₖ 1)

end DoubleLiftData

end Lift

section Pairs

variable {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}

variable (X X'') in
/-- The scaling of the last pair: `δ` at the last basis vector of `X'' ⊕ Unit` and `1`
elsewhere. -/
def lastScaling (δ : 𝔸f E) : PairIndex X X'' → 𝔸f E := 1 ⊕ᵥ (1 ⊕ᵥ fun _ ↦ δ)

end Pairs

end AdmissibleEvaluation

end New.Seesaw

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.GoodDatum
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Grading end GRHReadable.New.Grading
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.TensorChain end GRHReadable.New.TensorChain
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Evaluated data as admissible combinations of glued translates of the vacuum

The data `pointDatumY ϑ k` of the chain of spaces `D.spaceY k`, moved by elements that are integral
away from the level of the twist, are admissible combinations of translates of the vacuum. The
tensor of their evaluations is an admissible combination of the glued translates
`New.Data.gluedVacuum` (`New.Data.exists_isAdmissibleCombination_gluedVacuum`).

Notions from other files:

* `V.finHeisenbergOp x V.vacElem`: the translate of the vacuum of the space `V` by the finite adelic
  vector `x`, in the space `𝒮 V` of the Weil representation `V.ω`.
* `translations ι q d`, `weightedTranslations q d`: the finite adelic vectors `x` such that `d x`
  (respectively each `d i * x i`) is integral at the places not dividing `q`.
* `IsAdmissibleCombination v A q d p B z`: `z` is a finite combination of the `v x` with `x ∈ A`,
  whose coefficients times `d` are integral away from `q` and, if `p` holds, have absolute sum at
  most `B` under every automorphism of `ℂ`.
* `localLevel n S`: the elements of the finite adelic unitary group `Gf E n` that are integral at
  the places of `S`.
* `D.piM`: the integer `π̄₀ π̄₁` of `E`, whose prime divisors are the chosen places.
* An edge of the chain is an arrow `D.spaceY k → D.spaceY (k + 1)`; the pair of edges number `i`
  consists of the arrows from `2 i` to `2 i + 1` and from `2 i + 1` to `2 i + 2`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

/-! ## Scaling factors and the evaluation of a pair of edges -/

namespace New.Data

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Seesaw _root_.Prod _root_.GRHReadable.New.Space _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Weil _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Grading _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Modulus _root_.GRHReadable.New.TensorChain
open scoped _root_.NumberField

variable {P : Parameters} (D : Data P)

/-- The integer `D.piM`, whose prime divisors are the chosen places, is a unit at the places
above the prime `D.N`. -/
lemma v_piM_eq_one_of_N_mem {w : FinPlace D.E} (hw : ↑D.N ∈ w.asIdeal) :
    Valued.v ((algebraMap (𝓞 D.E) (Ô D.E) D.piM : 𝔸f D.E) w) = 1 := by
  rw [← v_chosenIdele, D.chosenIdele_apply_of_not_isChosen (D.not_isChosen_of_N_mem hw).1, map_one]

/-- For `β = D.piM` and `δ = D.chosenRatio`, the adeles `β̄ δ` and `β` have the same valuation
at every finite place: `δ = c / c̄` for an idele `c` with the valuations of `β`. -/
lemma v_star_piM_mul_chosenRatio (w : FinPlace D.E) :
    Valued.v ((star (algebraMap (𝓞 D.E) (Ô D.E) D.piM : 𝔸f D.E) * D.chosenRatio) w) =
      Valued.v ((algebraMap (𝓞 D.E) (Ô D.E) D.piM : 𝔸f D.E) w) := by
  let β : 𝔸f D.E := algebraMap (𝓞 D.E) (Ô D.E) D.piM
  have hβ (u : FinPlace D.E) : Valued.v (β u) = Valued.v ((D.chosenIdele : 𝔸f D.E) u) :=
    (D.v_chosenIdele u).symm
  have h_conj : Valued.v ((star β * star (↑D.chosenIdele⁻¹ : 𝔸f D.E)) w) = 1 := by
    simp [hβ, idele_inv_apply_and_ne_zero]
  calc Valued.v ((star β * D.chosenRatio) w)
    _ = Valued.v ((star β * star (↑D.chosenIdele⁻¹ : 𝔸f D.E)) w) *
          Valued.v ((D.chosenIdele : 𝔸f D.E) w) := by
      rw [chosenRatio, ← mul_assoc, finAdele_mul_apply, map_mul]
    _ = Valued.v (β w) := by rw [h_conj, one_mul, hβ]

/-- Let `η = normNegOne` be the chosen unit of norm `-1`, `α` the idele of the Weil data and
`c = D.chosenIdele`. The idele `flipScale = η̄ ᾱ / α` times `a / ā`, for `a = D.ideleA = α / c̄`,
is `η̄` times `D.chosenRatio = c / c̄`. -/
lemma flipScale_mul_divStar_ideleA :
    (flipScale D.E : 𝔸f D.E) * divStar D.ideleA =
      star (normNegOne (E := D.E) : 𝔸f D.E) * D.chosenRatio := by
  -- The factors `α` and `ᾱ` cancel.
  have h_units : star WeilData.α * WeilData.α⁻¹ * (D.ideleA * star D.ideleA⁻¹) =
      star D.chosenIdele⁻¹ * D.chosenIdele := by
    simp [ideleA, div_eq_mul_inv, star_mul', mul_comm, mul_left_comm]
  have h_adeles : (↑(star WeilData.α * WeilData.α⁻¹ : (𝔸f D.E)ˣ) : 𝔸f D.E) * divStar D.ideleA =
      D.chosenRatio := by
    rw [coe_divStar, ← Units.coe_star, ← Units.val_mul, ← Units.val_mul, h_units, Units.val_mul,
      Units.coe_star, chosenRatio]
  rw [coe_flipScale, mul_assoc, h_adeles]

variable {X X'' : Type}

/-- Let `β = D.piM` and `δ = D.chosenRatio`, and let `κ` be factors on the rows
`PairIndex X X''`, each equal to `1` or `δ` and equal to `1` on the first block. Then `κ` is a
scaling (`IsScalingAtM`): `δ` has norm one and is `1` above `D.N`, where `β` is a unit, and the
factors become integral after multiplication by `β̄`, those of the first block also by `β`. -/
lemma isScalingAtM_of_eq_one_or_eq {κ : PairIndex X X'' → 𝔸f D.E}
    (hκ : ∀ b : PairIndex X X'', κ b = 1 ∨ κ b = D.chosenRatio)
    (hκ_inl : ∀ a : X ⊕ Unit, κ (.inl a) = 1) :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) D.chosenRatio κ := by
  let β : Ô D.E := algebraMap (𝓞 D.E) (Ô D.E) D.piM
  have hβ : (β : 𝔸f D.E) ∈ Ô D.E := SetLike.coe_mem β
  have h_star (b : PairIndex X X'') : star (β : 𝔸f D.E) * κ b ∈ Ô D.E := by
    rcases hκ b with h_one | h_ratio
    · simpa only [h_one, mul_one] using star_mem_Ô hβ
    · rw [h_ratio]
      exact mem_Ô.2 fun w ↦ (D.v_star_piM_mul_chosenRatio w).trans_le (mem_Ô.1 hβ w)
  have h_selfOrConj : ∀ b : PairIndex X X'', selfOrConj β b * κ b ∈ Ô D.E := by
    rintro (a | b)
    · simp [selfOrConj, hκ_inl]
    · simpa [selfOrConj] using h_star (.inr b)
  exact
    { mul_star_self_eq_one := D.chosenRatio_mul_star
      apply_eq_one := fun _ ↦ D.chosenRatio_apply_of_N_mem
      v_eq_one := fun _ ↦ D.v_piM_eq_one_of_N_mem
      eq_one_or_eq := hκ
      star_mul_mem := h_star
      selfOrConj_mul_mem := h_selfOrConj }

/-- The scaling of a pair of edges other than the last: the factors `1` on all rows
`PairIndex X X''` form a scaling for `β = D.piM` and `δ = D.chosenRatio`
(see `isScalingAtM_of_eq_one_or_eq`). -/
lemma isScalingAtM_one :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) D.chosenRatio
      (1 : PairIndex X X'' → 𝔸f D.E) :=
  D.isScalingAtM_of_eq_one_or_eq (fun _ ↦ Or.inl rfl) fun _ ↦ rfl

/-- The scaling of the last pair of edges: the factors `lastScaling`, equal to `δ` at the last row
and to `1` elsewhere, form a scaling for `β = D.piM` and `δ = D.chosenRatio`. -/
lemma isScalingAtM_lastScaling :
    IsScalingAtM D.N (algebraMap (𝓞 D.E) (Ô D.E) D.piM) D.chosenRatio
      (lastScaling X X'' D.chosenRatio) := by
  refine D.isScalingAtM_of_eq_one_or_eq ?_ fun a ↦ by simp [lastScaling]
  rintro (a | b | c) <;> simp [lastScaling]

end New.Data

/-! ## The Weil action and products of translates of the vacuum -/

namespace New.Seesaw

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.Weil _root_.Valued

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {q : ℕ} {g : Gf E n}
  {d : 𝔸f E} {x : n → 𝔸f E}

variable [WeilData E]

/-- The product `arrowProduct` of the translates by `t₁` and `t₂` of the vacua of
`Hom(V, V')` and `Hom(V', V'')` is a root of unity times a translate of the vacuum of
`Hom(V', V⁻ ⊕ V'')`, where `V⁻ ⊕ V''` is `flipSum V V''`. If `star β` times each of the two
translations is integral away from `q`, then the joined translation `z` becomes integral away from
`q` after multiplication by `β` on the block of `V⁻` and by `star β` on the block of `V''`
(`selfOrConj β`). -/
lemma exists_arrowProduct_eq_smul_finHeisenbergOp {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
    {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
    (V : Space E ι ε) (V' : Space E ι' ε') (V'' : Space E ι'' ε'') {β : Ô E} {t₁ : ι' × ι → 𝔸f E}
    {t₂ : ι'' × ι' → 𝔸f E} (ht₁ : t₁ ∈ translations (ι' × ι) q (star (β : 𝔸f E)))
    (ht₂ : t₂ ∈ translations (ι'' × ι') q (star (β : 𝔸f E))) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      ∃ z ∈ weightedTranslations q fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1,
        arrowProduct ((V.hom V').finHeisenbergOp t₁ (V.hom V').vacElem)
            ((V'.hom V'').finHeisenbergOp t₂ (V'.hom V'').vacElem) =
          ζ • (V'.hom (flipSum V V'')).finHeisenbergOp z (V'.hom (flipSum V V'')).vacElem := by
  -- The first block of `z` is `-c` times the adjoint of `t₁`, where `c` has norm `-1`; the second
  -- block is `t₂`.
  let c : 𝔸f E := normNegOne (E := E)
  let z : (ι ⊕ ι'') × ι' → 𝔸f E := fun
    | (.inl a, l) => -c * star (t₁ (l, a))
    | (.inr b, l) => t₂ (b, l)
  have hz_mem : z ∈ weightedTranslations q fun i : (ι ⊕ ι'') × ι' ↦ selfOrConj β i.1 := by
    rintro ⟨a | b, l⟩
    · have hc_mem : -c ∈ Ô E := neg_mem (SetLike.coe_mem (normNegOne (E := E) : Ô E))
      simpa [selfOrConj, z] using star_mem_weightedTranslations hc_mem ht₁ id (l, a)
    · simpa [selfOrConj, z] using ht₂ (b, l)
  have hz_source : (fun i : ι' × ι ↦ c * star (z (.inl i.2, i.1))) = t₁ := by
    funext i
    calc c * star (-c * star (t₁ i)) = -(star c * c) * t₁ i := by
          rw [star_mul', star_neg, star_star]
          ring
      _ = t₁ i := by rw [star_normNegOne_mul_self, neg_neg, one_mul]
  let ζ : ℂ := stdLattice.semichar (fun i : ι' × ι ↦ z (.inl i.2, i.1)) ^ 2
  have hζ : IsOfFinOrder ζ := (stdLattice.isOfFinOrder_semichar _).pow
  have h_split : (V'.hom (flipSum V V'')).finHeisenbergOp z (V'.hom (flipSum V V'')).vacElem =
      ζ • arrowProduct ((V.hom V').finHeisenbergOp t₁ (V.hom V').vacElem)
        ((V'.hom V'').finHeisenbergOp t₂ (V'.hom V'').vacElem) := by
    rw [← arrowProduct_vacElem, finHeisenbergOp_arrowProduct, hz_source]
  refine ⟨ζ⁻¹, invMonoidHom.isOfFinOrder hζ, z, hz_mem, ?_⟩
  rw [h_split, inv_smul_smul₀ hζ.isUnit.ne_zero]

end New.Seesaw

namespace New.Data

open _root_.NumberField _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.TensorChain

variable {P : Parameters} (D : Data P)

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`, and let `q = ϑ.normQ` be the product of the norms of these places. Let `Y k = D.spaceY k` be
the hermitian spaces of the chain, with bases `D.Y k ⊆ D.Y (k + 1)`. The datum `pointDatumY ϑ k` on
`Hom(Y k, Y (k + 1))` is the indicator of the matrix of this inclusion modulo the product of the
prime divisors of `D.piM` and the places of `ϑ.Q`, and the vacuum at the other finite places. It is
a finite combination of Heisenberg translates of the vacuum by adelic matrices `x` with
`star D.piM * x` integral away from `q`. The coefficients become integral away from `q` after
multiplication by the number of matrices modulo `D.piM`, and the absolute sum of their images under
any automorphism of `ℂ` is at most `1`, so this bound holds whatever the proposition `p` under which
it is asked for. -/
lemma isAdmissibleCombination_pointDatumY (ϑ : D.TameChar) (k : ℕ) (p : Prop) :
    IsAdmissibleCombination
      (fun x : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        ((D.spaceY k).hom (D.spaceY (k + 1))).finHeisenbergOp x
          (vacElem ((D.spaceY k).hom (D.spaceY (k + 1)))))
      (translations (D.Y (k + 1) × D.Y k) ϑ.normQ (star (D.piM : 𝔸f D.E))) ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) p 1
      (pointDatumY ϑ k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) := by
  -- The datum is the Schrödinger operator of the indicator `Ψ` of the class `M` of the inclusion
  -- matrix, applied to the vacuum.
  let R : Type := (D.twistModulus ϑ 1).ResidueRing
  let M : Matrix (D.Y (k + 1)) (D.Y k) R := inclMatrix _ (D.inclY k)
  let Ψ : (D.Y (k + 1) × D.Y k → R) → ℂ := Pi.single M 1 ∘ vecToMatrix
  have hΨ_zero (x : D.Y (k + 1) × D.Y k → R) (hx : x ≠ matrixToVec M) : Ψ x = 0 :=
    Pi.single_eq_of_ne (fun h : vecToMatrix x = M ↦ hx (congrArg matrixToVec h)) 1
  have hΨ_size (σ : ℂ ≃+* ℂ) : ∑ x, ‖σ (Ψ x)‖ ≤ 1 := by
    rw [Fintype.sum_eq_single (matrixToVec M) fun x hx ↦ by simp [hΨ_zero x hx]]
    simp [Ψ]
  have h_datum : (pointDatumY ϑ k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) =
      ((D.spaceY k).hom (D.spaceY (k + 1))).schrodingerOp (D.twistModulus ϑ 1).places
        ((D.twistModulus ϑ 1).liftFn Ψ)
        (vacElem _) := rfl
  rw [h_datum]
  exact isAdmissibleCombination_schrodingerOp _ _ (D.piM_mul_normQ_mem_ideal ϑ)
    (fun x ↦ by simp [Ψ, Pi.single_apply, ite_mem]) (fun _ ↦ hΨ_size) (projOn_vacElem _)

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`, and let `q = ϑ.normQ` be the product of the norms of these places. Let every finite adelic
point `y k` of the unitary group of `Y k = D.spaceY k` be integral away from `q`. The datum
`pointDatumY ϑ k` on `Hom(Y k, Y (k + 1))`, moved by `(y k, y (k + 1))` under the Weil
representation, is a finite combination of Heisenberg translates of the vacuum by matrices `x` with
`star D.piM * x` integral away from `q`. The coefficients become integral away from `q` after
multiplication by the number of matrices modulo `D.piM`, and if `ϑ.Q` is empty the absolute sum of
their images under any automorphism of `ℂ` is at most `1`. -/
lemma isAdmissibleCombination_translatedPointDatumY (ϑ : D.TameChar) {y : ∀ k : ℕ, Gf D.E (D.Y k)}
    (hy : ∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) (k : ℕ) :
    IsAdmissibleCombination
      (fun x : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        ((D.spaceY k).hom (D.spaceY (k + 1))).finHeisenbergOp x
          (vacElem ((D.spaceY k).hom (D.spaceY (k + 1)))))
      (translations (D.Y (k + 1) × D.Y k) ϑ.normQ (star (D.piM : 𝔸f D.E))) ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) (ϑ.Q = ∅) 1
      (translatedPointDatumY ϑ y k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1)))) := by
  -- The pair `(y k, y (k + 1))` acts as a character value `c` times the Weil action of one element
  -- `g` of the finite unitary group of the space of maps.
  let V : Space D.E (D.Y (k + 1) × D.Y k) (homSigns (D.signsY k) (D.signsY (k + 1))) :=
    (D.spaceY k).hom (D.spaceY (k + 1))
  let pair : New.G D.E (D.signsY k) × New.G D.E (D.signsY (k + 1)) := ((1, y k), (1, y (k + 1)))
  let g : Gf D.E (D.Y (k + 1) × D.Y k) := (G.onHom pair).2
  let c : ℂ := pairChar (rankTwist (D.chainChar ϑ (k + 1)) (D.Y k))
    (rankTwist (D.chainChar ϑ (k + 1)) (D.Y (k + 1))) pair
  have h_act : (translatedPointDatumY ϑ y k : 𝒮 V) = c • V.ω (1, g) (pointDatumY ϑ k) := by
    rw [← G.onHom_fin]
    rfl
  have hg : g ∈ localLevel _ {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal} :=
    fun w hw ↦ G.onHom_atPlace_mem (hy k w hw) (hy (k + 1) w hw)
  -- The number `c` is a quotient of values, at the determinants of `y (k + 1)` and `y k`, of
  -- characters that have a weight.
  have hc_int : c ∈ integralAway ϑ.normQ := fun l _ hl ι ↦ by
    simp [c, pair, D.hasWeight_liftChar.hasWeight_rankTwist.norm_apply_detFin_eq_one,
      localLevel_le_integralAbove_of_coprime hl (hy _)]
  have hc_size (σ : ℂ ≃+* ℂ) : ‖σ c‖ ≤ 1 := by
    simp [c, pair, D.hasWeight_liftChar.hasWeight_rankTwist.norm_map_eq_one, funext_iff]
  -- Expand the datum in translates of the vacuum and move each translate by `g`.
  let A : AddSubgroup (D.Y (k + 1) × D.Y k → 𝔸f D.E) :=
    translations _ ϑ.normQ (star (D.piM : 𝔸f D.E))
  have h_term (x : D.Y (k + 1) × D.Y k → 𝔸f D.E) (hx : x ∈ A) :
      IsAdmissibleCombination (fun z ↦ V.finHeisenbergOp z V.vacElem) A ϑ.normQ 1 (ϑ.Q = ∅) 1
        (V.ω (1, g) (V.finHeisenbergOp x V.vacElem)) :=
    isAdmissibleCombination_weil_of_mem_localLevel V hg (star_mem_Ô (coe_mem_Ô _)) hx
      fun hQ ↦ by simp [hQ]
  have h_moved : IsAdmissibleCombination (fun z ↦ V.finHeisenbergOp z V.vacElem) A ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k)) (ϑ.Q = ∅) 1
      (V.ω (1, g) (pointDatumY ϑ k)) :=
    ((D.isAdmissibleCombination_pointDatumY ϑ k _).map (V.ω (1, g)).toLinearMap).bind 1 1 h_term
      (mul_one _).dvd fun _ ↦ by simp
  rw [h_act]
  exact h_moved.smul hc_int fun _ ↦ hc_size

/-- Let `ϑ` be a tame character of `U(1)(𝔸)`, with tame part supported on the finite set of places
`ϑ.Q`, and let `q = ϑ.normQ` be the product of the norms of these places. Let every point `y k` of
the unitary group of `Y k = D.spaceY k` be integral away from `q`. The product `arrowProduct` of the
data `translatedPointDatumY ϑ y k` on `Hom(Y k, Y (k + 1))` and `translatedPointDatumY ϑ y (k + 1)`
on `Hom(Y (k + 1), Y (k + 2))` lies on `Hom(Y (k + 1), (Y k)⁻ ⊕ Y (k + 2))`. It is a finite
combination of translates of the vacuum by matrices that become integral away from `q` after
multiplication by `D.piM` on the rows of `Y k` and by its conjugate on those of `Y (k + 2)`. The
coefficients become integral away from `q` after multiplication by the numbers of matrices modulo
`D.piM` of the two shapes, and if `ϑ.Q` is empty the absolute sum of their images under any
automorphism of `ℂ` is at most `1`. -/
lemma isAdmissibleCombination_arrowProduct_translatedPointDatumY (ϑ : D.TameChar)
    {y : ∀ k : ℕ, Gf D.E (D.Y k)}
    (hy : ∀ k : ℕ, y k ∈ localLevel (D.Y k) {w : FinPlace D.E | ↑ϑ.normQ ∉ w.asIdeal}) (k : ℕ) :
    IsAdmissibleCombination
      (fun z : (D.Y k ⊕ D.Y (k + 2)) × D.Y (k + 1) → 𝔸f D.E ↦
        ((D.spaceY (k + 1)).hom (flipSum (D.spaceY k) (D.spaceY (k + 2)))).finHeisenbergOp z
          (vacElem ((D.spaceY (k + 1)).hom (flipSum (D.spaceY k) (D.spaceY (k + 2))))))
      (weightedTranslations ϑ.normQ fun r : (D.Y k ⊕ D.Y (k + 2)) × D.Y (k + 1) ↦
        selfOrConj (algebraMap (𝓞 D.E) (Ô D.E) D.piM) r.1)
      ϑ.normQ
      (absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 1) × D.Y k) *
        absNorm (span {D.piM}) ^ Fintype.card (D.Y (k + 2) × D.Y (k + 1)))
      (ϑ.Q = ∅) 1
      (arrowProduct (translatedPointDatumY ϑ y k : 𝒮 ((D.spaceY k).hom (D.spaceY (k + 1))))
        (translatedPointDatumY ϑ y (k + 1) : 𝒮 ((D.spaceY (k + 1)).hom (D.spaceY (k + 2))))) := by
  -- The product is bilinear and takes two translated vacua to a root of unity times a third.
  have h_bilinear := (D.isAdmissibleCombination_translatedPointDatumY ϑ hy k).map_bilinear
    arrowProduct.toLinearMap₁₂ (D.isAdmissibleCombination_translatedPointDatumY ϑ hy (k + 1))
  rw [abs_one, mul_one] at h_bilinear
  exact h_bilinear.of_eq_isOfFinOrder_smul fun _ ⟨hx, hx'⟩ ↦
    exists_arrowProduct_eq_smul_finHeisenbergOp (β := algebraMap _ (Ô D.E) D.piM) _ _ _ hx hx'

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.UnfoldingStages
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Grading end GRHReadable.New.Grading
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.TensorChain end GRHReadable.New.TensorChain
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Unfolding the chain of lifts: double lifts and the functions of the unfolding

A double theta integral over two definite unitary groups is a coefficient of the composite of two
lifts. Two unfolding steps give the double lift of the finite evaluation. Starting from `𝒲_φ`, each
unfolding step then gives an equivariant function on the next group `R_j`. Their supports are
bounded when the source form is ramified.

## Main definitions and results

* `New.Seesaw.DoubleLiftData.exists_integral_constTermAtStringMap_mul_eq`: take the product of two
  constant terms. Integrate it over the Bessel subgroup `New.Grading.besselGroup` of `Y'`, and over
  that of `Y` against an equivariant function `W`. The result is an integral over the unitary group
  of `X`. Its integrand is `W` times a constant times a theta integral over the unitary group of
  `X'`. The theta integral is of the datum translated by `New.Seesaw.stackedStringMap` and cut down
  along `New.Seesaw.DoubleLiftData.splitting`.
* `New.Data.unfoldStage`: the function `𝒲_{k+1}` that the first `k + 1` unfolding steps leave;
  `New.Data.exists_unfoldStage_eq_algFormCoeff` evaluates it after each double lift.
* `New.Data.hasLatticeBounds_of_unfoldStage_ne_zero`: the support lemma, in terms of graded
  lattices.

Notions from other files:
* `New.Grading`: A presentation of a hermitian space as a definite part `X` (grade 0) plus a string
  of `s` graded basis vectors; `Y.inclX` embeds the unitary group of `X`.
* `New.Seesaw.DoubleLiftData`: For gradings `Y, Y', Y''` of `V, V', V''`, it identifies the
  grade-zero part of V⁻ ⊕ V'' with X⁻ ⊕ X'' plus hyperbolic planes.
* `New.Space.Splitting.zeroTerm`: For a splitting with frames `i`, `k`, the map that sends a datum f
  to y ↦ the mean of f(i y + k b) over adelic vectors b modulo rational ones.
* `New.Seesaw.flipSum`: For hermitian spaces V and V'', the orthogonal sum V⁻ ⊕ V'' of V with its
  form negated and V''.
* `New.Seesaw.stackedStringMap`: The adelic map (T*, T') from V' to V⁻ ⊕ V'', where
  `T = Y.stringMap Y'` and `T' = Y'.stringMap Y''`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See
`Lib.Weil.CompactLift.DefiniteThetaLift` for sources.
-/

/-!
## Two unfolding steps and the double lift of the finite evaluation

Notation as in `New.UpperBound.Seesaw.EdgePairEvaluation`. `D : New.Seesaw.DoubleLiftData X'' q Y Y'
Y''` describes three graded spaces `V, V', V''` with definite parts. `New.Seesaw.arrowProduct` joins
data on `Hom (V, V')` and `Hom (V', V'')`, and `New.Seesaw.tripleWeil` is the joint Weil action.
`New.stdSpace E X` is the standard definite space on `X`, and `(stdSpace E X).quotMeasure`
integrates over its unitary group modulo rational points. `New.Grading.constTermAtStringMap` is the
constant term at the map `Y.stringMap Y'` along maps of positive degree. `New.algFormCoeff 1 t φ` is
the coefficient of an algebraic form `φ` at a linear form `t`.
-/

/-! ## The functions produced by the unfolding -/

namespace New.Data

open scoped _root_.Pointwise

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Function _root_.Function _root_.UniqueFactorizationMonoid _root_.Multiset _root_.IsDedekindDomain.HeightOneSpectrum _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space _root_.GRHReadable.New.Grading _root_.GRHReadable.New.stdLattice _root_.GRHReadable.New.Rows _root_.Prod _root_.GRHReadable.New.Modulus _root_.ProbabilityTheory _root_.GRHReadable.New.TensorChain
variable {P : Parameters} {D : Data P}

section Stages

variable (ϑ : D.TameChar) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
  (ξ : ∀ k : ℕ, GInf D.E (D.signsY k)) (y : ∀ k : ℕ, Gf D.E (D.Y k))

/-- Elements of the levels at `Y_k` and `Y_{k+1}` fix the datum `pointDatumY ϑ k` of lift `k + 1` of
the lower chain. -/
lemma liftWeilFin_pointDatumY (k : ℕ) {u : Gf D.E (D.Y k)} {u' : Gf D.E (D.Y (k + 1))}
    (hu : u ∈ levelY ϑ k) (hu' : u' ∈ levelY ϑ (k + 1)) :
    liftWeilFin (D.chainChar ϑ (k + 1)) (u, u') (pointDatumY ϑ k) = pointDatumY ϑ k := by
  -- `u` and `u'` reduce to 1 at every place of the level, so the factor in the action is 1.
  obtain ⟨hu_int, hu_red⟩ := mem_levelOf.1 hu
  obtain ⟨hu'_int, hu'_red⟩ := mem_levelOf.1 hu'
  ext1
  simpa using! thetaKernelY_omega_pointDatumY_eq_smul ϑ k hu_red hu'_red fun _ ↦
    (Matrix.mul_one _).symm

/-- If `z`, conjugated by `y (j + 1)`, lies in the level `levelY ϑ (j + 1)`, then `(1, z)` fixes the
translated datum `translatedPointDatumY ϑ y j` of lift `j + 1` under the finite Weil representation
`liftWeilFin` with the character `D.chainChar ϑ (j + 1)`. -/
lemma liftWeilFin_translatedPointDatumY (j : ℕ) {z : Gf D.E (D.Y (j + 1))}
    (hz : (y (j + 1))⁻¹ * (z * y (j + 1)) ∈ levelY ϑ (j + 1)) :
    liftWeilFin (D.chainChar ϑ (j + 1)) (1, z) (translatedPointDatumY ϑ y j) =
      translatedPointDatumY ϑ y j := by
  have h_conj : (1, z) * (y j, y (j + 1)) =
      (y j, y (j + 1)) * (1, (y (j + 1))⁻¹ * (z * y (j + 1))) := by simp
  rw [translatedPointDatumY, ← Module.End.mul_apply, ← map_mul, h_conj, map_mul,
    Module.End.mul_apply,
    liftWeilFin_pointDatumY ϑ _ (one_mem _) hz]

/-- The modulus `D.twistModulus ϑ 1` is the product of the chosen places and the places of `ϑ.Q`.
The finite datum `pointDatumY ϑ k` on `Hom(Y_k, Y_{k+1})` is the indicator function of the inclusion
matrix modulo it, and the vacuum at the other places. This datum is fixed by the Heisenberg
translation `finHeisenbergOp` by the generator of the modulus times any integral vector `x`. -/
lemma finHeisenbergOp_generator_smul_pointDatumY (k : ℕ) {x : D.Y (k + 1) × D.Y k → 𝔸f D.E}
    (hx : x ∈ stdLattice D.E (D.Y (k + 1) × D.Y k)) :
    finHeisenbergOp ((D.spaceY k).hom (D.spaceY (k + 1))) ((D.twistModulus ϑ 1).generator.val • x)
      (pointDatumY ϑ k).val = (pointDatumY ϑ k).val := by
  set 𝔪 : Modulus D.E := D.twistModulus ϑ 1
  -- The datum is a combination of translates `finHeisenbergOp t vacElem` of the vacuum, with
  -- `star 𝔪.generator • t` integral.
  obtain ⟨c, hc, h_sum⟩ : IsAdmissibleCombination
      (fun t : D.Y (k + 1) × D.Y k → 𝔸f D.E ↦
        finHeisenbergOp ((D.spaceY k).hom (D.spaceY (k + 1))) t
          ((D.spaceY k).hom (D.spaceY (k + 1))).vacElem)
      (translations (D.Y (k + 1) × D.Y k) 1 (star 𝔪.generator.val)) 1 _ _ 0 (pointDatumY ϑ k).val :=
    isAdmissibleCombination_schrodingerOp_of_reduction _ _ (g := 0) (hg := by simp)
      (hΨ_int := by simp [ite_mem, Pi.single_apply]) (hΨ_size := id) (huv := projOn_vacElem _)
      (d := ⟨𝔪.generator.val, 𝔪.generator_mem⟩)
      (hd := by simp [𝔪, reduction_eq_zero_iff_generator_inv_mul_mem])
  rw [h_sum, map_finsuppSum]
  refine Finsupp.sum_congr fun t ht ↦ ?_
  have h_int : star 𝔪.generator.val • t ∈ stdLattice D.E (D.Y (k + 1) × D.Y k) := fun i ↦
    mem_Ô.mpr (hc.support_subset t ht i · (mod_cast Ideal.one_notMem _))
  -- So the translation by `𝔪.generator • x` commutes with the one by `t`, and it fixes the vacuum.
  have h_comm : stdLattice.selfDualAddChar D.E (𝔪.generator.val * star t ⬝ᵥ x) = 1 := by
    simpa using mem_stdLattice_iff_selfDualAddChar.mp hx (star 𝔪.generator.val • t) h_int
  simp [finHeisenbergOp_comm _ (_ • x), h_comm,
    finHeisenbergOp_vacElem (smul_mem_stdLattice 𝔪.generator_mem hx)]

end Stages

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.SeesawIdentity
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Grading end GRHReadable.New.Grading
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.TensorChain end GRHReadable.New.TensorChain
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The seesaw identity and the top of the chain

On the definite space `Y_m`, the integral of a matrix coefficient of a form on `X_m` against a form
on `Y_m` is a multiple of the inner product with the restricted form. To prove the seesaw identity,
we pair `Θ_ξ 𝒫 φ` with a form on `Y_m` and move the Bessel period up the lower chain, one lift at a
time. Each outer integral is a real integral times a weighted sum over the classes `Ω_j`. What
remains is the upper chain for the tensor `φ_ξ`, a multiple of which is the glued tensor of a chain
datum.

Notions from other files:
* `D.spaceY j`, `D.FormY j`: the space `Y_j` of the lower chain and the forms on its unitary group.
* `liftY ϑ j`, `lowerChainUpTo ϑ j`: the theta lift from `Y_j` to `Y_(j+1)` with twist `ϑ`,
  normalised by the index of its level, and the composite of the first `j` lifts.
* `D.poincareAt g t`: the Poincaré map `𝒫` from forms on `X_0` to forms on `Y_0`.
* `Grading`, `unfoldStage`: a grading of a space, with its Bessel group `R`, and the function `𝒲`
  that is left after some steps of unfolding.
* `cutPoints ϑ j`, `cutSum`: the classes `Ω_j` of the finite variables and the weighted sum over
  them.

In the notation of the comments the subscript `ξ` of `Θ_ξ`, `J_ξ` and `φ_ξ` stands for the twist
`ϑ`: `Θ_ξ = lowerChainUpTo ϑ`, `J_ξ(Y_j) = levelY ϑ j`. A `ξ` by itself is the tuple of real parts
of the outer variables. The lattice stabiliser `stdLevel` is written `J°`, and the index
`stdLevelIndex J` is `[J° : J]`. A tame character `ϑ` is an automorphic character of `U(1)` of
weight `0` with a finite set `ϑ.Q` of places (its modulus) outside which its tame part is trivial;
it is a twist if the tame part is nontrivial at every place of `ϑ.Q`. The chosen places, those
dividing `D.piM`, are fixed by the data `D` and do not depend on `ϑ`.

## Relation to the literature

For ramified source forms φ and every twist, the restricted definite chain of lifts of φ, with data
of controlled support and denominators, is a non-zero constant, free of φ and the twist, times the
indefinite chain of lifts of the Poincaré series of φ. The transfer of a Bessel or Fourier–Jacobi
period under one theta lift is known, locally and globally. Related work: B. Wang, Global theta
lifting and periods associated to nilpotent orbits, 2025; Gomez–Zhu, Local theta lifting of
generalized Whittaker models, 2014; Gan–Ichino, The Gross–Prasad conjecture and local theta
correspondence, 2016.

Each period in the seesaw unfolding is a constant times a finite sum over cosets of a small level,
weighted by reciprocals of stabiliser indices that divide powers of the norm of the twist's
conductor. So the coefficients of the definite chain get no new denominators away from the
conductor. Related work: Gross, Algebraic modular forms, 1999; Hsieh–Namikawa, Bessel periods and
non-vanishing of Yoshida lifts modulo a prime, 2015; X. Zhang, Non-vanishing mod p of theta lifts
for (O(2n+1), Mp(4n)), 2022.
-/

noncomputable section

/-! ## Restriction to the definite space `Y_m` at the top of the chain -/

section TopStage

open _root_.GRHReadable.New _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Grading _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

namespace New.Data
variable {P : Parameters} {D : Data P} {M : ℕ}

/-- The restriction from the forms `D.FormX M` on `X_m` to the forms `D.FormY M` of the lower chain
on `Y_m`: it is `D.restrictToY`, read in automorphic forms. The index `m` is written as any number
`M` equal to it. -/
noncomputable def restrictToFormY (hM : D.m = M) : D.FormX M →ₗ[ℂ] D.FormY M := by
  subst hM
  exact (toAlgForm _ D.isHCParam_paramY).symm.toLinearMap ∘ₗ D.restrictToY

/-- Let `M = m`, the number of lifts. For every linear form `t` on the values of forms on `X_m`
there is a constant `C` as follows. Let `x` be a form on `Y_m`, `ψ` one on `X_m` and `F` a function
on `G_m = U(Y_m)`, whose signs at infinity are `D.signsY M`. The last grading `D.lastGrading hM`
identifies `Y_m` with the standard definite space on `D.InitIndex M`, the `n_m - 1` basis indices of
`X_m` other than the last, and `inclX` is the resulting map of unitary groups. Suppose that at the
image of `k` under `inclX` the value of `F` is the coefficient `t (ψ (diag (k, 1)))`. Then the
integral of `F` times the conjugate of `x` over `[G_m]` is `C` times `⟨x, res ψ⟩`, where `res` is
`restrictToFormY`. -/
lemma exists_integral_eq_mul_inner_restrictToFormY (hM : D.m = M)
    (t : (WeylIndex (D.X M) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
    ∃ C : ℂ, ∀ (x : D.FormY M) {ψ : D.FormX M} {F : New.G D.E (D.signsY M) → ℂ}
      (_hF : ∀ k : New.G D.E (1 : D.InitIndex M → ℤˣ), F ((D.lastGrading hM).inclX k) =
        algFormCoeff 1 t ψ (.blockEmb (e := .refl (D.InitIndex M ⊕ Unit)) Sum.elim_one_one.symm
          (k, 1))),
      ∫ g : New.G D.E (D.signsY M), (F * star x.val) g ∂(D.lastGrading hM).ratBessel.quotMeasure =
        C * inner ℂ x (restrictToFormY hM ψ) := by
  subst hM
  have hs : D.signsY D.m = 1 := D.isStd_spaceY_last.signs_eq_one
  have hw : IsHCParam D.columnsY (D.lastEntry D.m) (D.paramY D.m) := D.isHCParam_paramY
  -- The integral over `[G_m]` of an automorphic function made from the highest vector against the
  -- matrix coefficient `h ↦ t (ψ (diag (h, 1)))` is `C` times a mean over the finite points.
  obtain ⟨C, hC⟩ := integral_algFormCoeff_blockEmb (D.spaceY D.m) (by simp [hs])
    D.isBranchingMap_branching.spans t
    (highestVector D.columnsY (D.paramY D.m))
  let c : ℂ := ∏ τ, New.Φ τ (star ↑D.piN) ^ D.branchExponent τ
  refine ⟨C * card (WeylIndex (D.Y D.m) D.columnsY) * c, fun x ψ F hF ↦ ?_⟩
  -- `x̄` is the pairing of its algebraic form `xAlg` with the translates of the highest vector.
  let xAlg : AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m) := toAlgForm _ hw x
  have h_conj (a : GInf D.E (D.signsY D.m)) (g : Gf D.E (D.Y D.m)) : star (x.1 (a, g)) =
      gramForm (xAlg.1 g) (conjWeylRep D.columnsY (D.lastEntry D.m) a
        (highestVector D.columnsY (D.paramY D.m))) := by
    rw [← star_ofAlgForm hs, ofAlgForm_toAlgForm]
  -- `avg` is the common mean over the finite points of both sides.
  let avg : ℂ := classIntegral stdRatPoints (stdLevel D.E (D.Y D.m)) fun h ↦
    gramForm (xAlg.1 h) (D.branching.map (↑) *ᵥ ψ.1 (D.borderU h))
  -- `Y_m` is standard and its last grading has no isotropic vectors split off: so `hF` describes
  -- `F` at every point, after relabelling along `D.lastIndexEquiv`, and the Bessel subgroup is the
  -- whole group.
  have hF' (g : New.G D.E (D.signsY D.m)) : F g = algFormCoeff 1 t ψ (New.G.blockEmb (s₂ := 1)
      (e := D.lastIndexEquiv.sumCongr (.refl Unit)) (by simp [hs]) (g, 1)) := by
    convert hF (.reindex D.lastIndexEquiv (by rw [hs]; rfl) g)
    · -- `inclX` of the relabelled point is `g`: they have the same matrix in rational coordinates.
      apply (D.spaceY _).isEmbedding_ratCoordMatrix.2
      -- '↓' rewrites `ratCoordMatrix` of `inclX` before its arguments are unfolded.
      simp [← ext_iff, lastGrading, ↓ratCoordMatrix_inclX, ratCoordMatrix_eq, IsStd.point_eq_one]
    · exact New.G.ext_adeleMatrix (by simp [← ext_iff, New.G.blockEmb])
  have hΓ : (lastGrading rfl).ratBessel = (D.spaceY D.m).Γ :=
    inf_eq_left.2 fun g _ ↦ by simp [mem_besselGroup_iff, lastGrading]
  have h_left : ∫ g, F g * star (x.1 g) ∂(D.spaceY D.m).quotMeasure = C * avg := by
    simp_rw [mul_comm (F _), hF']
    refine (hC ψ (star x.1) 1 (fun g ↦ gramForm (xAlg.1 g)) (stdLevel D.E (D.Y D.m))
      x.2.conj.toIsAutomorphic h_conj).trans ?_
    -- The index of `stdLevel` in itself is `1`, and `D.borderU h` is the point `diag (h, 1)`.
    have h_index : stdLevelIndex (stdLevel D.E (D.Y D.m)) = 1 := by simp
    rw [h_index, Nat.cast_one, div_one]
    rfl
  -- The inner product is the mean divided by the dimension, and `D.restrictToY` is the branching
  -- map divided by `c`.
  have h_right : inner ℂ x (restrictToFormY rfl ψ) =
      (card (WeylIndex (D.Y D.m) D.columnsY) : ℂ)⁻¹ * (c⁻¹ * avg) := by
    refine (integral_mul_eq_classIntegral hw (stdLevel D.E (D.Y D.m)) x.2.conj.toIsAutomorphic _
      h_conj).trans ?_
    simp [restrictToY, c, avg]
  rw [hΓ, h_right]
  simp only [Pi.mul_apply, Pi.star_apply, h_left]
  have hc : c ≠ 0 := by simp [c, Finset.prod_ne_zero_iff, zpow_ne_zero]
  have h_card : (card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
  field_simp

end New.Data

end TopStage

section SeesawTheorem

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.MulAction
namespace New.Data
open _root_.GRHReadable.New.Seesaw _root_.GRHReadable.New.Space _root_.GRHReadable.New.TensorChain

section Unfolding

variable {P : Parameters} {D : Data P}

/-! ### Iterated unfolding -/

/-- The transposed lift, or descent, from `Y_{j+1}` to `Y_j`, times the index `[J° : J_ξ(Y_j)]`
that normalises the lift `liftY ϑ j`. -/
def transposedLiftY (ϑ : D.TameChar) (j : ℕ) : D.ConjFormY (j + 1) →ₗ[ℂ] D.ConjFormY j :=
  (stdLevelIndex (levelY ϑ j) : ℂ) • formLift (thetaKernelY ϑ j).swap
    (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))
    (star (typeKernel (D.paramY j) (D.signsY j))) (datumY ϑ j)

/-- Lift and descent are transposes of each other. Let `ϑ` be a tame character, which twists both
maps, let `j < m`, and let `f` be a form on `Y_j` and `z` a conjugate form on `Y_(j+1)`. Then the
integral over `[G_(j+1)]` of `z` times the lift `liftY ϑ j f` is the integral over `[G_j]` of the
descent `transposedLiftY ϑ j z` times `f`. Here `G_j` is the unitary group of `Y_j`. -/
lemma integral_mul_liftY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) (z : D.ConjFormY (j + 1))
    (f : D.FormY j) :
    ∫ h : New.G D.E (D.signsY (j + 1)), z h * liftY ϑ j f h ∂(D.spaceY (j + 1)).quotMeasure =
      ∫ g : New.G D.E (D.signsY j), transposedLiftY ϑ j z g * f g ∂(D.spaceY j).quotMeasure := by
  obtain ⟨h_up, h_down⟩ := isArrow_datumY ϑ hj
  calc
    _ = stdLevelIndex (levelY ϑ j) * ∫ h, z h * formLift (thetaKernelY ϑ j) _ _ (datumY ϑ j) f h
        ∂(D.spaceY (j + 1)).quotMeasure := by
      rw [← integral_const_mul]
      congr with h
      have h_lift : liftY ϑ j f h = stdLevelIndex (levelY ϑ j) *
          formLift (thetaKernelY ϑ j) _ _ (datumY ϑ j) f h := rfl
      rw [h_lift, mul_left_comm]
    _ = stdLevelIndex (levelY ϑ j) *
        ∫ g, f g * formLift (thetaKernelY ϑ j).swap _ _ (datumY ϑ j) z g
          ∂(D.spaceY j).quotMeasure := by
      rw [h_up.integral_mul_formLift_swap h_down]
    _ = _ := by
      rw [← integral_const_mul]
      congr with g
      have h_descent : transposedLiftY ϑ j z g = stdLevelIndex (levelY ϑ j) *
          formLift (thetaKernelY ϑ j).swap _ _ (datumY ϑ j) z g := rfl
      rw [h_descent, mul_comm (f g), mul_assoc]

/-- Let `ϑ` be a tame character and `u` an element of its level `levelY ϑ j`: an integral finite
adelic point of `G_j = U(Y_j)` that reduces to `1` at the chosen places and at the places of the
modulus `ϑ.Q`. Let `datumY ϑ j` be the Schwartz function on `Hom(Y_j, Y_(j+1))` that defines the
lift from `Y_j` to `Y_(j+1)`. In the Weil representation of `G_j × G_(j+1)` for this lift, with
characters given by `rankTwist` of `D.chainChar ϑ (j + 1)`, the pair of the point `(1, u)` of `G_j`,
with archimedean part `1` and finite part `u`, and the identity of `G_(j+1)` fixes this datum. -/
lemma twistedPairWeil_datumY_of_mem_levelY (ϑ : D.TameChar) {j : ℕ} {u : Gf D.E (D.Y j)}
    (hu : u ∈ levelY ϑ j) :
    twistedPairWeil (rankTwist (D.chainChar ϑ (j + 1))) ((1, u), 1) (datumY ϑ j) =
      datumY ϑ j := by
  -- The finite part `pointDatumY` of the datum is fixed by `(u, 1)`; the other part is archimedean.
  have h_fin : twistedPairWeil (rankTwist (D.chainChar ϑ (j + 1))) ((1, u), 1)
      (pointDatumY ϑ j).val = (pointDatumY ϑ j).val := by
    -- Both `u` and `1` reduce to `1` at the level places, so the tame characters contribute `1`.
    refine (thetaKernelY_omega_pointDatumY_eq_smul ϑ j (k' := 1) (mem_levelOf.1 hu).2 (map_one _)
      fun _ ↦ (Matrix.mul_one _).symm).trans ?_
    simp
  calc
    _ = ((D.spaceY j).hom (D.spaceY (j + 1))).integrated (Fock.polyVector _ (D.harmonicY j))
        (twistedPairWeil (rankTwist (D.chainChar ϑ (j + 1))) ((1, u), 1) (pointDatumY ϑ j).val) :=
      pairWeil_integrated_fin (k := u) (k' := 1) ..
    _ = datumY ϑ j := by rw [h_fin]

/-! ### The tensor `φ_ξ` and the seesaw identity -/

end Unfolding

end New.Data

end SeesawTheorem

end
end GRHReadable
end


