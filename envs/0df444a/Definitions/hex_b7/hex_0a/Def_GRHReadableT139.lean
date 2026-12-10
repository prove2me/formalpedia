-- Prove2me | Definitions.hex_b7.hex_0a.Def_GRHReadableT139
-- name    : GRHReadableT139
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:42:22.960793+00:00
-- url     : https://prove2.me/theorems/b70a8977-50a0-5611-b7f0-ae1d9a0c3d46
-- title:
--   Definitions bundle GRHReadableT139 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 89 declarations of that development: 34 definitions, 4 inductive types or structures, 2 instances and 49 theorems. The definitions and types are `GRHReadable.New.Filling.remainingTerms`, `GRHReadable.New.Filling.sharedVectors`, `GRHReadable.New.Filling.skewSolution`, `GRHReadable.New.Filling.sourceCols`, `GRHReadable.New.Filling.subspaceDiscWeight`, `GRHReadable.New.Filling.toPlaces`, `GRHReadable.New.Filling.unimodularLattice`, `GRHReadable.New.Floors.IntegralPlace.extendedBesselChar`, `GRHReadable.New.Floors.Place.normFiberMeasure`, `GRHReadable.New.Floors.PlaceData.IntermediateGroup`, `GRHReadable.New.Floors.PlaceData.IntermediateGroup.Cosets`, `GRHReadable.New.Floors.PlaceData.IntermediateGroup.besselVector`, `GRHReadable.New.Floors.PlaceData.IntermediateGroup.massRatio`, `GRHReadable.New.Floors.PlaceData.UnipotentCosets`, `GRHReadable.New.Floors.PlaceData.dyadicShell`, `GRHReadable.New.Floors.PlaceData.fiberPairing`, `GRHReadable.New.Floors.PlaceData.headSumNormSq`, `GRHReadable.New.Floors.PlaceData.idealShell`, `GRHReadable.New.Floors.PlaceData.kloostermanSum`, `GRHReadable.New.Floors.PlaceData.lastEntryDensity`, `GRHReadable.New.Floors.PlaceData.massIntegral`, `GRHReadable.New.Floors.PlaceData.scaledOrbitalIntegral`, `GRHReadable.New.Floors.PlaceData.unfoldedPairing`, `GRHReadable.New.Floors.lastVectorQuadric`, `GRHReadable.New.Floors.middleBasisMatrix`, `GRHReadable.New.GaloisRep.DescendsAt`, `GRHReadable.New.GaloisRep.IsLabelledAt`, `GRHReadable.New.GaloisRep.IsPlaceApart`, `GRHReadable.New.GaloisRep.IsTameExponent`, `GRHReadable.New.HasNonzeroTraceAround`, `GRHReadable.New.InducesPlacePair`, `GRHReadable.New.IsHeckeEigenvector`, `GRHReadable.New.IsLocalMatching`, `GRHReadable.New.IsTransferLevel`, `GRHReadable.New.IsWeakBaseChange`, `GRHReadable.New.QZChar.stepKer`, `GRHReadable.New.QZChar.stepKerInclusion`, `GRHReadable.New.localFormTranslation`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.HeckeEigenforms`, `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms`, `Lib.GaloisRep.BaseChange.CongruenceLevelMatching`, `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer`, `Lib.GaloisRep.BaseChange.TwistedTraceIdentity`, `Lib.GaloisRep.LocalGlobal.LabelCompatibility`, `Lib.GaloisRep.Main.AllRanks`, `Lib.GaloisRep.Main.AttachedRepresentations`, `Lib.GaloisRep.Main.OddRank`, `Lib.GaloisRep.Main.SplitCase`, `Lib.GaloisRep.WeightCongruence`, `Lib.PadicHodge.Characters`, `Lib.PadicHodge.Limit.CrystallineLimit`, `Lib.PadicHodge.Limit.TraceLimit`, `Lib.Weil.Unramified.HeckeTransfer`, `New.Spanning.Frames.BesselVector`, `New.Spanning.Frames.FiberMeasures`, `New.Spanning.Frames.FiniteShells`, `New.Spanning.Frames.TopCorrelation`, `New.Spanning.Frames.TopFloor`, `New.Spanning.MainTerm.FillingLevel`, `New.Spanning.MainTerm.KloostermanSum`, `New.Spanning.RemainingTerms.FrameCount`, `New.Spanning.RemainingTerms.Gain`, `New.Spanning.RemainingTerms.LatticesOfCorank`, `New.Spanning.Unfolding.AmplitudeSums`, `New.Spanning.Unfolding.TermStructure`.
--
--   **Imports.** It imports the bundles `GRHReadableT107`, `GRHReadableT108`, `GRHReadableT109`, `GRHReadableT110`, `GRHReadableT116` and `GRHReadableT117` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT154`, `GRHReadableT156`, `GRHReadableT157` and `GRHReadableT222`; the statements `GRHReadable.New.Filling.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq`, `GRHReadable.New.Filling.IsFillingData.cosetAmplitude_eq_kloostermanSum_smul`, `GRHReadable.New.Filling.IsFillingData.exists_intermediateGroup_norm_floorForm_div_le`, `GRHReadable.New.Filling.IsFillingData.exists_intermediateGroup_places`, `GRHReadable.New.Filling.IsFillingData.exists_scaledSiegelConst_eq_and_massRatio_le`, `GRHReadable.New.Filling.IsFillingData.massIntegral_mul_le_of_relIndex_eq`, `GRHReadable.New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing`, `GRHReadable.New.Filling.IsFillingData.norm_floorForm_div_massRatio_le`, `GRHReadable.New.Filling.sum_sq_norm_integral_extendedBesselChar_conjugate_le`, `GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.integral_lastEntryDensity`, `GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_formMajorant_ne_top`, `GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.sum_lastEntryDensity_nonneg_and_eq_inv_mul_lintegral`, `GRHReadable.New.GaloisRep.Attached.isLabelledAt` and `GRHReadable.New.exists_baseChange_hasLabel`; the proofs of `GRHReadable.New.DescentPair.normSqAt_starProjection_le`, `GRHReadable.New.Filling.AvoidsScalarCosets.amplitudeSum_compl_besselS_eq`, `GRHReadable.New.Filling.IsFillingData.cosetAmplitude_eq_kloostermanSum_smul`, `GRHReadable.New.Filling.IsFillingData.exists_intermediateGroup_norm_floorForm_div_le`, `GRHReadable.New.Filling.IsFillingData.exists_scaledSiegelConst_eq_and_massRatio_le`, `GRHReadable.New.Filling.IsFillingData.massIntegral_mul_le_of_relIndex_eq`, `GRHReadable.New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing`, `GRHReadable.New.Filling.IsFillingData.norm_floorForm_div_massRatio_le`, `GRHReadable.New.Filling.encard_setOf_isNearTermAt_and_le_termLattice_le`, `GRHReadable.New.Filling.exists_isFillingData`, `GRHReadable.New.Filling.linkSecondMoment_isOpenElement_le`, `GRHReadable.New.Filling.sum_discriminant_inv_le`, `GRHReadable.New.Filling.sum_sq_norm_integral_extendedBesselChar_conjugate_le`, `GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.integral_lastEntryDensity`, `GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_formMajorant_ne_top` and `GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.sum_lastEntryDensity_nonneg_and_eq_inv_mul_lintegral`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_20.hex_19.Def_GRHReadableT107
import Definitions.hex_d0.hex_a8.Def_GRHReadableT108
import Definitions.hex_c2.hex_3e.Def_GRHReadableT109
import Definitions.hex_da.hex_1d.Def_GRHReadableT110
import Definitions.hex_47.hex_a4.Def_GRHReadableT116
import Definitions.hex_23.hex_51.Def_GRHReadableT117

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraic forms on definite unitary groups, their pairing and Harish-Chandra parameters

This file studies forms on the definite unitary group of a hermitian space. A weight `(κ, e)`
records, at each infinite place `τ`, the number `κ τ h` of columns of height `h` of a Young diagram
and the power `e τ` of the determinant.

## Main definitions and results

* `New.AlgForm`: functions `φ` on the finite adelic points `New.Gf` with `φ(γ g) = ρ(γ) φ(g)` for
  rational `γ`, where `ρ = New.Space.weightRep`, whose stabiliser under right translation is open;
  `New.algFormRep` is right translation.
* `New.algFormCoeff`, `New.ofAlgForm`: from a form `φ` to the function `(x, g) ↦ L (ρ(x⁻¹) φ(g))`,
  `ρ = New.conjWeylRep`, for any linear form `L` and for the pairing with `New.highestVector`.
* `New.smoothPairing`, `New.smoothPairing_formTranslation`: a pairing B of coefficient vectors
  invariant under `New.Space.weightRep` gives a pairing of forms, by integration over Γ\G_f,
  invariant under G_f.
* `New.IsHCParam.eq_hcParameter`, `New.IsHCParam.exists_decreasingPosition_eq`: the entries of a
  parameter `l` are those of `New.hcParameter`, in the decreasing order of `l`;
  `New.IsHCParam.lowestKType_eq`: the highest weight that `l` determines.
* `New.highestVector_cyclic`: for injective `l w` and signs all 1, the highest vector
  `New.highestVector` of `New.conjWeylRep` is cyclic (`New.span_translate_highestVector_eq_top`),
  and so is its dual (`New.span_gramForm_highestVector_comp_eq_top`).
* `New.IsHCParam.prod_formalDegree`: the product of the formal degrees `New.HCParam.formalDegree` is
  the dimension.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.embFin`: For a space (J, x), the homomorphism U(J)(E) → G_f sending γ to the finite
  part of x^{-1} γ x.
* `New.conjWeylRep`: The complex linear representation of weight (κ, e) of the product over places
  of the unitary groups of signs s, acting by the matrices `New.conjWeylMatrix`.
* `New.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order: at each place `w` the numbers `l w i` are distinct, and each of them is
  `hcParameter κ e (card n) w p` for some position `p < card n`.
* `New.HCParam.dsCoeff`: The function c_λ(g) = Ξ(a, a⁻¹g) of a complex matrix g, with a the block
  diagonal part of g and Ξ the normalised integral `New.HCParam.flenstedJensen`.

## Relation to the literature

Known result: algebraic modular forms on definite unitary groups, their invariant pairing and
Harish-Chandra parameters. Source: B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999).
-/

noncomputable section

namespace New

/-!
## Smooth forms for a group with rational points

Smooth forms for a group `G` with rational points `e : Γ →* G` and a representation `ρ` of `Γ` on
`V`.
-/

/-!
## Algebraic forms and a p-adic gauge of their values

The spaces of algebraic modular forms on the definite unitary group of the sum of `n` norms
(`New.stdSpace`), and the measure of their `p`-adic integrality.

* `New.weylGauge`: the largest `p`-adic size of a coordinate of the translate of a value `ξ` by
  the inverse of a finite adelic point `g`.

Values are coordinate vectors indexed by `New.WeylIndex`, on which matrices over any commutative
ring act by `New.weylRep`.
-/

/-!
## From algebraic forms to functions on the adelic points

* `New.algFormCoeff`, `New.ofAlgForm`: the scalar function on all adelic points of a form.
-/

/-!
## The invariant pairing of smooth algebraic forms

Here V is a definite hermitian space (`New.Space` with all signs 1), and Γ is the image of the
rational unitary group in G_f under `New.Space.embFin`. A weight κ of type `New.Weight` is a pair:
κ.1 counts the columns of each height and κ.2 gives the powers of the determinant.

* `New.Space.forms`: the functions on G_f fixed by an open subgroup under right translation that
  transform on the left by the weight κ representation `New.Space.weightRep`.
* `New.Space.formTranslation`: the action of G_f on forms by right translation.

`New.classIntegral` is the integral over Γ\G_f normalised by vol K₀ = 1, with K₀ = `New.stdLevel`.
-/

section SmoothFormPairing

variable {E : Type} {n : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] (V : Space E n 1) (κ : Weight E)

variable {V κ} {σ : ℂ →+* ℂ} {B : (WeylIndex n κ.1 → ℂ) →ₛₗ[σ] (WeylIndex n κ.1 → ℂ) →ₗ[ℂ] ℂ}

/-- The value of `New.smoothPairing` at two forms is the integral of their pointwise pairing. -/
lemma smoothPairing_apply
    (hB : ∀ (γ : U V.J) (v v' : WeylIndex n κ.1 → ℂ),
      B (V.weightRep κ.1 κ.2 γ v) (V.weightRep κ.1 κ.2 γ v') = B v v')
    (φ φ' : V.forms κ) :
    smoothPairing B hB φ φ' =
      classIntegral V.Γf (stdLevel E n) fun g : Gf E n ↦ B (φ.val g) (φ'.val g) :=
  rfl

attribute [local simp] _root_.GRHReadable.New.pairing_mem_smoothInvariants
/-- The pairing `New.smoothPairing` of forms of weight κ on the definite space V, by a form `B`
invariant under `New.Space.weightRep`, is unchanged when both forms are translated on the right by
the same finite adelic point `a`. -/
lemma smoothPairing_formTranslation
    (hB : ∀ (γ : U V.J) (v v' : WeylIndex n κ.1 → ℂ),
      B (V.weightRep κ.1 κ.2 γ v) (V.weightRep κ.1 κ.2 γ v') = B v v')
    (a : Gf E n) (φ φ' : V.forms κ) :
    smoothPairing B hB (V.formTranslation κ a φ) (V.formTranslation κ a φ') =
      smoothPairing B hB φ φ' := by
  -- The integral over Γ\G_f does not change under right translation of the integrand.
  rw [smoothPairing_apply, smoothPairing_apply]
  exact classIntegral_map_mul_right (.id ℂ) a (pairing_mem_smoothInvariants hB φ φ') fun g ↦ by simp

end SmoothFormPairing

end New

/-!
## Harish-Chandra parameters, formal degrees and dimension

Facts on `New.IsHCParam κ e l`: the vector `l` lists, at each place and in some order, twice the
Harish-Chandra parameter `λ + ρ` of the weight `(κ, e)` of the compact group `U(n)`.
`New.hcParameter` is that vector as a decreasing sequence, and `New.decreasingPosition` is the
position of an index in it.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.HeckeEigenforms
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.HCParam.HasLargeGap.instInnerProductSpaceComplexSubtypeForallGeneralLinearGroupMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.HCParam.HasLargeGap.instNormedAddCommGroupSubtypeForallGeneralLinearGroupComplexMemSubgroupUSignSubmoduleSmoothUDsModule _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraic modular forms: delta forms, unitary translation and spanning by Hecke eigenforms

This file concerns algebraic modular forms. These are functions on a group that transform on the
left by a representation of a group `Γ` embedded in it, and on the right by a character of a level.
`New.levelSpace π K χ` is the space of vectors on which `K` acts through `χ`.

## Main definitions and results

* `New.deltaForm`: the form supported on one double coset, made from a vector. Its values are sums
  over the finite sets `New.transporter` (`New.deltaForm_apply`); `New.classSum_deltaForm` gives the
  class sum of its values under an invariant family of additive maps `W →+ ℂ`.
* `New.freeLevelEquiv`, `New.finrank_levelSpace_smoothFormRep`: at a sufficiently small level, also
  called free (all `New.classAut` trivial), forms are arbitrary families of values, so the dimension
  is the class number times `finrank ℂ W`.
* `New.Space.exists_isUnitary_formTranslation`: right translation `New.Space.formTranslation` on the
  forms `New.Space.forms` of weight `κ` has an invariant positive definite scalar product.
* `New.Space.finite_formTranslation_levelSpace`: the eigenforms of an open level for
  `New.Space.formTranslation` form a finite-dimensional space.
* `New.hasHeckePolyAt_iff`: a form has a Hecke polynomial at a split place exactly when it is
  spherical there and an eigenvector of the Hecke operators there, the polynomial being formed from
  the eigenvalues.
* `New.le_span_isSphericalOff`: a finite-dimensional Hecke-stable space of forms fixed by the
  integral points trivial at `S` is spanned by simultaneous eigenforms.

Notions from other files:
* `New.Space E n ε`: a hermitian space with a point, given by a matrix J over a field E with a CM
  structure (`CMType E`) and x in GL_n(𝔸) with xᴴJx equal to diag(ε) at the infinite places and 1 at
  the finite places; the signs `ε = 1` give the definite spaces.
* `New.Space.forms`: Algebraic modular forms of weight κ on a definite space V: functions f on G_f
  with open right stabiliser and f(γg) = ρ_κ(γ)f(g) for rational γ, ρ_κ = `New.Space.weightRep` for
  a weight κ : `New.Weight E`; values lie in `WeylIndex n κ.1 → ℂ`.
* `New.HasFiniteType Γ K`: `K` is compact and open, `Γ \ G / K` is finite and every group
  `New.classAut Γ K g`, which is `Γ ∩ g K g⁻¹`, is finite.
* `New.classSum Γ K f`: the sum over the classes `c`, with representative `g_c`, of
  `f g_c / #(Γ ∩ g_c K g_c⁻¹)`.

## Relation to the literature

Known result: Finite dimension of spaces of algebraic modular forms and the Hecke eigenforms
spanning them. Related files: `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` and, for congruence
subgroups and level structures, `Lib.Adelic.Unitary.CongruenceLevels`.
-/

/-!
## Algebraic forms of a level: delta forms, values on classes, dimension

Algebraic forms on a group `G` are defined for a homomorphism `e : Γ →* G` (assumed injective from
the delta forms on), a representation `ρ` of `Γ` on a complex vector space `W`, a level `K ≤ G` and
a character `χ` of `K`. They are the vectors of `New.levelSpace` for the representation
`New.smoothFormRep` of `G` by right translation. Each form is a smooth function `φ : G → W`. For an
element `φ` of the subtype `levelSpace (smoothFormRep e ρ) K χ`, `φ.val.val` is the function.
-/

/-! ## Unitarity of right translation and finiteness at open level -/

section FormRepresentation

open _root_.Submodule _root_.GRHReadable.Subgroup _root_.Subgroup _root_.ComplexOrder

namespace New.Space

variable {E n : Type} [Field E] [Fintype n] [DecidableEq n] [CMType E] (V : Space E n 1)
  (κ : Weight E)

/-- For a definite hermitian space `V` and a weight `κ`, the forms of weight `κ` on `V` carry a
sesquilinear form `B` that is positive definite and invariant under right translation by the finite
adelic unitary group (`New.IsUnitary`). -/
lemma exists_isUnitary_formTranslation :
    ∃ B : V.forms κ →ₗ⋆[ℂ] V.forms κ →ₗ[ℂ] ℂ, IsUnitary (V.formTranslation κ) B := by
  -- The inner product is the mean over `Γ \ G_f` of the Gram pairing of the values.
  refine ⟨smoothPairing _ fun _ ↦ gramForm_conjWeylRep _, fun φ hφ ↦ ?_,
    smoothPairing_formTranslation _⟩
  -- Positivity: `f g = ⟨φ g, φ g⟩` is nonnegative and positive at some `g`.
  let f : Gf E n → ℂ := fun g ↦ gramForm (φ.1 g) (φ.1 g)
  obtain ⟨hf_left, hf_open⟩ : f ∈ smoothInvariants V.Γf :=
    pairing_mem_smoothInvariants (fun _ ↦ gramForm_conjWeylRep _) φ φ
  obtain ⟨g, hg⟩ : ∃ g : Gf E n, φ.1 g ≠ 0 := Function.ne_iff.1 fun h ↦ hφ (Subtype.ext h)
  have hf_nonneg : ∀ g : Gf E n, 0 ≤ f g := by simp [f, gramForm, weylGramOver_posDef.posSemidef]
  have hf_pos : 0 < f g := by simp [f, gramForm, weylGramOver_posDef.dotProduct_mulVec_pos hg]
  -- The mean is a positive multiple of the class sum at the level `rightStabilizer f ⊓ stdLevel`
  -- fixing `f`.
  have : HasFiniteType V.Γf (rightStabilizer f ⊓ stdLevel E n) :=
    .of_le inf_le_right (hf_open.and isOpen_stdLevel)
  have h_sum : 0 < classSum V.Γf (rightStabilizer f ⊓ stdLevel E n) f :=
    classSum_pos hf_nonneg ((apply_doubleCoset_out hf_left inf_le_left g).trans_gt hf_pos)
  change 0 < classIntegral V.Γf (stdLevel E n) f
  exact smul_pos (by positivity [isCompact_stdLevel.relIndex_ne_zero hf_open]) h_sum

end New.Space

end FormRepresentation

/-!
## Hecke polynomials and spanning by eigenforms for forms spherical off a finite set

The forms here live on a definite unitary space and have maximal level off a finite set `S`.

`New.Gf` is the finite adelic unitary group, `New.stdLevel` its integral points,
`New.maxCompactAt n w` those supported at `w, w̄`, `New.Gf.trivialOn n S` the elements trivial at
`S`.

* `New.exists_inf_trivialOn_le`: an open subgroup contains the integral points trivial at some
  finite set `S`, which avoids each `w, w̄` for which the subgroup contains `maxCompactAt n w`.
-/

namespace New

open _root_.Submodule _root_.GRHReadable.New.Gf

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

variable {V : Space E n 1} {κ : Weight E} {S : Finset (FinPlace E)} {f : V.forms κ} {w : FinPlace E}

/-- Let `V` be a definite hermitian space, `κ` a weight, `S` a finite set of finite places and `M` a
finite-dimensional space of forms of weight `κ` on `V`. Suppose that the integral points trivial at
`S` (`stdLevel E n ⊓ trivialOn n S`) fix `M` pointwise, and that `M` is stable under the Hecke
operators `T_{w,j} = heckeSplit _ hw j` at all split `w` with `w, w̄ ∉ S`. Then `M` is spanned by
its elements f with `IsSphericalOff S f P` for some `P`: f is nonzero, fixed by
`stdLevel E n ⊓ trivialOn n S`, and has a Hecke polynomial `P w` at each such `w`. -/
lemma le_span_isSphericalOff (M : Submodule ℂ (V.forms κ))
    (h_level : M ≤ levelSpace (V.formTranslation κ) (stdLevel E n ⊓ trivialOn n S) 1)
    [Module.Finite ℂ M]
    (h_hecke : ∀ (w : FinPlace E) (hw : w.IsSplit), w ∉ S → star w ∉ S →
      ∀ j : ℕ, ∀ f ∈ M, heckeSplit (V.formTranslation κ) hw j f ∈ M) :
    M ≤ span ℂ {f ∈ M | ∃ P : FinPlace E → Polynomial ℂ, IsSphericalOff S f.val P} := by
  -- Right translation is unitary for an inner product `B`, so the spectral theorem applies at the
  -- set `T` of split places `w` with `w, w̄ ∉ S`: `M` is spanned by joint eigenvectors.
  obtain ⟨B, hB⟩ := V.exists_isUnitary_formTranslation κ
  let T : Set (FinPlace E) := {w | w.IsSplit ∧ w ∉ S ∧ star w ∉ S}
  have h_star : ∀ w ∈ T, star w ∈ T :=
    fun w ⟨hw, hS, hS_star⟩ ↦ ⟨hw.star, hS_star, by rwa [star_star]⟩
  have h_span : M ≤ span ℂ {f ∈ M | ∃ t : FinPlace E → ℕ → ℂ, ∀ w ∈ T, ∀ (hw : w.IsSplit) (j : ℕ),
      heckeSplit (V.formTranslation κ) hw j f = t w j • f} :=
    hB.le_span_joint_eigenvectors (fun w hw ↦ hw.left) h_star
      (fun w ⟨_, hS, hS_star⟩ ↦ h_level.trans (levelSpace_le_sphericalAt hS hS_star))
      fun w ⟨_, hS, hS_star⟩ hw ↦ h_hecke w hw hS hS_star
  refine h_span.trans (span_le.2 ?_)
  -- A nonzero joint eigenvector has at `w` the Hecke polynomial formed from its eigenvalues.
  rintro f ⟨hf, t, h_eigen⟩
  obtain rfl | hf_ne := eq_or_ne f 0
  · exact zero_mem _
  have h_fixed : ∀ k ∈ stdLevel E n ⊓ trivialOn n S, rightRegular ℂ (Gf E n) _ k f.val = f.val :=
    fun k hk ↦ by simpa using congrArg Subtype.val (h_level hf ⟨k, hk⟩)
  have h_poly (w : FinPlace E) (hw : star w ≠ w) (hS : w ∉ S) (hS_star : star w ∉ S) :
      HasHeckePolyAt f.val w hw (heckePoly w.q (Fintype.card n) (t w)) :=
    (hasHeckePolyAt_iff hw).2 ⟨levelSpace_le_sphericalAt hS hS_star (h_level hf), t w, rfl,
      h_eigen w ⟨hw, hS, hS_star⟩ hw⟩
  exact subset_span ⟨hf, _, by simpa using hf_ne, h_fixed, h_poly⟩

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.CongruenceLevelMatching
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E']
  [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} (hσ : σ ≠ 1)
  {μ : (𝔸f E)ˣ →* ℂˣ} [hμ : IsStep (E := E) E' μ] {f : E →+* E}

omit [CMType E] [CMType E'] in
/-- If `σ` moves the place `u`, then `σ` is not in the inertia group of `u`. -/
lemma notMem_inertia_of_comap_ne {u : FinPlace E'} (h_moved : u.comap σ ≠ u) :
    σ ∉ u.asIdeal.inertia Gal(E'/E) := by
  -- If `σ` were trivial modulo `u`, then `x` and `σ • x` would lie in `u` together.
  refine fun h_inertia ↦ h_moved ?_
  ext x
  have h_diff : RingOfIntegers.mapRingHom (σ : E' →+* E') x - x ∈ u.asIdeal := h_inertia x
  simpa using u.asIdeal.add_mem_iff_right (b := x) h_diff

end New

end BaseChangeLevel
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.TwistedTraceIdentity
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instGermClassAnalyticAtComplex _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.ThetaTori.thetaNorm_zero _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.HasFiniteType end GRHReadable.New.HasFiniteType
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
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

section TwistedTraceSum

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.LinearMap _root_.GRHReadable.New.Variety _root_.DoubleCoset _root_.GRHReadable.New.HasFiniteType _root_.GRHReadable.Finset _root_.Finset

variable {E n : Type} [Field E] [New.CMType E] [Fintype n] [DecidableEq n]
  (V : New.Space E n 1) (κ : New.Weight E)

/-- The `L`-fixed forms of weight `κ` on `V`, seen as functions on `Gf E n`, are the functions that
are equivariant for `ρ = V.weightRep κ.fst κ.snd` (`ψ (V.embFin γ * g) = ρ γ (ψ g)`) and right
invariant under the open subgroup `L`. The factor `Submodule.pi ∅ ⊥` (no vanishing condition) is
the form in which `New.trace_eq_weighted_sum` takes this space. -/
lemma New.Space.range_domRestrict_levelSpace_eq_coindV_inf {L : Subgroup (Gf E n)}
    (hL_open : L.IsOpen) :
    LinearMap.range ((V.forms κ).subtype.domRestrict (levelSpace (V.formTranslation κ) L)) =
      (V.weightRep κ.fst κ.snd).coindV V.embFin ⊓ Submodule.pi (∅ : Set (Gf E n)) ⊥ ⊓
        levelSpace (rightRegular ℂ (Gf E n) (WeylIndex n κ.fst → ℂ)) L := by
  refine le_antisymm ?_ fun F hF ↦ ?_
  · rintro _ ⟨⟨⟨ψ, hψ_smooth, hψ_equivariant⟩, hψ_fixed⟩, rfl⟩
    exact ⟨⟨hψ_equivariant, by simp⟩, fun k ↦ congrArg Subtype.val (hψ_fixed k)⟩
  · obtain ⟨⟨hF_equivariant, _⟩, hF_fixed⟩ := hF
    exact ⟨⟨⟨F, mem_smoothFunctions_of_eigen _ hL_open hF_fixed, hF_equivariant⟩,
        fun k ↦ Subtype.ext (hF_fixed k)⟩, rfl⟩

/-- Twisted trace formula on a definite space `V`. Let `σ` be an automorphism of `Gf E n` with
continuous inverse, `L ≤ K ≤ stdLevel E n` with `L` open and `σ`-stable, `τ` a lift of `σ` to the
rational unitary group along `j = V.embFin`, and `s * ρ γ = ρ (τ γ) * s` for
`ρ = V.weightRep κ.fst κ.snd`. Then `ψ ↦ s ∘ ψ ∘ σ⁻¹` preserves forms and `L`-fixed forms, and for
some `c ≠ 0` the trace of each Hecke operator `T` of `φ` at level `L` composed with it is a sample
sum of weight `c` over pairs. -/
lemma New.Space.isSampleTotal_twisted_trace {K L : Subgroup (Gf E n)} (σ : Gf E n ≃* Gf E n)
    (hσ_cont : Continuous σ.symm) (hK : K ≤ stdLevel E n) (hL : L ≤ K) (hL_open : L.IsOpen)
    (hσ : L.comap σ = L) (τ : U V.J ≃* U V.J) :
    let j := V.embFin
    let ρ := V.weightRep κ.fst κ.snd
    (∀ γ : U V.J, j (τ γ) = σ (j γ)) →
    ∀ s : (WeylIndex n κ.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.fst → ℂ,
      (∀ γ : U V.J, s * ρ γ = ρ (τ γ) * s) →
      ∃ c ≠ (0 : ℂ), ∃ (h : ∀ x ∈ V.forms κ,
        (s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm) x ∈ V.forms κ)
        (h' : ∀ x ∈ levelSpace (V.formTranslation κ) L,
          ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm).restrict h)
            x ∈ levelSpace (V.formTranslation κ) L),
        ∀ {φ : Gf E n → ℂ} {T : Module.End ℂ (levelSpace (V.formTranslation κ) L)},
        IsOperatorOf (V.formTranslation κ) L T φ →
        IsSampleTotal
          -- the moves from the pair `p` to the pair `q`
          (fun p q : Gf E n × U V.J ↦
            {g : U V.J | q.fst⁻¹ * j g * p.fst ∈ K ∧ g⁻¹ * q.snd * τ g = p.snd})
          -- the term of a pair
          (fun y : Gf E n × U V.J ↦
            φ (y.fst⁻¹ * j y.snd * σ y.fst) * (ρ y.snd * s).trace ℂ (WeylIndex n κ.fst → ℂ)) c
          -- the trace of `T` composed with `ψ ↦ s ∘ ψ ∘ σ⁻¹`
          ((T *
              ((s.compLeft (Gf E n) ∘ₗ funLeft ℂ (WeylIndex n κ.fst → ℂ) σ.symm).restrict
                h).restrict h').trace ℂ (levelSpace (V.formTranslation κ) L)) := by
  classical
  -- The twist preserves forms and `L`-fixed forms by the two lemmas above. By
  -- `trace_eq_weighted_sum` the trace is a sum over the classes `i` of `Γ \ G / L`, with weights
  -- `1 / #classAut`, and over `γ`. The pairs `(i.out, γ)` with nonzero term form the sample; the
  -- moves from it to a given pair are counted by transporters, whose weighted number is
  -- `c = [K : L]`.
  intro j ρ hτ s hs
  have hK_fin : HasFiniteType V.Γf K := V.hasFiniteType_of_isLevel.of_le hK (isOpen_mono hL hL_open)
  have hL_fin : HasFiniteType V.Γf L := hK_fin.of_le hL hL_open
  refine ⟨L.relIndex K, Nat.cast_ne_zero.2 (hK_fin.isCompact.relIndex_ne_zero hL_open),
    fun ψ hψ ↦ V.compLeft_comp_funLeft_mem_forms κ σ hσ_cont τ hτ s hs hψ,
    fun ψ hψ ↦ V.restrict_compLeft_comp_funLeft_mem_levelSpace κ σ hσ s _ hψ, ?_⟩
  rintro φ T ⟨a, rfl, hT⟩
  -- the transporter `S J g h` is the finite set of rational `γ` with `g⁻¹ * j γ * h ∈ J` (`hS`);
  -- it has `#(classAut V.Γf J g)` elements if `Γ g J = Γ h J` and is empty otherwise (`h_card`)
  have h_transporter (J : Subgroup (Gf E n)) [HasFiniteType V.Γf J] (g h : Gf E n) :
      ∃ S : Finset (U V.J), (∀ γ : U V.J, γ ∈ S ↔ V.embFin γ ∈ V.Γf ∧ g⁻¹ * V.embFin γ * h ∈ J) ∧
        #S = if DoubleCoset.mk V.Γf J g = DoubleCoset.mk V.Γf J h then
          Nat.card (classAut V.Γf J g) else 0 :=
    exists_transporter V.Γf Fact.out .rfl J g h
  choose S hS h_card using h_transporter
  let wt (i : DoubleCoset.Quotient V.Γf L) : ℂ := ((Nat.card (classAut V.Γf L i.out) : ℚ)⁻¹ : ℚ)
  -- `cosetFn L a` lives on finitely many cosets `q`, and each is met by finitely many `γ`
  have h_fin (x : Gf E n) :
      (fun γ : U V.J ↦ cosetFn L a (x⁻¹ * j γ * σ x) *
        (ρ γ * s).trace ℂ (WeylIndex n κ.fst → ℂ)).HasFiniteSupport := by
    refine .mul_left ((cosetFn L a).hasFiniteSupport.preimage' fun q _ ↦
      .ofFinset (S L (x * q.out) (σ x)) ?_) _
    simp [j, hS, mul_assoc, ← QuotientGroup.eq, eq_comm]
  refine ⟨∑ i, ∑ γ ∈ (h_fin i.out).toFinset, .single (i.out, γ) (wt i), ?_, ?_⟩
  · -- apply `trace_eq_weighted_sum` to the forms of level `L`, seen as functions on the group
    refine (trace_eq_weighted_sum (e := j) (ρ := ρ) (s := s) (D := ∅) (a := a)
      (domRestrict (Submodule.subtype _) _) (Subtype.val_injective.comp Subtype.val_injective)
      (V.range_domRestrict_levelSpace_eq_coindV_inf κ hL_open) (fun i ↦ i.out) wt
      (fun i g ↦ S L g i.out)
      -- the side condition stays inline, since it elaborates only against the expected type that
      -- `trace_eq_weighted_sum` supplies
      (by simp [j, hS, mul_assoc]) (by simp) (fun g _ ↦ ?_) σ hσ fun ψ ↦ ?_).2.trans ?_
    · -- at level `L` the weighted number of transporters is `1`
      simpa [wt] using V.sum_inv_card_classAut_mul_card_eq_relIndex le_rfl (S L) (h_card L) g
    · -- `T` acts on the `L`-fixed forms through the group ring element `a`
      have h_T_val (v : levelSpace (V.formTranslation κ) L) :
          ((T v : V.forms κ) : Gf E n → WeylIndex n κ.fst → ℂ) =
            ((V.formTranslation κ).asAlgebraHom a v : V.forms κ) :=
        congrArg Subtype.val (hT v)
      -- `using!`: the twist of `ψ` is `g ↦ s (ψ (σ⁻¹ g))` only by unfolding `restrict`
      simpa [-map_mul, asAlgebraHom_eq_sum_support] using! h_T_val _
    · -- reindex by `τ`, using `hτ` and `hs`
      have h_reindex (x : Gf E n) :
          ∑ᶠ γ : U V.J, cosetFn L a (x⁻¹ * j (τ γ) * σ x) *
              (ρ (τ γ) * s).trace ℂ (WeylIndex n κ.fst → ℂ) =
            ∑ γ ∈ (h_fin x).toFinset,
              cosetFn L a (x⁻¹ * j γ * σ x) * (ρ γ * s).trace ℂ (WeylIndex n κ.fst → ℂ) :=
        (finsum_comp _ τ.bijective).trans (finsum_eq_sum _ (h_fin x))
      simp [j, ρ, ← hτ, hs, h_reindex, mul_sum]
  · -- sort the transporter from `x` to `y` by the second coordinate `g⁻¹ * δ * τ g`
    rintro ⟨y, δ⟩ hy
    have h_fibre (x : Gf E n) : #(S K y x) =
        ∑ γ ∈ (h_fin x).toFinset, #{g ∈ S K y x | g⁻¹ * δ * τ g = γ} := by
      exact card_eq_sum_card_fiberwise fun g hg ↦ (h_fin x).mem_toFinset.2
        (hy (x, g⁻¹ * δ * τ g) g ⟨((hS K y x g).mp hg).right, rfl⟩)
    -- `↓`: `h_fibre` must rewrite the card before `← Set.ncard_coe_finset` turns it into an ncard
    calc _ = ∑ i, wt i * (#(S K y i.out) : ℂ) := by
          simp [j, hS, mul_sum, ← Set.ncard_coe_finset, ↓h_fibre]
      _ = L.relIndex K := V.sum_inv_card_classAut_mul_card_eq_relIndex hL (S K) (h_card K) y

end TwistedTraceSum

/-!
## Base change of weights and twisted characters at the norm

A weight `κ` (`New.Weight`) is a Young diagram `κ.fst` and a power `κ.snd` of the determinant at
each infinite place, and `New.Space.weightRep` is the representation of the rational unitary
group that it defines.
-/

section BaseChangeWeight

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField.ComplexEmbedding _root_.ComplexConjugate _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.Matrix.Module _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.RingHom _root_.RingHom _root_.Equiv _root_.GRHReadable.Function _root_.Function

variable {E E' n : Type} [Field E] [Field E'] [Algebra E E'] [IsGalois E E'] [Fintype n]
    {σ : Gal(E'/E)}

/-- Twisted characters of a base changed weight. For `E'/E` Galois of prime degree `p` with
compatible CM types and `σ ≠ 1` in its Galois group, let `ω` apply `σ` to entries and `ρ` be the
representation of the base change of `κ`. Some `s` satisfies `s * ρ δ = ρ (ω δ) * s`, and when the
twisted norm `δ * ω δ * ⋯ * ω^[p - 1] δ` is the image `j γ` of `γ` over `E`, the trace of `s * ρ δ`
is the character of `κ` at `γ`. -/
lemma New.exists_trace_mul_weightRep_eq_of_twistedNorm_eq [DecidableEq n] (hσ : σ ≠ 1)
    [hp : Fact (finrank E E').Prime] [CMType E] [hCM : CMTypeOver E E'] (κ : Weight E) :
    let j : U (1 : Matrix n n E) →* U (1 : Matrix n n E') :=
      U.map (algebraMap E E') (map_star_CM (algebraMap E E')) (map_one (algebraMap E E').mapMatrix)
    let ω : U (1 : Matrix n n E') →* U (1 : Matrix n n E') := U.mapEnd (map_star_CM σ)
    let ρ : Representation ℂ (U (stdSpace E' n).J) (WeylIndex n κ.baseChange.fst → ℂ) :=
      (stdSpace E' n).weightRep κ.baseChange.fst κ.baseChange.snd
    ∃ s : (WeylIndex n κ.baseChange.fst → ℂ) →ₗ[ℂ] WeylIndex n κ.baseChange.fst → ℂ,
      -- (a) `s` intertwines `ρ` and its twist by `σ`
      (∀ δ : U (stdSpace E' n).J, s * ρ δ = ρ (ω δ) * s) ∧
      -- (b) the twisted character at `δ` is the character of the weight at the norm of `δ`
      ∀ (δ : U (1 : Matrix n n E')) (γ : U (1 : Matrix n n E)),
        twistedNorm ω (Module.finrank E E') δ = j γ →
        (s * ρ δ).trace ℂ (WeylIndex n κ.baseChange.fst → ℂ) =
          ((stdSpace E n).weightRep κ.fst κ.snd γ).trace ℂ (WeylIndex n κ.fst → ℂ) := by
  -- The places of `E'` are pairs (power of `σ`, place of `E`), so `ρ` is the tensor product of the
  -- twists `G l` of the weight `κ` by `σ ^ l`. The operator `s` rotates the factors, and the trace
  -- of `s * ρ δ` is a sum over cycles, the trace of the product of the `G l δ`.
  obtain ⟨k, hE⟩ : ∃ k : ℕ, finrank E E' = k + 1 := Nat.exists_eq_add_one.2 hp.out.pos
  intro j ω ρ
  -- `φ v` extends `(Φ v).comp conj` to `E'`; so does `(Φ u).comp conj` for `u` above `v`.
  let φ (v : InfinitePlace E) : E' →+* ℂ := lift E' ((Φ v).comp conj)
  have h_agree (u : InfinitePlace E') : (φ (u.comap (algebraMap E E'))).comp (algebraMap E E') =
      ((Φ u).comp conj).comp (algebraMap E E') := by
    have hΦ : ∀ x : E, Φ u (algebraMap E E' x) = Φ (u.comap (algebraMap E E')) x := by
      simpa [RingHom.ext_iff] using hCM.eq_chosen_iff (Φ u)
    ext x
    simp [φ, hΦ, starRingEnd_apply (R := E), starRingEnd_apply (R := E')]
  -- Two embeddings that agree on `E` differ by a power of `σ`: `(Φ u).comp conj = φ v ∘ σ ^ i u`.
  have h_pow_bij : Bijective fun l : Fin (k + 1) ↦ σ ^ (l : ℕ) := by
    simpa [← hE] using bijective_pow_of_ne_one_of_prime_finrank hσ
  have h_exists (u : InfinitePlace E') : ∃ l : Fin (k + 1),
      (φ (u.comap (algebraMap E E'))).comp ((σ ^ (l : ℕ) : Gal(E'/E)) : E' →+* E') =
        (Φ u).comp conj :=
    (AlgEquiv.symm_bijective.comp h_pow_bij).surjective.exists.mp
      (exists_comp_symm_eq_of_comp_eq _ _ (h_agree u))
  choose i hi using h_exists
  -- `u ↦ (i u, v)` is injective, so bijective by counting: the infinite places are unramified.
  have h_unram : IsUnramifiedAtInfinitePlaces E E' := ⟨by simp [InfinitePlace.IsUnramified]⟩
  have h_bij : Bijective fun u ↦
      (⟨i u, u.comap (algebraMap E E')⟩ : Σ _ : Fin (k + 1), InfinitePlace E) := by
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · -- equal pairs give `(Φ u).comp conj = (Φ u').comp conj` by `hi`; cancel `conj`, then `mk_Φ`
      intro u u' h_pair
      grind [mk_Φ, cancel_right, surjective]
    · simp [mul_comm, hE, h_unram.card_infinitePlace]
  let e : InfinitePlace E' ≃ Σ _ : Fin (k + 1), InfinitePlace E := ofBijective _ h_bij
  -- A basis index of `ρ` is a family of `k + 1` basis indices of the weight `κ`.
  let A : WeylIndex n (κ.baseChange : Weight E').fst ≃ (Fin (k + 1) → WeylIndex n κ.fst) :=
    .trans (.symm (.piCongrLeft' _ e.symm)) (.piCurry _)
  -- `G l` is the weight `κ` at the embeddings `φ v ∘ σ ^ l`.
  let G (l : ℕ) : GL n E' →* Matrix (WeylIndex n κ.fst) (WeylIndex n κ.fst) ℂ :=
    (weylRep κ.fst κ.snd).comp (.pi fun v ↦ GeneralLinearGroup.map ((φ v).comp (σ ^ l).toRingHom))
  have h_G_succ (l : ℕ) (δ : U (1 : Matrix n n E')) : G l (ω δ) = G (l + 1) δ := rfl
  have h_tensor (δ : U (1 : Matrix n n E')) :
      ρ δ = toLin' (of fun a b ↦ ∏ l : Fin (k + 1), G l δ (A a l) (A b l)) := by
    refine (LinearMap.ext (stdSpace_weightRep_apply δ)).trans (congrArg _ (ext ?_))
    -- Schur matrices and determinants are products over the places, reindexed by `e`; the two
    -- sides then agree entrywise by the definitions of `e`, `A` and `κ.baseChange`.
    simp [A.forall_congr_left, ← hi, G, weylRep, schur_apply_eq_prod (Φ := InfinitePlace _),
      prod_smul, ← Fintype.prod_sigma', ← e.prod_comp]
    exact fun _ _ ↦ rfl
  have h_norm (m : ℕ) (δ : U (1 : Matrix n n E')) :
      twistedNorm ω (m + 1) δ = δ * twistedNorm ω m (ω δ) := by simp [twistedNorm]
  -- Summing over the inner vertices of a cycle multiplies the matrices.
  have h_cycle (m : ℕ) (δ : U (1 : Matrix n n E'))
      (M : Matrix (WeylIndex n κ.fst) (WeylIndex n κ.fst) ℂ) :
      trace (M * G 0 ((twistedNorm ω m (ω δ) : U (1 : Matrix n n E')) : GL n E')) =
        ∑ x : Fin (m + 1) → WeylIndex n κ.fst,
          M (x (last m)) (x 0) * ∏ l : Fin m, G (l + 1) δ (x l.castSucc) (x l.succ) := by
    induction m generalizing δ M with
    | zero =>
      simp [twistedNorm, trace, reindex_equiv (consEquiv _), Fintype.sum_prod_type_right,
        univ_eq_empty]
    | succ m ih =>
      -- Use `ih` for `ω δ` and `M * G 0 (ω δ)`; by definition `G l (ω δ) = G (l + 1) δ`.
      simp [h_norm, ← (consEquiv fun _ : Fin (m + 2) ↦ _).sum_comp, ← mul_assoc, mul_apply, sum_mul,
        Fintype.sum_prod_type_right, prod_univ_succ, ih]
      rfl
  -- `s` permutes the basis by rotating the index `Fin (k + 1)`.
  refine ⟨(submatrix 1 (A.trans ((finRotate _).piCongrLeft' _)) A).toLin',
    fun (δ : U (1 : Matrix n n E')) ↦ ?_, fun δ γ h_norm_eq ↦ ?_⟩
  · -- Rotate the product; the last factor returns to the first because `σ ^ (k + 1) = 1`.
    simp_rw [h_tensor, End.mul_eq_comp, ← toLin'_mul, mul_submatrix_one, one_submatrix_mul]
    refine congrArg _ (ext fun a b ↦ (Equiv.prod_comp (finRotate _) _).symm.trans ?_)
    simp only [h_G_succ]
    simp [G, val_add, ← hE, ← IsGalois.card_aut_eq_finrank]
  · -- Both traces are the sum of `h_cycle` for `M = G 0 δ`.
    have h_char : ((stdSpace E n).weightRep κ.fst κ.snd γ).trace ℂ (WeylIndex n κ.fst → ℂ) =
        trace (G 0 (j γ)) := by
      simp [LinearMap.ext (g := toLin' _) (stdSpace_weightRep_apply γ), G, φ, j, U.map, weylRep,
        Units.smul_def, comp_def]
    -- by `h_norm_eq`, `j γ = δ * twistedNorm ω k (ω δ)`
    rw [h_char, ← h_norm_eq, hE, h_norm, Subgroup.coe_mul, (G 0).map_mul, h_cycle k δ (G 0 δ)]
    -- the trace of `s * ρ δ` unfolds to the same cycle sum
    simp_rw [h_tensor, End.mul_eq_comp, ← toLin'_mul, trace_toLin'_eq, one_submatrix_mul]
    simp [trace, ← A.symm.sum_comp, prod_univ_succ, ← cycleRange_last]

end BaseChangeWeight

/-!
## The twisted trace identity for matching pairs

Conventions: `New.galoisGf σ` is the action of `σ` on `New.Gf E' n`, `New.baseChangeGf` the
inclusion of `New.Gf E n` into `New.Gf E' n`, and `New.IsMatchingPair` the matching condition
between a function `f` over `E` and a function `φ` over `E'` (on `New.Gf E' n`, written `U 1`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.PrimeDegreeTransfer
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-- `f'` is a weak base change of `f` off the set `Z` of places of `E`: `Z` is finite, and for every
place `w` of `E` outside `Z ∪ Z̄` and every place `u` of `E'` above `w`,
* if `w` is unramified in the step (`New.IsStepUnramifiedAt`) and `f` is spherical at `w`, then
`f'` is spherical at `u`;
* if `w` is matched (`New.IsMatched`: `μ` is trivial on `E_w^×`, and each place above `w` has the
  norm of `w` and is moved by every `σ ≠ 1`) and split, then for every Hecke polynomial `P` of `f`
  at `w` (`New.HasHeckePolyAt`) the place `u` is split and `P` is a Hecke polynomial of `f'` at
  `u`. -/
def IsWeakBaseChange (μ : (𝔸f E)ˣ →* ℂˣ) {M M' : Type} (Z : Set (FinPlace E))
    (f : Gf E n → M → ℂ) (f' : Gf E' n → M' → ℂ) : Prop :=
  Z.Finite ∧ ∀ w : FinPlace E, w ∉ Z.conjClosure → ∀ u : FinPlace E', u.below E = w →
    (IsStepUnramifiedAt E' μ w → f ∈ sphericalAt (rightRegular ℂ (Gf E n) (M → ℂ)) w →
      f' ∈ sphericalAt (rightRegular ℂ (Gf E' n) (M' → ℂ)) u) ∧
    (IsMatched E' μ w → ∀ (hw : w.IsSplit) (P : Polynomial ℂ), HasHeckePolyAt f w hw P →
      ∃ hu : u.IsSplit, HasHeckePolyAt f' u hu P)

/-- Matching local data above a set `Z` of places of `E`, for groups `G`, `G'` mapped into the
finite adelic unitary groups over `E` and `E'` by `a`, `a'`. There are `σ ≠ 1` in `Gal(E'/E)` and
retractions `r`, `r'` (`New.IsLocalRetraction`: `a` lands in the elements supported on `Z ∪ Z̄`,
`r ∘ a = id`, and the kernel of `r` is the elements trivial on `Z`; likewise for `a'`, `r'` and the
places of `E'` above `Z`) such that
* each `F j` is bi-invariant under `L`, and each `F' j` under `L'`;
* `Z` is finite, and `L'` is stable under `σ` (through `r'`);
* the preimage of `L'` in `Gf E' n` is open, and its preimage under base change is the preimage
  of `L` in `Gf E n`;
* some level `K` between the preimage of `L'` and the integral level above `Z` has split
  `σ`-cocycles (`New.CocyclesSplit`), and for `j ∈ P` the pair `(F j ∘ r, F' j ∘ r')` matches above
  `Z` at level `K`. -/
def IsLocalMatching (μ : (𝔸f E)ˣ →* ℂˣ) (Z : Set (FinPlace E)) {G G' J : Type*} [Group G]
    [Group G'] (a : G →* Gf E n) (a' : G' →* Gf E' n) (L : Subgroup G) (L' : Subgroup G')
    (P : Set J) (F : J → G → ℂ) (F' : J → G' → ℂ) : Prop :=
  ∃ σ ≠ (1 : Gal(E'/E)), ∃ (r : Gf E n →* G) (r' : Gf E' n →* G'),
    ((∀ j : J, IsHeckeFunction L (F j) ∧ IsHeckeFunction L' (F' j)) ∧
      IsLocalRetraction a r Z ∧
      IsLocalRetraction a' r' (placesAbove E' Z) ∧
      Z.Finite ∧
      ∀ k : Gf E' n, r' (galoisGf σ k) ∈ L' ↔ r' k ∈ L') ∧
    (L'.comap r').comap baseChangeGf = L.comap r ∧
    (L'.comap r').IsOpen ∧
    ∃ K ∈ Icc (L'.comap r') (localLevel n (placesAbove E' Z)),
      CocyclesSplit (finrank E E') (idem (placesAbove E' Z)) K (galoisGf σ) ∧
      P ⊆ {j : J | IsMatchingPairAbove σ μ Z K (F j ∘ r) (F' j ∘ r')}

variable {μ : (𝔸f E)ˣ →* ℂˣ}

section LocalOperators

variable {G M ι : Type*} [Group G] [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ G M)

/-- `T` has non-zero trace on `Y ⊓ W` for every subrepresentation `W` containing `f` such that
`Y ⊓ W` is finite-dimensional and preserved by `T`. -/
def HasNonzeroTraceAround (T : Module.End ℂ M) (Y : Submodule ℂ M) (f : M) : Prop :=
  ∀ W : Subrepresentation ρ, f ∈ W → Module.Finite ℂ ↥(Y ⊓ W.toSubmodule) →
    ∀ h_maps : ∀ x ∈ Y ⊓ W.toSubmodule, T x ∈ Y ⊓ W.toSubmodule,
      (T.restrict h_maps).trace ℂ ↥(Y ⊓ W.toSubmodule) ≠ 0

/-- `g` is fixed by `L`, and the Hecke operator of each `F i` multiplies it by `θ i`. The vector
`g` may be zero. -/
structure IsHeckeEigenvector (L : Subgroup G) (F : ι → G → ℂ) (θ : ι → ℂ) (g : M) : Prop where
  /-- `g` is fixed by `L`. -/
  mem_levelSpace : g ∈ levelSpace ρ L
  /-- The operator of `F i` multiplies `g` by `θ i`. -/
  heckeFun_apply (i : ι) : heckeFun ρ L (F i) g = θ i • g

end LocalOperators

/-- A group `G` with a map `a` to the finite adelic unitary group acts on the forms of weight `κ`
by right translation through `a`. -/
noncomputable abbrev localFormTranslation (κ : Weight E) {G : Type*} [Group G]
    (a : G →* Gf E n) : Representation ℂ G ((stdSpace E n).forms κ) :=
  ((stdSpace E n).formTranslation κ).comp a

/-- A non-zero function `f` is an eigenform (`New.IsEigenform`) as soon as it has a Hecke polynomial
at every split place `w` outside `S` at which the open subgroup `H` contains the maximal compact
subgroup, provided almost all places are outside `S`. -/
lemma exists_isEigenform_of_hasHeckePolyAt [HasPrimitiveRoot5040 E] {n M : Type} [Fintype n]
    [DecidableEq n] {f : Gf E n → M → ℂ} (hf : f ≠ 0) {H : Subgroup (Gf E n)} (hH : H.IsOpen)
    {S : Set (FinPlace E)} (hS : ∀ᶠ w : FinPlace E in cofinite, w ∉ S)
    (h_poly : ∀ (w : FinPlace E) (hw : w.IsSplit), w ∉ S → maxCompactAt n w ≤ H →
      ∃ P : Polynomial ℂ, HasHeckePolyAt f w hw P) :
    ∃ P : FinPlace E → Polynomial ℂ, IsEigenform f P := by
  have h_exists (w : FinPlace E) : ∃ P : Polynomial ℂ,
      ∀ hw : w.IsSplit, w ∉ S → maxCompactAt n w ≤ H → HasHeckePolyAt f w hw P := by
    by_cases hw : w.IsSplit ∧ w ∉ S ∧ maxCompactAt n w ≤ H
    · obtain ⟨h_split, h_off, h_max⟩ := hw
      exact (h_poly w h_split h_off h_max).imp fun P hP _ _ _ ↦ hP
    · exact ⟨0, fun h_split h_off h_max ↦ absurd ⟨h_split, h_off, h_max⟩ hw⟩
  choose P hP using h_exists
  have h_eventually : ∀ᶠ w : FinPlace E in cofinite,
      w.q.Prime → ∃ hw : star w ≠ w, HasHeckePolyAt f w hw (P w) := by
    filter_upwards [eventually_maxCompactAt_le hH, hS] with w h_max h_off h_prime
    exact ⟨isSplit_of_q_prime h_prime, hP w (isSplit_of_q_prime h_prime) h_off h_max⟩
  exact ⟨P, hf, h_eventually⟩

/-- Let `g` be trivial on `Z`. If its image over `E'` lies in the level `m` at the places not above
`Z`, it lies in the level `m` at all places, since its components above `Z ∪ Z̄` are `1`. -/
lemma baseChangeGf_mem_localLevel_univ {Z : Set (FinPlace E)}
    {m : (u : FinPlace E') → Subgroup (GL n (LocField u))} {g : Gf E n} (g_off : g ∈ trivialOn n Z)
    (g_level : baseChangeGf g ∈ localLevel n (placesAbove E' Z)ᶜ m) :
    baseChangeGf g ∈ localLevel n univ m := by
  refine mem_localLevel.mpr fun u _ ↦ ?_
  by_cases hu : u ∈ placesAbove E' Z
  · -- Above `Z ∪ Z̄` the image has the component of `g` at a place of `Z ∪ Z̄`, which is `1`.
    have hg_below : g.atPlace (u.below E) = 1 := by
      obtain h | h : u.below E ∈ Z ∨ star (u.below E) ∈ Z := by simpa [placesAbove] using hu
      · exact mem_trivialOn.mp g_off _ h
      · exact atPlace_star_eq_one_iff.mp (mem_trivialOn.mp g_off _ h)
    simp [atPlace_baseChangeGf, hg_below]
  · exact mem_localLevel.mp g_level u hu

/-- A matched place (`New.IsMatched`) is unramified in the step (`New.IsStepUnramifiedAt`): some
`σ ≠ 1` moves each place above it, so it is not in the inertia group, and `μ` is trivial on
`E_w^×`. -/
lemma IsMatched.isStepUnramifiedAt [hμ : IsStep (E := E) E' μ]
    {w : FinPlace E} (hw : IsMatched E' μ w) :
    IsStepUnramifiedAt E' μ w := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(E'/E), σ ≠ 1 := hμ.exists_gal_ne_one
  -- `μ` is trivial on `E_w^×`, and every `τ ≠ 1` moves each place above `w`.
  obtain ⟨μ_trivial, h_above⟩ := hw
  rintro u rfl
  obtain ⟨-, h_moved⟩ := h_above u rfl
  exact { exists_notMem_inertia := ⟨σ, notMem_inertia_of_comap_ne (h_moved σ hσ)⟩
          apply_localNorm_eq_one := fun x _hx ↦ μ_trivial (localNorm E u x) }

/-- In prime degree, let `σ ≠ 1` be in the Galois group and let `p` be a property of places of
`E'` that passes from each place `u` to `u.comap σ`. Then `p` passes from `v` to every place `u`
above the same place of `E`. -/
lemma FinPlace.induction_on_comap [IsGalois E E'] [Fact (finrank E E').Prime] {σ : Gal(E'/E)}
    (hσ : σ ≠ 1) {p : FinPlace E' → Prop} (h_comap : ∀ u : FinPlace E', p u → p (u.comap σ))
    {u v : FinPlace E'} (h_below : v.below E = u.below E) (hv : p v) : p u := by
  -- `σ` generates the Galois group, which is transitive on the places above a given place.
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(E'/E), v.comap τ = u := FinPlace.exists_gal_comap_eq h_below
  obtain ⟨i, hi⟩ : ∃ i : Fin (finrank E E'), σ ^ i.val = τ :=
    (bijective_pow_of_ne_one_of_prime_finrank hσ).surjective τ
  have h_pow (k : ℕ) : p (v.comap (σ ^ k : Gal(E'/E))) := by
    induction k with
    | zero => exact hv
    | succ k ih => exact h_comap _ ih
  rw [← hτ, ← hi]
  exact h_pow i.val

/-- Let the operators of the `F j` and the spherical operators at the places `u x` commute on the
finite-dimensional `L`-fixed vectors (`New.IsCommutingHeckeFamily`); let `f` be fixed by
`trivialOn n S ⊓ L`, with eigenvalue `ev y` for the spherical operator `op y`; and inside every
subrepresentation through `f` let the operator of `F j₀` have non-zero trace on the generalised
`θ`-eigenspace of the `F (o i)` (`New.HasNonzeroTraceAround`). Then it has non-zero trace on the
`L`-fixed joint generalised eigenspace for `θ` on the `F (o i)` and `ev` on the `op y`. -/
lemma trace_restrict_heckeFamily_ne_zero_of_hasNonzeroTraceAround {W A : Type*}
    [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (Gf E n) W} [Group A] {a : A →* Gf E n}
    {S : Set (FinPlace E)} {L : Subgroup (Gf E n)} {L₀ : Subgroup A} {J X ι Y : Type*}
    {F : J → A → ℂ} {u : X → FinPlace E} {hu : ∀ x : X, (u x).IsSplit}
    (h_family : IsCommutingHeckeFamily π S a L L₀ F hu) [Module.Finite ℂ (levelSpace π L)]
    {f : W} (hf_fixed : f ∈ levelSpace π (trivialOn n S ⊓ L)) {op : Y → X × ℕ} {ev : Y → ℂ}
    (hf_eigen : ∀ y : Y, f ∈ eigenspace (heckeSplit π (hu (op y).1) (op y).2) (ev y))
    {o : ι → J} {θ : ι → ℂ} {j₀ : J}
    (h_trace : HasNonzeroTraceAround (π.comp a) (heckeFun (π.comp a) L₀ (F j₀))
      (heckeGenEigenspace (π.comp a) L₀ (F ∘ o) θ) f)
    (h_maps : ∀ x ∈ levelSpace π L ⊓ ⨅ i : ι ⊕ Y,
        (heckeFamily π a L₀ F hu (Sum.map o op i)).maxGenEigenspace (Sum.elim θ ev i),
      heckeFamily π a L₀ F hu (.inl j₀) x ∈ levelSpace π L ⊓ ⨅ i : ι ⊕ Y,
        (heckeFamily π a L₀ F hu (Sum.map o op i)).maxGenEigenspace (Sum.elim θ ev i)) :
    LinearMap.trace ℂ _ ((heckeFamily π a L₀ F hu (.inl j₀)).restrict h_maps) ≠ 0 := by
  -- The vectors fixed by the part of `L` trivial on `S` that are generalised eigenvectors of the
  -- spherical operators form a subrepresentation `V` through `f`; the space of the conclusion
  -- is the generalised `θ`-eigenspace inside `V`.
  let V : Submodule ℂ W := levelSpace π (trivialOn n S ⊓ L) ⊓
    ⨅ y : Y, (heckeSplit π (hu (op y).1) (op y).2).maxGenEigenspace (ev y)
  have hf_mem : f ∈ V :=
    ⟨hf_fixed, (mem_iInf _).mpr fun y ↦ eigenspace_le_maxGenEigenspace (hf_eigen y)⟩
  have V_stable : ∀ (k : A), ∀ x ∈ V, π.comp a k x ∈ V := fun k x ⟨hx_fixed, hx_eigen⟩ ↦
    ⟨h_family.apply_mem k x hx_fixed, (mem_iInf _).mpr fun y ↦ mapsTo_maxGenEigenspace_of_comm
      (h_family.commute_heckeSplit k _ _) _ ((mem_iInf _).mp hx_eigen y)⟩
  have h_space : levelSpace π L ⊓ ⨅ i : ι ⊕ Y,
      (heckeFamily π a L₀ F hu (Sum.map o op i)).maxGenEigenspace (Sum.elim θ ev i) =
        heckeGenEigenspace (π.comp a) L₀ (F ∘ o) θ ⊓ V := by
    rw [h_family.levelSpace_eq, iInf_sum, inf_inf_inf_comm]
    rfl
  have h_finite : Module.Finite ℂ ↥(heckeGenEigenspace (π.comp a) L₀ (F ∘ o) θ ⊓ V) :=
    finiteDimensional_of_le ((inf_le_inf inf_le_left inf_le_left).trans h_family.levelSpace_eq.ge)
  revert h_maps
  rw [h_space]
  exact h_trace ⟨V, V_stable⟩ hf_mem h_finite

/-- A form is fixed by `K` under the translation of forms iff its underlying function is fixed by
`K` under right translation of functions. -/
lemma mem_levelSpace_formTranslation_iff {κ : Weight E} {K : Subgroup (Gf E n)}
    {f : (stdSpace E n).forms κ} :
    f ∈ levelSpace ((stdSpace E n).formTranslation κ) K ↔
      f.val ∈ levelSpace (rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)) K := by simp
      [mem_levelSpace, Subtype.ext_iff]

/-- Let `f` be a form of weight `κ` over `E`, `g` a form of weight `κ.baseChange` over `E'`, and
`Z` a finite set of places of `E`. Suppose that for every place `w ∉ Z ∪ Z̄` at which `f` is
spherical: if `w` is unramified in the step, `g` is spherical at every place above `w`
(`h_spherical`); and if `w` is split and matched and `f` has eigenvalue `t i` for the `i`-th
spherical operator at `w`, then `g` has eigenvalue `t i` for the `i`-th spherical operator at
every split place above `w` (`h_eigen`). Then `g` is a weak base change of `f` off `Z`. -/
lemma isWeakBaseChange_of_forall_heckeSplit_eq_smul [hμ : IsStep (E := E) E' μ]
    {κ : Weight E} {f : (stdSpace E n).forms κ}
    {g : (stdSpace E' n).forms κ.baseChange} {Z : Set (FinPlace E)} (hZ : Z.Finite)
    (h_spherical : ∀ w : FinPlace E, w ∉ Z.conjClosure → IsStepUnramifiedAt E' μ w →
      f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w → ∀ u : FinPlace E', u.below E = w →
        g ∈ sphericalAt ((stdSpace E' n).formTranslation κ.baseChange) u)
    (h_eigen : ∀ w : FinPlace E, w ∉ Z.conjClosure → ∀ hw : w.IsSplit, IsMatched E' μ w →
      f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w → ∀ t : ℕ → ℂ,
      (∀ i : ℕ, heckeSplit ((stdSpace E n).formTranslation κ) hw i f = t i • f) →
      ∀ (u : FinPlace E') (hu : u.IsSplit), u.below E = w → ∀ i : ℕ,
        heckeSplit ((stdSpace E' n).formTranslation κ.baseChange) hu i g = t i • g) :
    IsWeakBaseChange μ Z f.val g.val := by
  refine ⟨hZ, fun w hw u hu_below ↦ ⟨fun h_unram hf ↦ ?_, fun h_matched hw_split P hP ↦ ?_⟩⟩
  · exact mem_levelSpace_formTranslation_iff.mp
      (h_spherical w hw h_unram (mem_levelSpace_formTranslation_iff.mpr hf) u hu_below)
  · obtain ⟨hf, t, rfl, ht⟩ := (hasHeckePolyAt_iff hw_split).mp hP
    -- `u` is split because `w` is, and has the same norm as `w` because `w` is matched.
    have hu_split : u.IsSplit :=
      ne_of_apply_ne (FinPlace.below E) (by rwa [below_star, hu_below])
    obtain ⟨-, h_above⟩ := id h_matched
    have h_norm : u.q = w.q := (h_above u hu_below).left
    exact ⟨hu_split, (hasHeckePolyAt_iff hu_split).mpr
      ⟨h_spherical w hw h_matched.isStepUnramifiedAt hf u hu_below, t, by rw [h_norm],
        h_eigen w hw hw_split h_matched hf t ht u hu_split hu_below⟩⟩

/-- Facts about a level `𝓛` over `E'` used in the proof of
`New.exists_isWeakBaseChange_of_matching`, for a form `f` over `E` and sets `Z`, `X` of places of
`E`. The level `𝓛` is `L₁` intersected with the maximal level above the split matched places of
`X` and with a subgroup `C` for the remaining places, and `𝓛 ≤ K₁ ≤ New.stdLevel E' n`; matching
pairs above `Z` have level `K`. -/
structure IsTransferLevel (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ) {κ : Weight E}
    (f : (stdSpace E n).forms κ) (Z X : Set (FinPlace E)) (K L₁ K₁ C 𝓛 : Subgroup (Gf E' n)) :
    Prop where
  /-- `K₁` consists of integral elements. -/
  le_stdLevel : K₁ ≤ stdLevel E' n
  /-- `𝓛` lies in `K₁`. -/
  le : 𝓛 ≤ K₁
  /-- `𝓛` is open. -/
  isOpen : 𝓛.IsOpen
  /-- `𝓛` is stable under `σ`. -/
  comap_galoisGf : 𝓛.comap (galoisGf σ) = 𝓛
  /-- The elements of `K₁` of twisted norm `1` are coboundaries in `K₁`. -/
  exists_coboundary (s : Gf E' n) (hs : s ∈ K₁)
    (hs_norm : twistedNorm (galoisGf σ) (finrank E E') s = 1) : ∃ t ∈ K₁, galoisGf σ t = s⁻¹ * t
  /-- `𝓛` is `L₁`, intersected with the maximal level above `X` and with `C`. -/
  eq_inf : 𝓛 = L₁ ⊓ (localLevel n (placesAbove E' X) ⊓ C)
  /-- Elements supported above `Z ∪ Z̄` lie in the maximal level above `X` and in `C`. -/
  supportedOn_le : supportedOn n (placesAbove E' Z) ≤ localLevel n (placesAbove E' X) ⊓ C
  /-- Elements supported above `X ∪ X̄` lie in `C`. -/
  supportedOn_placesAbove_le : supportedOn n (placesAbove E' X) ≤ C
  /-- The places of `X` are split. -/
  isSplit (w : FinPlace E) (hw : w ∈ X) : w.IsSplit
  /-- The places of `X` are matched. -/
  isMatched (w : FinPlace E) (hw : w ∈ X) : IsMatched E' μ w
  /-- The places of `X` lie off `Z ∪ Z̄`. -/
  notMem_conjClosure (w : FinPlace E) (hw : w ∈ X) : w ∉ Z.conjClosure
  /-- For `w ∈ X`, `𝓛` contains the integral elements supported above `w` and `w̄`. -/
  kf_inf_supportedOn_le (w : FinPlace E) (hw : w ∈ X) {S : Set (FinPlace E')}
    (hS : S ⊆ placesAbove E' {w}) : stdLevel E' n ⊓ supportedOn n S ≤ 𝓛
  /-- A product of a matching pair above `Z` of level `K`, a matching pair above `X` of maximal
  level and the indicator function of `C` is a matching pair of level `K₁`. -/
  isMatchingPair_mul {f₁ f₂ : Gf E n → ℂ} {φ₁ φ₂ : Gf E' n → ℂ}
    (h₁ : IsMatchingPairAbove σ μ Z K f₁ φ₁)
    (h₂ : IsMatchingPairAbove σ μ X (localLevel n (placesAbove E' X)) f₂ φ₂) :
    IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (kerCompNorm E' μ) baseChangeGf K₁
      (f₁ * (f₂ * (indicator C 1 ∘ baseChangeGf (E' := E')))) (φ₁ * (φ₂ * indicator C 1))
  /-- `f` is fixed by the elements of `𝓛` over `E` that are trivial on `Z`. -/
  mem_levelSpace :
    f ∈ levelSpace ((stdSpace E n).formTranslation κ) (trivialOn n Z ⊓ 𝓛.comap baseChangeGf)
  /-- For a place `w` off `Z ∪ Z̄` that is unramified in the step and at which `f` is spherical,
  `𝓛` contains the integral elements supported above `w` and `w̄`. -/
  kf_inf_supportedOn_le_of_mem_sphericalAt (w : FinPlace E) (hw : w ∉ Z.conjClosure)
    (hw_unram : IsStepUnramifiedAt E' μ w)
    (hf : f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w) {S : Set (FinPlace E')}
    (hS : S ⊆ placesAbove E' {w}) : stdLevel E' n ⊓ supportedOn n S ≤ 𝓛
  /-- A split matched place off `Z ∪ Z̄` at which `f` is spherical lies in `X`. -/
  mem_of_isMatched (w : FinPlace E) (hw : w ∉ Z.conjClosure) (hw_split : w.IsSplit)
    (hw_matched : IsMatched E' μ w) (hf : f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w) :
    w ∈ X

section TransferLevel

variable {σ : Gal(E'/E)} {κ : Weight E} {f : (stdSpace E n).forms κ} {Z X : Set (FinPlace E)}
  {K L₁ K₁ C 𝓛 : Subgroup (Gf E' n)}

/-- A place of `E'` above a place of `X` is split. -/
lemma IsTransferLevel.isSplit_of_below_mem
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {u : FinPlace E'} (hu : u.below E ∈ X) :
    u.IsSplit := by
  refine ne_of_apply_ne (FinPlace.below E) ?_
  simpa only [below_star] using h_level.isSplit (u.below E) hu

/-- At a place of `E'` above a place of `X`, `𝓛` contains the maximal compact subgroup. -/
lemma IsTransferLevel.maxCompactAt_le_of_below_mem
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {u : FinPlace E'} (hu : u.below E ∈ X) :
    maxCompactAt n u ≤ 𝓛 := by
  exact h_level.kf_inf_supportedOn_le (u.below E) hu (by simp [placesAbove])

/-- The elements over `E` supported at a place of `X` and its conjugate map into `C`. -/
lemma IsTransferLevel.supportedOn_le_comap
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {w : FinPlace E} (hw : w ∈ X) :
    supportedOn n {w} ≤ C.comap baseChangeGf := by
  exact fun g hg ↦ h_level.supportedOn_placesAbove_le
    (baseChangeGf_mem_supportedOn (supportedOn_mono (singleton_subset_iff.mpr hw) hg))

/-- The elements supported at a place of `E'` above `X` and at its conjugate lie in `C`. -/
lemma IsTransferLevel.supportedOn_le_of_below_mem
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {u : FinPlace E'} (hu : u.below E ∈ X) :
    supportedOn n {u} ≤ C := by
  exact (supportedOn_mono (by simp [placesAbove, hu])).trans h_level.supportedOn_placesAbove_le

/-- Let `G` be a retract at `Z` whose level `L` has preimage the pull-back of `L₁` to `E`, and let
`F j` be `L`-bi-invariant functions with commuting operators. At the pull-back of `𝓛` to `E`, the
operators of the `F j` and the spherical operators at the places of `X` form a commuting family
with a relation to functions, as in `New.exists_isHeckeFunctionRelation`. -/
lemma IsTransferLevel.exists_isCommutingHeckeFamily_comap
    (h_level : IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛) {W G J : Type*} [AddCommGroup W]
    [Module ℂ W] (π : Representation ℂ (Gf E n) W) [Group G] {a : G →* Gf E n} {r : Gf E n →* G}
    {L : Subgroup G} {F : J → G → ℂ} (ha : IsLocalRetraction a r Z)
    (hL : L₁.comap baseChangeGf = L.comap r) (hF : ∀ j : J, IsHeckeFunction L (F j))
    (h_comm : ∀ i j : J, HeckeCommute (π.comp a) L (F i) (F j))
    (hX : ∀ x : X, x.val.IsSplit) :
    ∃ h : IsCommutingHeckeFamily π Z a (𝓛.comap baseChangeGf) L F hX,
      ∃ R : J → End ℂ (levelSpace π (𝓛.comap baseChangeGf)) → (Gf E n → ℂ) → Prop,
        IsHeckeFunctionRelation π a r (𝓛.comap baseChangeGf) L
          ((localLevel n (placesAbove E' X)).comap baseChangeGf) (C.comap baseChangeGf) F hX
          (fun i : J ⊕ X × ℕ ↦ (heckeFamily π a L F hX i).restrict (h.heckeFamily_mem i)) R := by
  have 𝓛_comap : 𝓛.comap baseChangeGf =
      L.comap r ⊓
        ((localLevel n (placesAbove E' X)).comap baseChangeGf ⊓ C.comap baseChangeGf) := by
    rw [h_level.eq_inf, Subgroup.comap_inf, Subgroup.comap_inf, hL]
  have 𝓛_comap_le : 𝓛.comap baseChangeGf ≤ stdLevel E n := fun g hg ↦
    baseChangeGf_mem_stdLevel.mp (h_level.le_stdLevel (h_level.le hg))
  have a_mem (g : G) :
      a g ∈ (localLevel n (placesAbove E' X)).comap baseChangeGf ⊓ C.comap baseChangeGf :=
    h_level.supportedOn_le (baseChangeGf_mem_supportedOn (ha.left g))
  have X_max (x : X) : maxCompactAt n x.val ≤ 𝓛.comap baseChangeGf := fun g hg ↦
    h_level.kf_inf_supportedOn_le x x.property subset_rfl
      (hg.imp baseChangeGf_mem_stdLevel.mpr baseChangeGf_mem_supportedOn)
  exact exists_isHeckeFunctionRelation a r (𝓛.comap baseChangeGf) hX ha 𝓛_comap 𝓛_comap_le a_mem hF
    h_comm (fun x ↦ h_level.notMem_conjClosure x x.property) X_max

end TransferLevel

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Characters
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic avatars of Hecke characters and local conditions for twists and characters

The file constructs the `p`-adic avatar of an algebraic Hecke character of a totally complex field
`K`. This is a continuous character of the absolute Galois group `Γ`, defined after fixing
`ι : ℂ ≃ ℚ̄_p`. The file then studies local conditions on a Galois representation `r` at a place `A`
of `Ω`: finite type, good, Hodge–Tate jumps, and polynomials killing an element.

## Main definitions and results

* `New.AlgHeckeChar.avatar`: the continuous character of `Γ` obtained from an algebraic Hecke
  character `(θ, n)` by correcting `ι ∘ θ` at the places above `p`. It is multiplicative in
  `(θ, n)`.
* `New.GaloisRep.localConditions_twist`: how the local conditions `New.GaloisRep.IsFiniteTypeAt`
  (finite type), `New.GaloisRep.IsGoodAt` (unramified, or crystalline above `ℓ`),
  `New.GaloisRep.JumpsRelAt` (Hodge–Tate jumps) and `New.GaloisRep.PolyKillsAt` (a polynomial kills
  an element) behave when a representation is multiplied by a character. It collects the four
  lemmas `IsFiniteTypeAt.twist`, `IsGoodAt.twist`, `JumpsRelAt.twist` and `PolyKillsAt.twist`.
* `New.Period.isPotentiallyCrystalline_of_unramified_char`: take a continuous `p`-adic character `ν`
  of an open subgroup of `G_p`, trivial on inertia near `1`. An algebra on which `ν` acts by scalars
  is potentially crystalline (`IsPotentiallyCrystalline.of_unramified_char`) with the jumps of the
  trivial action (`jump_eq_jump_one_of_unramified_char`). Weil elements act on its Weil–Deligne
  representation through `ν` (`isKilledBy_X_sub_C_of_unramified_char`).
* `New.GaloisRep.localConditions_char_of_finite_image_inertia`: the conditions for a character with
  finite image on inertia, collected from `IsFiniteTypeAt.scalar_of_finite_image_inertia`,
  `hasJumpsAt_zero_of_finite_image_inertia` and `polyKillsAt_X_sub_C_of_finite_image_inertia`.
* `New.GaloisRep.AvatarCompatAt`: local-global compatibility for the ℓ-adic avatar
  `New.AlgHeckeChar.avatar` of an algebraic Hecke character θ of a totally complex field E;
  `New.GaloisRep.AvatarCompatAt.isSphericalAbove_of_unramified` is its consequence where θ is
  unramified.
* `New.GaloisRep.avatarCompatAt_of_type_eq_zero`: it holds at a place w of E if the infinity type
  vanishes at the embeddings over w.

Notions from other files:
* `New.AlgHeckeChar`: The type of algebraic Hecke characters of K: pairs (θ, n) of a character of
  the finite ideles and its infinity type, as in `New.algHeckeChars`.
* `New.Period.IsPotentiallyCrystalline`: the elements of `Bmax ⊗ T` fixed by all `g` near `1`
  (`New.Period.Dpcris`) span `Bmax ⊗ T` over `Bmax`.
* `New.GaloisRep.HasJumpsAt`: For each local datum at `A` with embedding `e`, each `g` in
  `Gal(ℚ̄_ℓ/ℚ_ℓ)` and the embedding `γ` of `ℚ̄_ℓ` in `ℂ_ℓ` given by `g`, the Hodge–Tate jumps of
  `r` at `γ`, with multiplicity, are `J` at the embedding `ι_ℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in `ℂ`.
* `New.Period.IsKilledBy`: `T` is potentially crystalline and the polynomial `P` kills
  `New.Period.linearFrob ρ s k`, the `Bmax`-linear extension of `φ ^ k s ⊗ ρ s` from `Dpcris`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.

## Relation to the literature

Known result: Characters with finite image on inertia are potentially crystalline of weight 0. Only
the potentially unramified case of the theorem on locally algebraic characters is covered, together
with the jumps and the action of Weil elements. The period is a solution of Lang's equation for GL_1
in A_inf with coefficients, and no Lubin–Tate theory is used. Source: B. Conrad, Lifting global
representations with local properties (preprint 2011), Appendix B; J.-P. Serre, Abelian l-adic
representations (1968), III, Appendix.

See also `Lib.ClassField.Avatar.LocalGlobalCompatibility` and
`Lib.PadicHodge.Crystalline.Regularity`.
-/

/-!
## p-adic avatars of algebraic Hecke characters

Let `K` be a totally complex number field with absolute Galois group `Γ`, and fix `ι : ℂ ≃ ℚ̄_p`. An
algebraic Hecke character (`New.AlgHeckeChar`) is a pair `(θ, n)`: a character of the finite ideles
with open kernel (`θ.character` in the code) and integers `n σ` (`θ.infinityType σ`), with
`θ x = ∏ σ, σ x ^ (-n σ)` on `Kˣ`. Correcting `ι ∘ θ` at the places above `p` gives a character that
is trivial on `Kˣ`, so it comes from `Γ` by `New.exists_comp_artinMap`.
-/

/-!
## Local conditions at a place and closure properties of killing polynomials

The local conditions on a representation `r` of `Gal(Ω/E)` at a place `A` of `Ω` used here are:
* `New.GaloisRep.IsFiniteTypeAt`: trivial on inertia near `1` away from `ℓ`, potentially
  crystalline above `ℓ`;
* `New.GaloisRep.IsGoodAt`: unramified away from `ℓ`, crystalline above `ℓ`;
* `New.GaloisRep.PolyKillsAt`: a polynomial kills `r s` away from `ℓ` and, above `ℓ`, kills
  `linearFrob` of each Weil pair `(s, k)`, its action on the Weil–Deligne representation.
-/

/-! ## Local conditions of the twist of a representation by a character -/

/-!
## Potential crystallinity of p-adic characters unramified near 1

Let `Γ` be a topological group and `toGp`, from the instance `𝒥 : OverGp Γ p`, the given
homomorphism from `Γ` to `G_p`. If `toGp` is an open embedding, a continuous `p`-adic character `ν`
of `Γ` that is trivial on inertia near `1` is potentially crystalline. The monoid
`New.Period.FrobGal = ℕ × G_p` acts on `New.Period.Ainf`, the pair `(k, s)` as `φ ^ k s`.
`New.Period.IsWeilPair s k` says that `s` acts on the residue field as `x ↦ x ^ (1 / p ^ k)`.

* `New.Period.exists_unramified_period`: a case of Lang's theorem, a unit `y` of `A_inf ⊗ T`, for a
  finite free `ℤ_p`-algebra `T` and `a ∈ T`, with `φ ^ k s y = y` and `s y = a ^ k y` for every Weil
  pair `(s, k)`, when `1 - a` is nilpotent modulo `p`.
-/

namespace New.Period

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Filter _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Module _root_.Multiplicative _root_.GRHReadable.Ideal _root_.Ideal _root_.Topology _root_.IsScalarTower _root_.GRHReadable.Subgroup _root_.Subgroup _root_.LinearMap _root_.IsAdicComplete _root_.GRHReadable.New.Selmer _root_.PadicComplex

variable {p : ℕ} [ThePrime p] {Γ T : Type*} [Group Γ] [CommRing T]
  [Algebra ℤ_[p] T] [𝒥 : OverGp Γ p] {ν : Γ →* (PadicAlgCl p)ˣ}

attribute [local instance] SMulCommClass.symm

variable [Algebra (PadicAlgCl p) T] [IsScalarTower ℤ_[p] (PadicAlgCl p) T]

variable [TopologicalSpace Γ]

omit [Algebra ℤ_[p] T] [IsScalarTower ℤ_[p] (PadicAlgCl p) T] in
/-- Let `𝒥.toGp` be an open embedding and `ν` a continuous character of `Γ`, trivial on inertia near
`1`. If `ρ` acts on a commutative `ℚ̄_p`-algebra `T` by the scalars `ν g`, then `ρ` has the jumps
(Hodge–Tate weights with multiplicity) of the trivial representation on `T`. -/
lemma jump_eq_jump_one_of_unramified_char (h_emb : IsOpenEmbedding 𝒥.toGp) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1, IsWeilPair (toGp g) 0 → ν g = 1) {ρ : Γ →* End (PadicAlgCl p) T}
    (hρ : ∀ (g : Γ) (x : T), ρ g x = (ν g).val • x) :
    jump ρ = jump (1 : Γ →* End (PadicAlgCl p) T) := by
  obtain ⟨O, y, hy, -, h_near⟩ := exists_period_of_character h_emb hν hν_inertia
  exact jump_eq_jump_one_of_period hρ hy h_near

/-- Let `𝒥.toGp` be an open embedding and `ν` a continuous character of `Γ`, trivial on inertia near
`1`, and let `ρ` act on a commutative `ℚ̄_p`-algebra `T` by the scalars `ν g`. For a Weil pair
`(toGp s, k)`, the polynomial `X - ν s` kills `ρ` at `s` and `k`: `ρ` is potentially crystalline and
`linearFrob ρ s k` is multiplication by `ν s` on `Bmax ⊗ T`. -/
lemma isKilledBy_X_sub_C_of_unramified_char (h_emb : IsOpenEmbedding 𝒥.toGp) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1, IsWeilPair (toGp g) 0 → ν g = 1) {ρ : Γ →* End (PadicAlgCl p) T}
    (hρ : ∀ (g : Γ) (x : T), ρ g x = (ν g).val • x) {s : Γ} {k : ℕ} (hs : IsWeilPair (toGp s) k) :
    IsKilledBy ρ s k (X - C (ν s).val) := by
  -- It is enough to compute `linearFrob` on the elements `(1 ⊗ x) * y`, with `y` the period of
  -- `exists_period_of_character`: they span `Bmax ⊗ T` because `y` is a unit.
  have h_pcr : IsPotentiallyCrystalline ρ := .of_unramified_char h_emb hν hν_inertia hρ
  obtain ⟨O, y, hy, h_weil, h_near⟩ := exists_period_of_character h_emb hν hν_inertia
  -- `φ ^ k s` fixes `y`, and `ρ s` multiplies `x` by `ν s`.
  have h_frob : linearFrob ρ s k = coeffEnd (PadicAlgCl p) T (ν s).val := by
    refine ext_on_range (span_range_one_tmul_mul_eq_top (hy.map (toBmaxTensor T O))) fun x ↦ ?_
    simp [linearFrob_apply h_pcr hs, tensorAction_one_tmul_mul_toBmaxTensor hρ _ s,
      one_tmul_mul_toBmaxTensor_mem_dpcris hρ h_near x, h_weil (toGp s) k hs]
  exact ⟨h_pcr, by simp [h_frob]⟩

end New.Period

/-!
## Local conditions for characters and for avatars with vanishing type

The local conditions `New.GaloisRep.IsFiniteTypeAt`, `New.GaloisRep.IsGoodAt`,
`New.GaloisRep.HasJumpsAt` and `New.GaloisRep.PolyKillsAt` for characters, at a valuation subring A
of Ω over a place w of E.
-/

namespace New.GaloisRep

open _root_.NumberField _root_.Matrix.GeneralLinearGroup _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Period _root_.QuotientGroup _root_.GRHReadable.New.AlgHeckeChar

section FiniteInertiaImage

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E]
  {A : ClosurePlace} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ} {m : Type} [Fintype m] [DecidableEq m]

/-- If a continuous ℓ-adic character μ has finite image on the inertia group of A, then X − μ(s)
kills s for the representation r by the scalar matrices μ(s): it annihilates r(s) off ℓ, and above
ℓ the linearised Frobenius on periods at every Weil pair given by s. -/
lemma polyKillsAt_X_sub_C_of_finite_image_inertia (hμ : Continuous μ)
    (hfin : (μ '' inertiaGroup Gal(Ω/E) A).Finite) (s : Gal(Ω/E)) :
    PolyKillsAt ((scalar m).comp μ) A s (X - C (μ s).val) := by
  refine ⟨fun _ ↦ ?_, fun {L} hs k hk ↦ ?_⟩
  · have h_scalar : ((scalar m).comp μ s).val =
        algebraMap (PadicAlgCl ℓ) (Matrix m m (PadicAlgCl ℓ)) (μ s).val := rfl
    rw [map_sub, aeval_X, aeval_C, h_scalar, sub_self]
  · -- The decomposition group acts by the scalars `μ t`, and `μ` is trivial on inertia near `1`.
    have h_scalar (t : decompGroup Gal(Ω/E) A) (x : m → PadicAlgCl ℓ) :
        decompRep ((scalar m).comp μ) A t x = (μ t).val • x := by simp
    exact isKilledBy_X_sub_C_of_unramified_char (isOpenEmbedding_toGp L)
      hμ.continuousOn.domRestrict (eventually_eq_one_of_isWeilPair_zero hμ hfin) h_scalar hk

end FiniteInertiaImage

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [EmbeddedNumberField E]
  {A : ClosurePlace} {w : FinPlace E} {μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}
  {m : Type} [Fintype m] [DecidableEq m]

/-- If a continuous ℓ-adic character μ has finite image on the inertia group of A, then the
representation of rank one that it defines has the single Hodge–Tate jump 0 along every chart
at A. -/
lemma hasJumpsAt_zero_of_finite_image_inertia [Unique m] (hμ : Continuous μ)
    (hfin : (μ '' inertiaGroup Gal(Ω/E) A).Finite) :
    HasJumpsAt ((scalar m).comp μ) A fun _ : E →+* ℂ ↦ {0} := by
  -- The jumps are those of the trivial action, which has the single jump `0`.
  have h_jump [L : PadicPlaceEmbedding E A ℓ] : jump (decompRep ((scalar m).comp μ) A) =
      jump (1 : decompGroup Gal(Ω/E) A →* Module.End (PadicAlgCl ℓ) (m → PadicAlgCl ℓ)) :=
    jump_eq_jump_one_of_unramified_char (isOpenEmbedding_toGp L) hμ.continuousOn.domRestrict
      (eventually_eq_one_of_isWeilPair_zero hμ hfin) (by simp)
  simp [JumpsRelAt, h_jump, hasJumps_of_cyclotomicGp_zpow 0 _ _]

variable [IsTotallyComplex E] (θ : AlgHeckeChar E)

/-! ### Avatars of algebraic Hecke characters -/

/-- Local-global compatibility `New.GaloisRep.AvatarCompatAt` holds at w for the ℓ-adic avatar r of
an algebraic Hecke character θ of a totally complex E whose exponent n_σ vanishes for every σ with
ισ inducing w (`inducedPrime σ = w`). That is, at every A over w: r is of finite type; its jump at τ
is −n(τ); and for m = 0, 1, each s whose inverse is a Frobenius for q^m (q the norm of w) is killed
by X − ι(θ(x)) for some x in E_w^× of order m with local Artin symbol the class of s.

A case of the description of Hodge–Tate weights and Weil–Deligne representations of avatars of
algebraic Hecke characters: E is totally complex, and w is a place where the exponents at all
embeddings inducing w vanish. -/
lemma avatarCompatAt_of_type_eq_zero
    (h_type : ∀ σ : E →+* ℂ, inducedPrime σ = w → θ.infinityType σ = 0) : AvatarCompatAt w θ := by
  intro A hA
  obtain ⟨h_open, -⟩ := θ.property
  -- On the Weil group the avatar is `ιℓ ∘ θ`, read through local class field theory.
  have av_eq {x : (w.adicCompletion E)ˣ} {g : decompGroup Gal(Ω/E) A}
      (h : localArtin Gal(Ω/E) A w x = ⟦g⟧) : (avatar θ g).val = ιℓ (θ.character (locIdele w x)) :=
    θ.avatar_localArtin hA (.inr h_type) h
  -- Inertia comes from the compact group of unit ideles, and the kernel of `θ` is open.
  have finite : (avatar θ '' inertiaGroup Gal(Ω/E) A).Finite := by
    refine .of_surjOn (fun y ↦ Units.map ιℓ (kerLift θ.character y)) ?_
      (finite_quotient_image_of_isCompact h_open isCompact_idelesUnitOff_empty)
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨x, hx, hxs⟩ := hA.exists_localArtin_eq_of_mem_inertiaGroup hs
    exact ⟨QuotientGroup.mk (locIdele w x), ⟨locIdele w x, locIdele_mem_idelesUnitOff hx, rfl⟩,
      Units.ext (av_eq hxs).symm⟩
  -- So the avatar is of finite type with the single jump `0`, which is `-n τ` for `τ` over `w`.
  have h_jump : HasJumpsAt ((scalar (Fin 1)).comp θ.avatar) A fun _ : E →+* ℂ ↦ {0} :=
    hasJumpsAt_zero_of_finite_image_inertia (continuous_avatar θ) finite
  refine ⟨.scalar_of_finite_image_inertia (continuous_avatar θ) finite,
    h_jump.congr hA fun τ hτ ↦ by simp [h_type τ hτ], fun s m _ hs ↦ ?_⟩
  obtain ⟨x, hx, hxs⟩ := hA.exists_localArtin_eq_of_isFrob_pow hs
  exact ⟨x, hx, hxs, by simpa [av_eq hxs] using
    polyKillsAt_X_sub_C_of_finite_image_inertia (m := Fin 1) (continuous_avatar θ) finite s⟩

end New.GaloisRep
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.AttachedRepresentations
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.Representation end GRHReadable.Representation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Attached Galois representations: traces, characteristic polynomials and rank one

This file sets up the statement that eigenforms on a definite unitary group have attached Galois
representations. Here `ιℓ` identifies `ℂ` with an algebraic closure of `ℚ_ℓ`, and `P` is a system of
complex polynomials, one for each finite place. A continuous representation `ρ` with non-degenerate
trace form, with an open map `j` to the Galois group, is attached to `P` when, along most Frobenius
elements (the filter `New.mostFrobenii`), its characteristic polynomials approach `ιℓ (P w)`. The
file shows that the characteristic polynomials are then determined by `P`, so two attached
representations have the same traces. It also shows that the representation attached to an
eigenform on the definite unitary group of rank one is the avatar of an algebraic Hecke character.

## Main definitions and results

* `New.GaloisRep.Attached`: a representation `ρ` of a topological group `H`, together with a map `j`
  from `H` to the Galois group (by default the identity), is attached to `P`. This means that `ρ` is
  continuous, has a non-degenerate trace form (`New.IsTraceNondeg`), `j` is open, and along most
  Frobenius elements the characteristic polynomials of `ρ` approach `ιℓ (P w)`.
* `New.GaloisRep.SphericalCompat`: the statement that an attached representation exists, and that
  every attached representation satisfies `New.GaloisRep.IsCompatibleAt` (unramified or crystalline,
  Hodge–Tate jumps, Hecke polynomial) at a place `w` where the form is spherical.
* `New.GaloisRep.Attached.tendsto_charpoly_coeff`: `ιℓ (P w)` tends to `det (X - ρ x)` as the
  Frobenius element at `w` tends to `j x`.
* `New.GaloisRep.Attached.trace_eq`: two representations attached to `P` have the same traces.
* `New.IsRankOneCharacter`: the infinity type of an algebraic Hecke character `θ` and its values at
  split places are read off from a form on `U(1)` and its weight.
* `New.GaloisRep.Attached.exists_det_eq_avatar`: in rank one, an attached representation is the
  avatar of such a character `θ`.

Notions from other files:
* `New.Ω`: an algebraic closure of `ℚ`.
* `New.Gf E n`: the finite adelic points of the definite unitary group of the CM field `E`.
* `New.IsEigenform f P`: `f ≠ 0`, and at almost all `w` of prime norm, `w` is split and `f` is
  spherical with Hecke polynomial `P w` (`New.HasHeckePolyAt`).
* `New.mostFrobenii E`: a filter on triples `(w, A, s)` of a place `w` of prime norm, a place `A` of
  `Ω` over `w` and a geometric Frobenius element `s` at `A` (`New.FrobeniusDatum`). "Most" means:
  every non-empty open set of the Galois group has a non-empty open part `O` such that, for almost
  all `w`, the property holds for every triple with `s` in `O`.
* `New.mostFrobeniiAt E g`: the same filter, refined by the condition that `s` lies near `g`.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` for sources.
-/

/-! ## Attached representations and the existence statement -/

/-! ## Characteristic polynomials and traces of attached representations -/

/-!
## Rank one: the avatar of an algebraic Hecke character

The Galois representation attached to an eigenform on the definite unitary group of rank one is
computed from a character extending the scalars by which elements act on the form. This is used
to prove local-global compatibility for algebraic Hecke characters
(`New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040`).

`New.AlgHeckeChar E` consists of pairs of a character of the finite ideles with open kernel and an
infinity type that gives its values on principal ideles;
`New.AlgHeckeChar.avatar` is its `ℓ`-adic avatar. `New.ofSplitPlace hw g` is the element of the
finite adelic unitary group with component `g` at the split place `w`, and `New.rightRegular` is
right translation. `New.scalarFin (Fin 1) (New.divStar x)` is the element `x / star x` of `U(1)`.
-/

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Filter _root_.GRHReadable.Representation _root_.Representation _root_.GRHReadable.New
open _root_.NumberField (InfinitePlace)

variable {E : Type} [Field E] [CMType E]

/-- The map `x ↦ x / star x` (`divStar`) from the finite ideles of `E` to the norm-one adeles, read
as scalar matrices in `U(1)` (`scalarFin`), is continuous. -/
lemma New.continuous_scalarFin_divStar :
    Continuous fun x : (𝔸f E)ˣ ↦ scalarFin (Fin 1) (divStar x) :=
  (U.isClosedEmbedding_coe isUnit_one).continuous_iff.2 <|
    .matrix_diagonal (continuous_pi fun _ ↦ continuous_subtype_val.comp divStar.continuous)

/-- At a split place `w`, the element `x / star x` of `U(1)` for the idele with component `x` at `w`
and `1` elsewhere is the scalar matrix `x` embedded at `w`. -/
lemma New.scalarFin_divStar_locIdele {w : FinPlace E} (hw : w.IsSplit) (x : (LocField w)ˣ) :
    scalarFin (Fin 1) (divStar (locIdele w x)) = ofSplitPlace hw (.scalar (Fin 1) x) := by
  refine Subtype.ext (Units.ext ?_)
  change Matrix.diagonal (fun _ ↦ (locIdele w x).val * star (locIdele w x)⁻¹.val) = _
  simp [ofSplitPlace, ← map_inv, singleGL, locIdele, ← diagonal_one, star_eq_conjTranspose]

/-- Let `f` be a form on `U(1)` whose weight is the power `κ` of the determinant. For `x` in `Eˣ`,
right translation by `x / star x` multiplies `f` by `∏ v, (star (Φ v x) / Φ v x) ^ κ v`, where
`Φ v` is the embedding of the CM type at the infinite place `v`. -/
lemma New.apply_mul_scalarFin_divStar_principalIdele {κ : InfinitePlace E → ℤ}
    {f : Gf E (Fin 1) → WeylIndex (Fin 1) (0 : InfinitePlace E → ℕ → ℕ) → ℂ}
    (hf : f ∈ (stdSpace E (Fin 1)).forms (0, κ)) (x : Eˣ) :
    (fun g : Gf E (Fin 1) ↦ f (g * scalarFin (Fin 1) (divStar (principalIdele x)))) =
      (∏ v : InfinitePlace E, (star (Φ v x.val) / Φ v x.val) ^ κ v) • f := by
  let γ : U (stdSpace E (Fin 1)).J :=
    U.of (by simp) ((x.val / star x.val) • 1) (by simp [smul_smul, field])
  funext g
  have h_comm : g * scalarFin (Fin 1) (divStar (principalIdele x)) = stdEmbFin γ * g := by
    refine Subtype.ext (Units.ext ?_)
    ext
    simp [γ, scalarFin, coe_divStar, Matrix.map_smul', mul_comm, div_eq_mul_inv]
  have h_law : f (stdEmbFin γ * g) = (stdSpace E (Fin 1)).weightRep 0 κ γ (f g) := hf.2 γ g
  rw [h_comm, h_law]
  -- compute the scalar by which `γ` acts on the representation of weight `κ`
  simp [γ, stdSpace_weightRep_apply, weylRep, Units.smul_def, schur_smul,
    starRingEnd_apply (R := E), Matrix.map_smul', smul_mulVec]

/-- Let `r` be attached to the Hecke polynomials `P` of an eigenform `f` on `U(1)` whose weight is
the power `κ` of the determinant (`Attached`: their characteristic polynomials approximate `ιℓ P`
at most Frobenius elements). Then `det r` is the `ℓ`-adic avatar (the associated Galois character)
of an algebraic Hecke character `θ` whose infinity type and values at split places are read off from
`κ` and `f` (`New.IsRankOneCharacter`). -/
lemma New.GaloisRep.Attached.exists_det_eq_avatar {E : Type} [Field E] [CMType E]
    {κ : InfinitePlace E → ℤ} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] [Algebra E Ω]
    {f : Gf E (Fin 1) → WeylIndex (Fin 1) (0 : InfinitePlace E → ℕ → ℕ) → ℂ}
    {P : FinPlace E → Polynomial ℂ} {r : GalRep ℓ E (Fin 1)} (hr : Attached P r)
    (hf : f ∈ (stdSpace E (Fin 1)).forms (0, κ)) (hf_eig : IsEigenform f P) :
    ∃ θ : AlgHeckeChar E, IsRankOneCharacter κ f θ ∧
      ∀ g : Gal(Ω/E), (r g).val.det = θ.avatar g := by
  classical
  -- Let `χ` extend the scalars by which the elements `z x = x / star x` of `U(1)` act on `f`; it is
  -- the character of `θ`. On most Frobenius elements the avatar of `θ` is `-ιℓ ((P w)(0))`, which
  -- approximates the determinant.
  -- `h_hecke`: at almost all `w` of prime norm, `w` is split with Hecke polynomial `P w`
  obtain ⟨hf_ne, h_hecke⟩ := hf_eig
  let π := rightRegular ℂ (Gf E (Fin 1)) (WeylIndex (Fin 1) (0 : InfinitePlace E → ℕ → ℕ) → ℂ)
  let z : (𝔸f E)ˣ →* Gf E (Fin 1) := (scalarFin (E := E) (Fin 1)).comp divStar.toMonoidHom
  obtain ⟨χ, hχ⟩ : ∃ χ : (𝔸f E)ˣ →* ℂˣ, ∀ (x : (𝔸f E)ˣ) (c : ℂ), π (z x) f = c • f → χ x = c :=
    exists_character_of_eigenvalues (π.comp z) hf_ne
  -- The kernel of `χ` contains the open group of `x` for which `z x` fixes `f`.
  have h_ker : (rightStabilizer f).comap z ≤ χ.ker := fun x hx ↦
    Units.ext (hχ x 1 ((funext hx).trans (one_smul ℂ f).symm))
  have h_open : IsOpen (χ.ker : Set (𝔸f E)ˣ) :=
    Subgroup.isOpen_mono h_ker (hf.1.preimage continuous_scalarFin_divStar)
  let m (σ : E →+* ℂ) : ℤ := (if σ = Φ (.mk σ) then 1 else -1) * κ (.mk σ)
  have h_type (x : Eˣ) : χ (principalIdele x) = ∏ σ : E →+* ℂ, σ x.val ^ (-m σ) := by
    rw [hχ _ _ (apply_mul_scalarFin_divStar_principalIdele hf x),
      Variety.prod_embeddings_eq_prod_pairs]
    exact prod_congr rfl fun v _ ↦ by simp [m, div_eq_inv_mul, mul_zpow]
  let θ : AlgHeckeChar E := ⟨(χ, .ofAdd m), h_open, h_type⟩
  have h_loc {w : FinPlace E} (hw : w.IsSplit) (x : (LocField w)ˣ) {c : ℂ}
      (hc : π (ofSplitPlace hw (.scalar (Fin 1) x)) f = c • f) : χ (locIdele w x) = c :=
    hχ _ c (by rwa [← scalarFin_divStar_locIdele hw] at hc)
  have hθ : IsRankOneCharacter κ f θ :=
    ⟨fun _ ↦ rfl, h_loc, fun hw x hx _ hQ ↦ h_loc hw x (hQ.rightRegular_ofSplitPlace_scalar hx)⟩
  refine ⟨θ, hθ, fun g ↦ ?_⟩
  -- Along Frobenius elements tending to `g`, `-ιℓ ((P w)(0))` tends to both sides.
  have h_frob : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (θ.avatar y.frob).val = -ιℓ ((P y.place).coeff 0) := by
    filter_upwards [eventually_mostFrobenii h_hecke fun y h ↦ h y.prime_q,
      θ.eventually_avatar_frob] with y ⟨hw, hQ⟩ h_av
    have h_coeff : heckeCoeff χ ∅ y.place = -(P y.place).coeff 0 := by
      simpa [heckeCoeff] using hθ.apply_uniformizer hw _ (v_uniformizer y.place) hQ
    rw [h_av, h_coeff, map_neg]
  have h_det : (r g).val.det = -(r g).val.charpoly.coeff 0 := by
    simpa using det_eq_sign_charpoly_coeff (r g).val
  have h_lim : Tendsto (fun y : FrobeniusDatum E ↦ -ιℓ ((P y.place).coeff 0)) (mostFrobeniiAt E g)
      (nhds (θ.avatar g).val) :=
    (tendsto_mostFrobeniiAt fun s ↦ (θ.avatar s).val).congr' (h_frob.filter_mono inf_le_left)
  rw [h_det]
  exact tendsto_nhds_unique (hr.tendsto_charpoly_coeff g 0).neg h_lim
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Limit.CrystallineLimit
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.nsmulRange end GRHReadable.New.Period.nsmulRange
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Uniform period bounds and limits of crystalline lattices with bounded jumps

Let `A = New.Period.Amax` and `B = New.Period.Bmax`, with tensor products over `ℤ_p`. A continuous,
trace-nondegenerate `p`-adic limit of continuous crystalline representations with jumps in `[0, h]`
is crystalline. The limit is formulated through representations of the group ring `ℤ_p[G]`,
restricted along a multiplicative map from a local Galois group.

## Main definitions and results

* `New.Period.IsCrystallineUpTo`: crystalline with all Hodge–Tate jumps (`New.Period.jump`) in [0,
  h].
* `New.Period.PadicRep`: a matrix representation of Γ over Q̄_p, bundled with its index set.
* `New.Lift.uniform_period_bound`: one element `a` of the period ring `A = New.Period.Amax` bounds
  the denominators of the periods of all crystalline `ℤ_p`-lattices with Hodge–Tate jumps in
  `[0, h]` (`New.Period.IsCrystallineUpTo`). The element `a` is chosen for the given `Γ`, with its
  `OverGp Γ p` instance (the map `toGp` to `G_p`), and for the given `h`.
* `New.Period.exists_finite_groupRing_quotient`: the image of `ℤ_p[G]` in finitely many continuous
  representations is a finite free `ℤ_p`-algebra with the properties
  `New.Period.IsFiniteGroupRingQuotient`.
* `New.Period.isCrystalline_of_trace_limit`: the limit theorem.

Notions from other files:
* `New.Period.IsCrystalline`: T is crystalline: the elements of B⊗T fixed by all of Γ span B⊗T over
  B.
* `New.Period.Amax`: Colmez's period ring A_max, the p-adic completion of A_inf[X]/(pX − ξ).
* `New.Period.Bmax`: The period ring B = B^+[1/μ] (Colmez's B_max, used in place of Fontaine's
  B_cris), over which crystalline representations are defined; B^+ = A[1/p] is `New.Period.BPlus`.
* `New.IsTraceNondeg`: for a representation r, any x in the span of r(G) with tr(x r(g)) = 0 for all
  g is zero.
* `OverGp Γ p`: a group Γ with a homomorphism `toGp` to G_p = Gal(Q̄_p/Q_p) whose image is open.
* `New.Period.fixedPeriods ρ B F`: the elements of B ⊗ T fixed by `toGp g ⊗ ρ g` for F-almost all g.
* `New.Lift.Chart` c with `c.IsChartOf j`: a chart W(F_q)⟦X⟧ → A_inf with coefficients `WittFq c.f`,
  sending X to z; `IsChartOf j` says that every g in G_p that fixes `WittFq c.f` pointwise and fixes
  θ(z) lies in j(Γ).
* `New.Lift.AdicBasis I A`: for an ideal I of a ring Λ and a Λ-module A, a topological basis of A
  for the I-adic topology, with coordinate forms.

## Relation to the literature

Known; see `Lib.PadicHodge.Limit.TraceLimit` and `Lib.PadicHodge.RadiusLemma` for sources.
-/

/-! ## Crystalline modules with Hodge–Tate jumps in [0, h] -/

namespace New.Period

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Module

end New.Period

/-! ## The uniform period bound -/

section UniformBound

open _root_.GRHReadable.New.Period _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.MulSemiringAction _root_.GRHReadable.Function _root_.Function _root_.algebraMap

/-- **Uniform period bound.** For `Γ` over `G_p` with open image (instance `OverGp Γ p`) and `h : ℕ`
there is `a` in `A = Amax`, a unit in `B = Bmax`, such that for every crystalline `ρ` on `T` with
basis `e` and jumps in `[0, h]`: (a) each `a ⊗ t` lies in the `A`-span of the invariants of `A ⊗ T`;
(b) some `U`, `U'` over `A` have `U U' = a · 1` and `ρ(g) · g(U) = U`, with `ρ(g)` the matrix of
`ρ g` in `e`: the columns of `U` are invariant vectors.
Known result: Dwork's trick (an integral crystalline comparison with a uniform denominator). -/
lemma New.Lift.uniform_period_bound {p : ℕ} [ThePrime p] (Γ : Type) [Group Γ] [OverGp Γ p] (h : ℕ) :
    ∃ a : Amax, IsUnit (a : Bmax) ∧
      ∀ {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι] [DecidableEq ι]
        (e : Basis ι ℤ_[p] T) {ρ : Representation ℤ_[p] Γ T}, IsCrystallineUpTo h ρ →
        -- (a)
        (∀ t : T, a ⊗ₜ t ∈ span Amax (fixedPeriods ρ Amax ⊤)) ∧
        -- (b)
        ∃ U U' : Matrix ι ι Amax,
          U * U' = a • 1 ∧
          ∀ g : Γ,
            ((ρ g).toMatrix e e).map ((↑) : ℤ_[p] → Amax) * U.map (fun x : Amax ↦ toGp g • x) =
              U := by
  -- A period matrix `U` of `ρ` has entries in `BPlus = Amax [1/p]`. After a Frobenius power `m`
  -- that depends on `Γ` only, a change of basis fixed by `toGp Γ` brings it into `Amax`. The Kummer
  -- chart `k` of the fixed field of `toGp Γ` has a coordinate `z` and an Eisenstein element `E` of
  -- degree `k.e`; `toGp Γ` fixes its constants `Λ` and `θ z` (`h_fix`).
  obtain ⟨k, h_fix, -⟩ := exists_kummerChart Γ
  -- `m` is `φ ^ l` with `3 k.e ≤ p ^ l` (as the radius lemma asks), `α : Ainf → Amax` is `m`
  -- followed by the structure map, and `a = α (E τ) ^ h`, a unit of `Bmax` as `E τ ∣ μ`.
  let m : FrobGal := (.ofAdd (p.clog (3 * k.e)), 1)
  let α : Ainf →+* Amax := (algebraMap Ainf Amax).comp (toRingHom FrobGal Ainf m)
  have h_unit : IsUnit ((α (k.E * tau) ^ h : Amax) : Bmax) := by
    simpa [α, ← IsScalarTower.algebraMap_apply] using
      (isUnit_smul_of_dvd_mu m k.associated_E_mul_tau_mu.dvd).pow h
  refine ⟨α (k.E * tau) ^ h, h_unit, ?_⟩
  intro T ι _ _ _ _ e ρ hρ
  -- It suffices to prove (b), from which (a) follows.
  refine (and_iff_right_of_imp fun h_matrix t ↦ ?_).mpr ?_
  · -- Claim (a) follows from (b): if `u` is the linear map with matrix `U`, then
    -- `a ⊗ t = U U' (1 ⊗ t)` is a combination of the columns `u (b n)` of `U`, which are invariant.
    let b : Basis ι Amax (Amax ⊗[ℤ_[p]] T) := e.baseChange Amax
    obtain ⟨u, U', h_mul, h_inv⟩ := (toLinAlgEquiv b).symm.surjective.exists.mp h_matrix
    -- apply both sides of `h_mul`, as maps, to `1 ⊗ t`
    have h_comb : (α (k.E * tau) ^ h) ⊗ₜ t = ∑ n, (U' *ᵥ b.repr (1 ⊗ₜ t)) n • u (b n) := by
      simpa [toLinAlgEquiv_apply, smul_tmul'] using
        (congrArg (toLinAlgEquiv b · (1 ⊗ₜ t)) h_mul).symm
    refine Set.mem_of_eq_of_mem h_comb (sum_smul_mem _ _ fun n _ ↦ subset_span fun g ↦ ?_)
    have h_coord : b.equivFun (u (b n)) = ((toLinAlgEquiv b).symm u).col n :=
      funext fun _ ↦ by simp [LinearMap.toMatrixAlgEquiv_apply]
    refine b.equivFun.injective ((equivFun_tensorAction ..).trans ?_)
    rw [h_coord]
    exact congrArg (fun X : Matrix ι ι Amax ↦ X.col n) (h_inv g)
  -- Take a period matrix `U` over `BPlus`, equal over `Bmax` to a matrix `M` with invariant
  -- columns, and its frame: `Q L = τ ^ h` over `Ainf`, `U Z = E ^ h Q`, `Z' Z = E ^ h`, and
  -- `g Z = Z G` with `G` over `Ainf` for `g` fixing `Λ` and `θ z` (`Z_gal`).
  obtain ⟨hρ_crys, hρ_jumps⟩ := hρ
  obtain ⟨M, U, v, M_inv, -, hU, hUM⟩ :=
    k.chart_isChartOf.exists_isPeriodMatrixOf 0 h hρ_crys e (hρ_jumps _)
  rw [zero_add, pow_zero] at hU
  rw [pow_zero, one_smul] at hUM
  obtain ⟨Q, L, Z, Z', -, hQL, hZ, hUZ, hZ', -, Z_gal⟩ := hU.exists_frame
  -- The radius lemma, for `t` with `t z = [ε] z`, gives `m Z = C V` with `V` invertible over
  -- `Amax` and `C` fixed by whatever fixes `Λ`, so by `toGp Γ`.
  obtain ⟨t, ht⟩ := k.exists_smul_z 1
  obtain ⟨G, hG⟩ := Z_gal _ (h_fix t.val)
  obtain ⟨V, C, hC, hV, -⟩ :=
    k.radius_lemma (h_fix t.val) (by simpa using ht) hZ hZ' hG (p.le_pow_clog Fact.out _) 0
  -- on matrices: `act x` is the action of `x`, and `incl` the inclusion of `Amax` in `BPlus`
  let act (x : FrobGal) : Matrix ι ι BPlus →+* Matrix ι ι BPlus :=
    (toRingHom FrobGal BPlus x).mapMatrix
  let incl : Matrix ι ι Amax →+* Matrix ι ι BPlus := (algebraMap Amax BPlus).mapMatrix
  have h_act_Z : act m Z = C * incl V.val := by
    simpa [← ext_iff, act, m, incl, FrobGal.smul_def] using hV
  -- The new matrix is `α (E ^ h Q) V⁻¹`, over `Amax`; over `BPlus` it equals `(m U) C`.
  have h_new_matrix : incl ((k.E.1 ^ h • Q).map α * V.val⁻¹) = act m U * C := by
    -- multiplied by `incl V`, both sides become `m (U Z) = m (E ^ h Q)`
    have h_mul_V : incl ((k.E.1 ^ h • Q).map α) = act m U * C * incl V.val := by
      rw [mul_assoc, ← h_act_Z, ← map_mul]
      simp [← ext_iff, hUZ, incl, act, α, Algebra.smul_def (A := BPlus),
        ← IsScalarTower.algebraMap_apply]
    rw [map_mul, ← coe_units_inv, h_mul_V, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  refine ⟨(k.E.1 ^ h • Q).map α * V.val⁻¹, V * L.map α, ?_, fun g ↦ ?_⟩
  · -- `α (E ^ h Q) V⁻¹ · V α L = α (E ^ h τ ^ h)`, as `Q L = τ ^ h`
    simpa [mul_assoc, Matrix.map_smul', mul_pow, mul_smul] using
      congrArg (fun X : Matrix ι ι Ainf ↦ α (k.E.1 ^ h) • X.map α) hQL
  · -- Invariance can be checked over `BPlus`: `U` is invariant, `m` commutes with `toGp g`, and
    -- `toGp g` fixes `C`.
    -- `using!`: the coercions from `ℤ_p` and `Amax` to `Bmax` agree with the composite maps only
    -- after unfolding
    have U_inv : (repMatrix ρ e g).map (↑) * act (1, toGp g) U = U :=
      map_injective injective_BPlus_Bmax (by simpa [← hUM, comp_def] using! M_inv g)
    have incl_gal (X : Matrix ι ι Amax) :
        incl (X.map fun x ↦ toGp g • x) = act (1, toGp g) (incl X) :=
      ext fun _ _ ↦ (smul_algebraMap_eq_algebraMap_smul (A := Amax) (toGp g) _).symm
    have C_fix : act (1, toGp g) C = C := hC _ (h_fix g).left
    apply map_injective injective_Amax_BPlus
    change incl _ = incl _
    -- `using!`: the matrix of `ρ g` with entries cast to `Amax` and then to `BPlus` matches the one
    -- in `U_inv` only after unfolding the casts
    simpa [map_mul, incl_gal, ↓h_new_matrix, mul_assoc, C_fix, act, m, comp_def, smul_smul] using!
      congrArg (act m · * C) U_inv

end UniformBound

/-!
## Limits of crystalline representations in group-ring form

A continuous, trace-nondegenerate `p`-adic limit of continuous crystalline representations with
jumps in `[0, h]` is crystalline.

Representations of a compact group `G` are extended to the group ring (`New.Period.groupRingHom`)
and restricted along a multiplicative map `w : Δ →* ℤ_p[G]` from a local Galois group
(`New.Period.viaGroupRing`).
-/

section CrystallineLimit

namespace New.Period

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Matrix _root_.Matrix _root_.MonoidAlgebra _root_.Submodule _root_.MonoidAlgebra.Submodule _root_.GRHReadable.Finset _root_.Finset _root_.LinearMap _root_.Algebra _root_.TensorProduct.Algebra _root_.Module _root_.Matrix.Module _root_.GRHReadable.New.Lift _root_.GRHReadable.New.Period.nsmulRange _root_.NeZero _root_.ContinuousMap _root_.GRHReadable.Set _root_.Set _root_.Metric _root_.IsLocalRing _root_.Module.IsLocalRing _root_.PadicInt _root_.WittVector

variable {p : ℕ} [ThePrime p]
  {G Δ κ I : Type} [Group G] [Group Δ] [OverGp Δ p] [TopologicalSpace G] [CompactSpace G]
  {ι : I → Type} [∀ η, Finite (ι η)]
  (w : Δ →* ℤ_[p][G]) (σ : PadicRep G p) {R : PadicRep G p}

/-- Let `G` be a compact group, `Δ` a group with a homomorphism `j : Δ → G_p` of open image
(`OverGp Δ p`), `w : Δ → ℤ_p[G]` multiplicative, and `R : G → GL_m(ℚ̄_p)` continuous with trace form
non-degenerate on the span of the matrices `R(g)`. Let `X η` be finite families of continuous
representations of `G` over `ℚ̄_p` whose pullbacks `g ↦ X(w(g))` along `w` (`viaGroupRing`, through
the linear extension `groupRingHom` to `ℤ_p[G]`; `η : I`, members indexed by finite `ι η`) are
crystalline (with respect to `j`) with Hodge–Tate jumps in `[0, h]`. If for each `ε > 0` some `X η`
has `‖tr R(y)‖ ≤ ε` for all `y ∈ ℤ_p[G]` killed by every member of `X η`, then the pullback of `R`
along `w` is crystalline. -/
lemma isCrystalline_of_trace_limit [IsTopologicalGroup G]
    {h : ℕ} (hR : Continuous R.rep) (hR_nondeg : IsTraceNondeg R.rep)
    {X : ∀ η : I, ι η → PadicRep G p}
    (hX_crys : ∀ (η : I) (x : ι η), IsCrystallineUpTo h (viaGroupRing w (X η x)))
    (hX : ∀ (η : I) (x : ι η), Continuous (X η x).rep)
    (happrox : ∀ ε > (0 : ℝ), ∃ η : I, ∀ y : ℤ_[p][G],
      (∀ x : ι η, groupRingHom (X η x) y = 0) → ‖(groupRingHom R y).trace‖ ≤ ε) :
    IsCrystalline (viaGroupRing w R) := by
  -- Let `T` be the image of `ℤ_p[G]` under `R`, and `T' k` its image under families `0, …, k`,
  -- chosen so that the kernel of `ℤ_p[G] → T' k` dies in `T / p ^ k`. One period `δ` puts `δ ⊗ 1`
  -- in the `A`-span (`A = Amax`) of the invariants of every `A ⊗ T' k`, hence, in the limit, of
  -- those of `A ⊗ T`. `Λ` is the coefficient ring of a chart for `Δ`, fixed by `Δ` (`hfix`).
  obtain ⟨chart, hfix, -⟩ := exists_kummerChart Δ
  -- `δ ∈ A` is a unit in `Bmax`, and `δ ⊗ t` lies in the `A`-span of the invariants of `A ⊗ L`
  -- for every crystalline lattice `L` with jumps in `[0, h]` and every `t ∈ L`.
  obtain ⟨δ, hδ_unit, hδ⟩ := uniform_period_bound Δ h
  let A : Type := Amax
  let Λ : Type := WittFq chart.f
  -- `Λ` acts on `A` through `Ainf`.
  let h_algebra : Algebra Λ A := Algebra.compHom A (algebraMap Λ Ainf)
  have h_max : (Ideal.span {(p : Λ)}).IsMaximal :=
    (isMaximal_iff _).mpr (irreducible p).maximalIdeal_eq.symm
  -- Torsion-free `A`-modules have no additive torsion (used below as an instance).
  have h_torsionFree := HasUniqueDiv.of_isTorsionFree.{0, 0} A
  -- The invariants of `A ⊗ T` form a `Λ`-module, as the group fixes `Λ`.
  let D {T : AlgCat ℤ_[p]} (q : ℤ_[p][G] →ₐ[ℤ_[p]] T) : Submodule Λ (A ⊗[ℤ_[p]] T) :=
    { carrier := fixedPeriods (actionRep ℤ_[p] T (q.toMonoidHom.comp w)) A ⊤
      add_mem' := by simp +contextual [fixedPeriods]
      zero_mem' := by tauto
      smul_mem' a _ hy g := by
        erw [← algebraMap_smul A, mem_ofPred, tensorAction_smul, hy,
          smul_algebraMap_eq_algebraMap_smul (A := Ainf), (hfix _).1]
        rfl }
  have hD {T : AlgCat ℤ_[p]} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] (q : ℤ_[p][G] →ₐ[ℤ_[p]] T) :
      (⇑((D q).subtype.liftBaseChange A)).Injective ∧ Free Λ (D q) ∧ Module.Finite Λ (D q) :=
    finite_free_of_fixed_periods chart.chart_isChartOf (fun _ ↦ rfl) fun _ hy ↦ hy
  -- The lattices `q : ℤ_p[G] → T` and `π k : ℤ_p[G] → T' k`.
  obtain ⟨T, q, u, hT_free, hT_finite, hq, hu, hq_ker, -⟩ :=
    exists_finite_groupRing_quotient Δ fun _ : Unit ↦ hR
  obtain ⟨-, hDq_free, hDq_finite⟩ := hD q
  -- Traces control divisibility by `p ^ k` in `T`, and the trace of `R` is small on the common
  -- kernel of some family `X (η k)`.
  choose ε hε htrace using
    exists_pos_mem_pow_of_norm_trace_le hR hR_nondeg hq (hu ()) fun y hy ↦ (hq_ker y).mpr fun _ ↦ hy
  choose η hη using fun k ↦ happrox (ε k) (hε k)
  -- `T' k` is the image of `ℤ_p[G]` in the families `X (η l)`, `l ≤ k`.
  choose T' π _u' hT' using fun k ↦
    exists_finite_groupRing_quotient Δ fun s : Σ l : Set.Iic k, ι (η l.val) ↦ hX _ s.snd
  have hT'_free (k : ℕ) : Free ℤ_[p] (T' k) := (hT' k).free
  have hT'_finite (k : ℕ) : Module.Finite ℤ_[p] (T' k) := (hT' k).finite
  let Q : A ⊗[ℤ_[p]] ℤ_[p][G] →ₗ[A] A ⊗[ℤ_[p]] T := q.toLinearMap.baseChange A
  let Q' (k : ℕ) : A ⊗[ℤ_[p]] ℤ_[p][G] →ₗ[A] A ⊗[ℤ_[p]] T' k := (π k).toLinearMap.baseChange A
  -- The kernel of `Q' k` dies in `(A ⊗ T) / p ^ k` and in `A ⊗ T' l` for `l ≤ k`.
  have hker {k : ℕ} {v : A ⊗[ℤ_[p]] ℤ_[p][G]} (hv : Q' k v = 0) :
      Q v ∈ nsmulRange (p ^ k) _ ∧ ∀ l ≤ k, Q' l v = 0 :=
    baseChange_mem_nsmulRange_and_eq_zero_of_eq_zero (hu ()) htrace hη (fun k ↦ (hT' k).surjective)
      (fun k ↦ (hT' k).apply_eq_zero_iff) hv
  -- Invariance of `Q' k v`, read in `A ⊗ ℤ_p[G]`.
  have hinv {k : ℕ} {v : A ⊗[ℤ_[p]] ℤ_[p][G]} : Q' k v ∈ D (π k) ↔
      ∀ g : Δ, Q' k (tensorAction A (OverGp.toGp g) (mulLeft ℤ_[p] (w g)) v - v) = 0 :=
    forall_congr' fun g ↦ (tensorAction_periodTensorMap (g := mulLeft ℤ_[p] (w g))
      (by simp) (OverGp.toGp g) v).congr_left.trans sub_mem_ker_iff.symm
  -- The uniform period: `δ ⊗ 1` is in the `A`-span of the `v` with `Q' k v` invariant.
  have hspan (k : ℕ) : δ ⊗ₜ 1 ∈ span A (Q' k ⁻¹' D (π k)) := by
    rw [span_preimage_eq (f := Q' k) (D _).nonempty
      fun x _hx ↦ lTensor_surjective A (hT' k).surjective x]
    exact (hδ (finBasis ℤ_[p] (T' k)) ((hT' k).isCrystallineUpTo fun s ↦ hX_crys _ s.snd)).left _
  -- An element that is invariant modulo every `p ^ k` is invariant.
  have hclosed (z : A ⊗[ℤ_[p]] T)
      (hz : ∀ k : ℕ, ∃ v, Q' k v ∈ D (π k) ∧ Q v - z ∈ nsmulRange (p ^ k) _) : z ∈ D q := by
    refine fun g ↦ eq_of_sub_eq_zero (eq_zero_of_forall_mem_nsmulRange fun k ↦ ?_)
    obtain ⟨v, hv, hvz⟩ := hz k
    let σ := tensorAction A (OverGp.toGp g) (actionRep ℤ_[p] T (q.toMonoidHom.comp w) g)
    have h₁ : σ (Q v) - Q v ∈ nsmulRange (p ^ k) _ := by
      -- `erw`: `σ` is the action on `A ⊗ T` written through `q`, which `rw` does not unfold.
      erw [tensorAction_periodTensorMap (g := mulLeft ℤ_[p] (w g)) (by simp), ← map_sub]
      exact (hker (hinv.mp hv g)).left
    -- `σ z - z = (σ (Q v) - Q v) - σ (Q v - z) + (Q v - z)`
    simpa [σ] using add_mem (sub_mem h₁ (nsmulRange.map_mem σ hvz)) hvz
  -- `D q` is saturated because `A ⊗ T` is torsion free.
  have hsat (k : ℕ) (v : A ⊗[ℤ_[p]] T) (hv : p ^ k • v ∈ D q) : v ∈ D q :=
    fun g ↦ by simpa [NeZero.ne, -nsmul_eq_mul] using hv g
  -- In the limit, `δ ⊗ 1` is in the `A`-span of the invariants of `A ⊗ T`.
  have hδ_span : Q (δ ⊗ₜ 1) ∈ span A (D q : Set (A ⊗[ℤ_[p]] T)) :=
    mem_span_of_forall_mem_span_preimage (fun _ _ hv ↦ (hker hv).left) (fun k ↦ (hD (π k)).left)
      (fun k _ _ hkm hv ↦ hinv.mpr fun g ↦ (hker (hinv.mp hv g)).right k hkm) hclosed hsat hspan
  -- The equivariant map `t ↦ u () t * v` carries this to `δ ⊗ v`, and `δ` is a unit in `Bmax`.
  refine isAdmissible_of_one_tmul_mem_span fun v ↦
    (smul_mem_iff_of_isUnit _ hδ_unit).mp (span_subset_span A _ _ ?_)
  simpa [Q, periodTensorMap, Algebra.smul_def] using
    mapsTo_span (f := periodTensorMap A Bmax (applyVec (u ()).toLinearMap v))
      (fun y hy ↦ fixedPeriods.periodTensorMap_mem (by simp [hu]) hy) hδ_span

end New.Period

end CrystallineLimit
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Limit.TraceLimit
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
namespace GRHReadable.New.Period.hodgeTateMaps end GRHReadable.New.Period.hodgeTateMaps
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hodge–Tate jumps with bounded denominators and local conditions at limits of traces

The multiplicities of Hodge–Tate jumps can be read from traces with uniformly bounded denominators,
which lets jumps pass to `p`-adic limits of representations. These bounded denominators are used to
prove `New.GaloisRep.local_clauses_of_trace_limit`.

## Overview of this theory

One period ring `B = New.Period.Bmax` defines crystalline and potentially crystalline
representations `T` of a group `Γ` mapping to `G_p = Gal(ℚ̄_p/ℚ_p)`, such as `G_K` with `K/ℚ_p`
finite. This ring is Colmez's `B_max`, not Fontaine's `B_cris`, and their comparison is not
formalised. `B` also gives a linear Frobenius and the crystalline cocycles `Z_f(T)`. The Hodge–Tate
jumps of `T` form a multiset of integers, defined via `ℂ_p ⊗ T`.

* `New.Period.ax_mem_closure_fixedField`, `New.Period.tate_eq_zero_of_cyclotomicGp_twist`: for a
  subgroup `J` of `G_p`, `ℂ_p^J` lies in the closure of `ℚ̄_p^J`. An element of `ℂ_p(i)`, `i ≠ 0`,
  fixed by an open subgroup is `0`.
* `New.Period.IsAdmissible.of_jointly_injective`: being crystalline, or potentially crystalline,
  passes to subrepresentations of finite direct sums.
* `New.Period.crysCocycles.finrank_eq`: let `T` be a potentially crystalline `ℤ_p`-lattice with
  jumps `J`. Then `Z_f(T)` is finitely generated of rank `rk T + n · #(negative jumps)`, where `n`
  is the index of the image of `Γ` in `G_p`.
* `New.GaloisRep.local_clauses_of_trace_limit`: let `r` be a continuous Galois representation with
  non-degenerate trace form. Let its trace be a uniform limit of linear combinations of traces of
  continuous representations unramified or crystalline at a place `A`. Require finitely many
  approximations, or the same jumps for all terms. Then `r` is unramified or crystalline at `A`. Its
  jumps follow if their multiplicities are compatible with the limit. A polynomial killing an
  element `s` at `A` passes to `r`, given bounded degrees and convergence weighted by each
  coefficient.

The development proves only the parts of the standard theory that it uses: of the Ax–Sen–Tate
theorem only Ax's weaker form, and of Tate's theorem only the statement on `H⁰`. The notions below
take the place of Fontaine's admissible representations, of the Weil–Deligne representation and of
the Bloch–Kato rank formula. For local–global compatibility of automorphic Galois representations,
only the passage to limits is proved, with `r` given. Crystalline means that the invariants span
`B ⊗ T`.

In place of the Weil–Deligne representation stands `New.Period.linearFrob`. For `s ∈ Γ` and `m ∈ ℕ`,
it is a chosen `B`-linear endomorphism of `B ⊗ T`. It agrees with `φ^m s ⊗ s` on `D_pcris(T)` when
one exists, where `φ` is the Frobenius of `B`. In place of `H¹_f` stands the rank of `Z_f(T)`.

Organisation of `Lib.PadicHodge`. (1) `PeriodRings`: Ax's theorem, `A_inf`, Fontaine's map `θ`,
`B`, the period `t` of `ℤ_p(1)`, `B_dR`. (2) `TateSen`: Tate's theorem, invariants of `B_dR`.
(3) `Crystalline`: `Basic` (definitions, twists), `HodgeTateJumps`, `Regularity` (regularity of
`B`, using `Kisin`). (4) `BlochKato`: the rank, by the fundamental exact sequence; duality is in
`Lib.ClassField.LocalDuality.CrystallineDuality`. (5) `Limit`: the trace-limit theorem.

## Main definitions and results

* `New.Period.exists_uniform_trace_sum_eq_jump`: the multiplicity of one jump is `t` times a sum of
  traces with coefficients of norm at most `1`, where `t` is the same for every crystalline lattice
  with jumps in `[0, n]` and depends only on `Γ`, `n` and the jump.

Notions from other files:
* `New.GaloisRep.HasJumpsAt`: For each local datum at `A` with embedding `e` and each `g` in
  `Gal(ℚ̄_ℓ/ℚ_ℓ)`, the Hodge–Tate jumps of `r` at `g`, with multiplicity, are `J` at the embedding
  `ι_ℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in `ℂ`.
* `New.Period.IsKilledBy`: the form of `PolyKillsAt` above ℓ. For a Weil pair (s, k), with s acting
  on residues as x ↦ x^(1/ℓ^k), it says that the representation T is potentially crystalline. It
  also says that P kills the operator β = `linearFrob` on `Bmax ℓ` ⊗ T, which acts as φ^k s on the
  elements fixed by all g near 1.
* `New.Period.IsPotentiallyCrystalline`: the elements of B⊗T fixed by all g with j(g) near 1 span
  B⊗T over B.

## Relation to the literature

Known result: Limits of crystalline representations with bounded weights are crystalline. Here the
hypothesis is a uniform limit of traces with unbounded coefficients and ranks, and crystallinity is
Liu's theorem applied to the image of the group ring. The file also proves limit formulas for the
multiplicities of jumps and for killing polynomials. Source: T. Liu, Torsion p-adic Galois
representations and a conjecture of Fontaine, Ann. Sci. ENS 40 (2007) 633–674; L. Berger, Limites de
représentations cristallines, Compositio Math. 140 (2004) 1473–1498; for the passage from traces to
the image of the group ring, P. Wake, C. Wang-Erickson, Deformation conditions for
pseudorepresentations, Forum Math. Sigma 7 (2019).
-/

/-!
## Bounded denominators of Hodge–Tate projectors for jumps in [0, n]

Here the instance `𝒥 : OverGp Γ p` gives a map from `Γ` to the absolute Galois group of `ℚ_p`.
`New.Period.IsCrystallineUpTo n ρ` says that `ρ` is crystalline with all jumps in `[0, n]`.
`New.Period.jump` is the multiplicity of a jump.
-/

section HodgeTateProjectors

open _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.IsScalarTower _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.IsScalarTower.Algebra _root_.Submodule.Quotient _root_.GRHReadable.New.Period.BdRPlus _root_.algebraMap

/-- Hodge–Tate projectors of lattices with jumps in `[0, n]` have bounded denominators (`𝒥` maps `Γ`
to `Gp p` with open image). Some `t ∈ ℂ_p`, depending on `Γ`, `n`, `w` only, serves each crystalline
`T` with jumps in `[0, n]`, basis `ε`, `x ∈ T`. Some `z` has (a) `‖z s‖ ≤ 1` and (b) for potentially
crystalline `r` and `ℤ_p`-linear `u` with `u (g y) = r g * u y`, `u x = 1`,
`t * ∑ s, z s * γ (trace (u (ε s)))` is the multiplicity of the jump `w` of `r` at `γ`. -/
lemma New.Period.exists_uniform_trace_sum_eq_jump {p : ℕ} [ThePrime p] (Γ : Type) [Group Γ]
    [𝒥 : OverGp Γ p] (n : ℕ) (w : ℤ) :
    ∃ t : ℂ_[p],
      ∀ {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι] (ε : Basis ι ℤ_[p] T)
        {ρ : Representation ℤ_[p] Γ T} (x : T),
      IsCrystallineUpTo (R := ℤ_[p]) n ρ →
      ∃ z : ι → ℂ_[p],
        (∀ s : ι, ‖z s‖ ≤ 1) ∧
        ∀ (γ : PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p]) (r : PadicRep Γ p)
          (u : T →ₗ[ℤ_[p]] Matrix r.Index r.Index (PadicAlgCl p)),
          (∀ (g : Γ) (y : T), u (ρ g y) = (r.rep g).val * u y) →
          u x = 1 →
          IsPotentiallyCrystalline (matrixRep r.rep) →
          t * ∑ s : ι, z s * γ (u (ε s)).trace = jump (matrixRep r.rep) γ w := by
  classical
  -- In a Hodge frame `W` of `T` take the projector `W * jumpProjector w k * W⁻¹` onto the jump
  -- `w`. The vector `z` it makes of `x` has denominators bounded by one `κ`, and `u` takes `θ z`
  -- to the projector onto the jump `w` of `r`, whose trace is the multiplicity.
  -- `e` is a uniform denominator: every such `T` has a period matrix `U` over `Amax`, with
  -- invariant columns, and `U'` with `U * U' = e • 1`.
  obtain ⟨e, he_unit, h_unif⟩ := Lift.uniform_period_bound Γ n
  -- `R` contains the integers of `localFieldOf Γ`, a finite extension of `ℚ_p`.
  obtain ⟨R, hR⟩ : ∃ R : CoeffRing p,
      ∀ x ∈ localFieldOf Γ, ‖x‖ ≤ 1 → x ∈ (R : Subalgebra ℤ_[p] (PadicAlgCl p)) := by
    obtain ⟨s, hs⟩ := (localFieldOf Γ).essFiniteType_iff.mp inferInstance
    rw [← hs]
    exact CoeffRing.exists_mem_of_mem_adjoin s
  have he_ne_zero : algebraMap Amax BdR e ≠ 0 :=
    (algebraMap_apply _ Bmax BdR e).trans_ne (he_unit.map _).ne_zero
  -- `O` is the map `Amax ⊗ R → BdRPlus`; `κ` bounds the denominators of preimages under `O`.
  set O : TensorProduct ℤ_[p] Amax R →ₐ[Amax] BdRPlus :=
    (toAlgHom ℤ_[p] R BdRPlus).liftEquiv ℤ_[p] Amax R BdRPlus
  obtain ⟨κ, hκ, h_bound⟩ := exists_norm_thetaBdR_mul_le R he_ne_zero
  refine ⟨(thetaBdR κ)⁻¹, fun {T ι} _ _ _ ε ρ x h_crys ↦ ?_⟩
  obtain ⟨U, U', hUU', hU⟩ := (h_unif ε h_crys).right
  -- The invariant matrix `U` becomes a Hodge frame: `U * Y = hodgeMatrix W k = W * diag (t ^ k)`,
  -- with `W` invertible over `BdRPlus` and `Y` algebraic, fixed, integral, of determinant `1`.
  have hU_unit : IsUnit ((algebraMap Amax BdR).mapMatrix U) :=
    isUnit_of_mul_isUnit_left (y := (algebraMap Amax BdR).mapMatrix U')
      (by simp [← Matrix.map_mul, hUU', smul_eq_diagonal_mul, he_ne_zero, Pi.isUnit_iff])
  -- `U` is invariant over `BdR` too, being invariant over `Amax` (`hU`).
  obtain ⟨⟨Y, hY_det⟩, W, k, hF⟩ := exists_isHodgeFrame Γ le_top hU_unit fun g ↦ by
    simpa [comp_def, ← algebraMap_apply] using congrArg (algebraMap Amax BdR).mapMatrix (hU g)
  obtain ⟨W, rfl⟩ := hF.isUnit
  -- `Y` is fixed and integral, so its entries lie in `R`.
  have hY_mem (i l : ι) : Y i l ∈ (R : Subalgebra ℤ_[p] (PadicAlgCl p)) :=
    hR _ (by simpa using fun g ↦ congrFun₂ (hF.eventually_map_eq g) i l) (hF.norm_le_one i l)
  obtain ⟨y, hy⟩ : ∃ y : Matrix ι ι (TensorProduct ℤ_[p] Amax R),
      O.mapMatrix y = (algebraMap (PadicAlgCl p) BdRPlus).mapMatrix Y :=
    ⟨of fun i l ↦ 1 ⊗ₜ ⟨Y i l, hY_mem i l⟩, by ext; simp [O]⟩
  -- `jumpProjector w k` keeps the coordinates of weight `w`; `z` is the projection of `x`.
  let z : ι → BdRPlus := ↑W *ᵥ jumpProjector w k *ᵥ ↑W⁻¹ *ᵥ (↑) ∘ ε.repr x
  refine ⟨fun s ↦ thetaBdR (κ * z s), fun s ↦ ?_, fun γ r u hu hx h_pcr ↦ ?_⟩
  · -- (a) `e • z s` is the image under `O` of an element of `Amax ⊗ R`, so `κ` bounds it.
    exact h_bound (map_mulVec_apply_eq_smul_of_isHodgeFrame ε x w O hUU' hY_det hF hy s)
  · -- (b) Cancel `κ`; the remaining sum is the multiplicity.
    simp only [map_mul, mul_assoc, ← Finset.mul_sum, inv_mul_cancel_left₀ hκ]
    exact sum_thetaBdR_mul_trace_eq_jump_of_isHodgeFrame ε x w hF rfl γ r u hu hx h_pcr

end HodgeTateProjectors

/-!
## Goodness, jumps and killing polynomials at limits of traces

The conditions are `New.GaloisRep.IsGoodAt` (unramified off ℓ, crystalline above ℓ),
`New.GaloisRep.JumpsRelAt` (a relation on the multiplicities of the Hodge–Tate jumps) and
`New.GaloisRep.PolyKillsAt` (a polynomial kills a given element). Off ℓ these are linear relations
in the group ring, which pass to the limit because the trace form is non-degenerate
(`New.IsTraceNondeg`). Above ℓ one first bounds all jumps, so that the periods have bounded
denominators, and then reduces to such relations.
-/

section LocalLimit

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.Matrix.Module _root_.Metric _root_.IsUltrametricDist _root_.Submodule _root_.MonoidAlgebra.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.hodgeTateMaps _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.LinearMap _root_.GRHReadable.New.Period.Amax _root_.Filter

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] {E m I : Type} [Field E] [EmbeddedNumberField E] [Fintype m]
  [DecidableEq m] {ι : I → Type} [∀ η : I, Fintype (ι η)]

namespace IsTraceLimit

variable [PadicIso ℓ] {r : GalRep ℓ E m} {A : ClosurePlace} {F : Filter I}
  {a : (η : I) → ι η → PadicAlgCl ℓ} {ρ : (η : I) → ι η → PadicRep Gal(Ω/E) ℓ}

variable [NeBot F]

/-- In a chart at `A`, one Tate twist, by `χ ^ (-d)` (`tateTwistHom A d`), makes `r` and all
`ρ η i` crystalline with jumps in `[0, 2 d]` (`IsCrystallineUpTo (2 * d)`). -/
lemma exists_isCrystallineUpTo_tateTwistHom (h : IsTraceLimit r A F a ρ)
    [PadicPlaceEmbedding E A ℓ] :
    ∃ d : ℕ, IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) ⟨r⟩) ∧
      ∀ (η : I) (i : ι η), IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) (ρ η i)) := by
  -- Take `d` above all jumps. The twist of `r` is crystalline as a limit.
  have h_fin : ({k : ℤ | ∃ γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ], jump (decompRep r A) γ k ≠ 0} ∪
      {k : ℤ | ∃ (η : I) (i : ι η) (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]),
        jump (decompRep (ρ η i).rep A) γ k ≠ 0}).Finite :=
    (finite_setOf_jump_ne_zero (A := A) (σ := ⟨r⟩) h.continuous_limit).union
      h.finite_setOf_jump_approx_ne_zero
  obtain ⟨d, hd_bound⟩ := (h_fin.image Int.natAbs).bddAbove
  have h_approx (η : I) (i : ι η) :
      IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) (ρ η i)) := by
    obtain ⟨-, h_crys⟩ := h.isGoodAt_approx η i
    exact isCrystallineUpTo_tateTwistHom (h_crys.tate_twist _ viaGroupRing_tateTwistHom)
      fun γ k hk ↦ hd_bound ⟨k, .inr ⟨η, i, γ, hk⟩, rfl⟩
  -- for each `ε > 0` there is an `η` such that the trace on `r` of every `y` killed by all `ρ η i`
  -- has norm at most `ε`
  have h_close : ∀ ε > (0 : ℝ), ∃ η : I, ∀ y : ℤ_[ℓ][Gal(Ω/E)],
      (∀ i : ι η, groupRingHom (ρ η i) y = 0) → ‖(groupRingHom ⟨r⟩ y).trace‖ ≤ ε := fun ε hε ↦
    (h.eventually_norm_trace_sub_le hε).exists.imp fun η hη y hy ↦ by simpa [hy] using hη y
  have h_limit : IsCrystalline (viaGroupRing (tateTwistHom A d) ⟨r⟩) :=
    isCrystalline_of_trace_limit _ h.continuous_limit h.isTraceNondeg h_approx h.continuous_approx
      h_close
  exact ⟨d, isCrystallineUpTo_tateTwistHom h_limit fun γ k hk ↦ hd_bound ⟨k, .inl ⟨γ, hk⟩, rfl⟩,
    h_approx⟩

/-- In a chart at `A` (an embedding `PadicPlaceEmbedding E A ℓ`), the restriction of `r` to the
decomposition group at `A` is crystalline. -/
lemma isCrystalline (h : IsTraceLimit r A F a ρ) [PadicPlaceEmbedding E A ℓ] :
    IsCrystalline (decompRep r A) := by
  obtain ⟨d, ⟨h_twist_crys, -⟩, -⟩ := h.exists_isCrystallineUpTo_tateTwistHom
  -- the twist by `χ ^ d` undoes `tateTwistHom A d`
  have h_untwist (g : decompGroup Gal(Ω/E) A) (x : m → PadicAlgCl ℓ) :
      decompRep r A g x = (χ g ^ (d : ℤ)).val • viaGroupRing (tateTwistHom A d) ⟨r⟩ g x := by
    rw [viaGroupRing_tateTwistHom]
    simp [smul_smul, ← mul_pow]
  exact h_twist_crys.tate_twist d h_untwist

/-- A limit of traces of representations that are unramified or crystalline at `A` is unramified or
crystalline at `A`. -/
theorem isGoodAt (h : IsTraceLimit r A F a ρ) : IsGoodAt r A := by
  refine ⟨fun hA s hs ↦ ?_, h.isCrystalline⟩
  -- Off ℓ, the relation s - 1 = 0 on inertia passes to the limit.
  have h_unram (θ : I) (x : ι θ) : (ρ θ x).rep s = 1 := (h.isGoodAt_approx θ x).left hA s hs
  have h_rel : (r s).val - 1 = 0 :=
    matrix_eq_zero_of_relation_of_limit F h.isTraceNondeg a ρ {0} (b := fun _ ↦ 1)
      (c := fun _ ↦ 1) (fun _ ↦ by simpa using h.tendstoUniformly_trace)
      (fun _ _ ↦ .single s 1 - 1) (by simp [h_unram]) (by simp)
  exact Units.ext (sub_eq_zero.mp h_rel)

/-- Suppose the trace of `r` is the uniform limit along the nontrivial filter `F` of the sums
∑ᵢ a η i · tr (ρ η i), where the `ρ η i` are unramified or crystalline at the place `A` and are
either finitely many or share their jumps (`IsTraceLimit r A F a ρ`). Suppose also that we fix an
embedding of Ω into ℚ̄_ℓ inducing `A`, with a compatible map from the decomposition group to
Gal(ℚ̄_ℓ/ℚ_ℓ) (`PadicPlaceEmbedding E A ℓ`). Then for every `γ` and `w`, the multiplicity of the
Hodge–Tate jump `w` at `γ` of `r` restricted to the decomposition group at `A` is the limit along
`F` of ∑ᵢ a η i · (the multiplicity of `w` at `γ` for the corresponding restriction of `ρ η i`). -/
theorem tendsto_jump (h : IsTraceLimit r A F a ρ) [PadicPlaceEmbedding E A ℓ]
    (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (w : ℤ) :
    Tendsto (fun η : I ↦ ∑ i : ι η, a η i * jump (decompRep (ρ η i).rep A) γ w) F
      (nhds (jump (decompRep r A) γ w)) := by
  -- After a common twist the image `L θ` of the group ring in r and the `ρ θ x`, listed as `X θ o`,
  -- is a crystalline lattice. `exists_uniform_trace_sum_eq_jump` reads the multiplicity of w in
  -- `X θ o` as `t * ∑ s, z θ s * γ (trace at y θ s)`, with `t` independent of θ and `‖z θ s‖ ≤ 1`.
  let Δ : Subgroup Gal(Ω/E) := decompGroup Gal(Ω/E) A
  let X (η : I) : Option (ι η) → PadicRep Gal(Ω/E) ℓ := Option.elim' ⟨r⟩ (ρ η)
  obtain ⟨d, h_limit, h_approx⟩ := h.exists_isCrystallineUpTo_tateTwistHom
  have h_in (θ : I) : ∀ o : Option (ι θ),
      IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) (X θ o))
    | none => h_limit
    | some x => h_approx θ x
  have h_cont (η : I) : ∀ o : Option (ι η), Continuous (X η o).rep
    | none => h.continuous_limit
    | some x => h.continuous_approx η x
  choose L q u hL using fun η ↦ exists_finite_groupRing_quotient Δ (τ := X η) (h_cont η)
  have hL_free (η : I) : Free ℤ_[ℓ] (L η) := (hL η).free
  have hL_finite (η : I) : Module.Finite ℤ_[ℓ] (L η) := (hL η).finite
  have hq (η : I) : (⇑(q η)).Surjective := (hL η).surjective
  have hu (η : I) (o : Option (ι η)) (y : ℤ_[ℓ][Gal(Ω/E)]) :
      u η o (q η y) = groupRingHom (X η o) y :=
    (hL η).factors o y
  have h_iso {x : PadicAlgCl ℓ} : ‖γ x‖ = ‖x‖ := by
    obtain ⟨g, hg⟩ := exists_gp_eq_algHom γ
    simp [hg, ← smul_coe_Cp]
  -- In the twist the jump w is w - (-d).
  obtain ⟨t, ht⟩ := exists_uniform_trace_sum_eq_jump Δ (2 * d) (w - -d)
  choose z hz h_proj using fun θ ↦ ht (finBasis ℤ_[ℓ] (L θ)) 1 ((hL θ).isCrystallineUpTo (h_in θ))
  choose y hy using fun θ s ↦ hq θ (finBasis ℤ_[ℓ] _ s)
  let err (θ : I) (s : Fin (finrank ℤ_[ℓ] (L θ))) : PadicAlgCl ℓ :=
    (groupRingHom ⟨r⟩ (y θ s)).trace - ∑ x, a θ x * (groupRingHom (ρ θ x) (y θ s)).trace
  have h_dist (θ : I) : dist (∑ x, a θ x * jump (decompRep (ρ θ x).rep A) γ w)
      (jump (decompRep r A) γ w) = ‖t * ∑ s, z θ s * γ (err θ s)‖ := by
    have h_read (o : Option (ι θ)) :=
      h_proj θ γ ⟨.toHomUnits _⟩ (u θ o) (by simp [hu]) (by simp)
        (h_in θ o).left.isPotentiallyCrystalline
    -- `using!`: `h_read` is stated for `X θ o`, which is `r` or `ρ θ x` only up to unfolding of
    -- instances
    simpa [err, ← hy, hu, mul_sub, mul_sum, sum_comm (γ := ι _), mul_left_comm (γ _),
      dist_eq_norm', ← h_iso, ↓jump_twist_cyclotomicGp _ viaGroupRing_tateTwistHom] using!
      congr(‖$(h_read none) - ∑ x, γ (a θ x) * $(h_read x)‖).symm
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ‖t‖ * δ < ε := exists_pos_mul_lt hε ‖t‖
  filter_upwards [h.eventually_norm_trace_sub_le hδ] with θ hθ
  have h_term (s : Fin (finrank ℤ_[ℓ] (L θ))) : ‖z θ s * γ (err θ s)‖ ≤ δ := by
    have h_err : ‖err θ s‖ ≤ δ := hθ (y θ s)
    exact (norm_mul_le_of_le (hz θ s) (h_iso.trans_le h_err)).trans_eq (one_mul δ)
  calc dist (∑ x, a θ x * jump (decompRep (ρ θ x).rep A) γ w) (jump (decompRep r A) γ w)
      = ‖t * ∑ s, z θ s * γ (err θ s)‖ := h_dist θ
    _ ≤ ‖t‖ * δ :=
      norm_mul_le_of_le le_rfl (norm_sum_le_of_forall_le_of_nonneg hδ.le fun s _ ↦ h_term s)
    _ < ε := hδε

/-- Let the jump multiplicities of `ρ η i` be `R'`-related to `J' η i`. Suppose that `n` is
`R`-related to the multiplicity in `J` whenever numbers `x η i` are `R'`-related to the
multiplicities in `J' η i` and ∑ᵢ a η i · x η i tends to `n`. Then the jump multiplicities of `r`
are `R`-related to `J`. -/
theorem jumpsRelAt (h : IsTraceLimit r A F a ρ) {R R' : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ}
    {J' : (η : I) → ι η → (E →+* ℂ) → Multiset ℤ}
    (h_jump : ∀ (η : I) (i : ι η), JumpsRelAt (ρ η i).rep A R' (J' η i))
    (h_rel : ∀ (τ : E →+* ℂ) (u : ℤ) (x : (η : I) → ι η → ℕ) (n : ℕ),
      (∀ (η : I) (i : ι η), R' ((J' η i τ).count u) (x η i)) →
      Tendsto (fun η : I ↦ ∑ i : ι η, a η i * x η i) F (nhds n) →
      R ((J τ).count u) n) :
    JumpsRelAt r A R J :=
  fun _ γ _ hg u ↦ h_rel _ u _ _ (fun η i ↦ h_jump η i hg u) (h.tendsto_jump γ u)

/-- The case of `polyKillsAt` at a place `A` above `ℓ`, given by an embedding `L` of Ω in ℚ̄_ℓ.
Assume the trace of `r` is the uniform limit along `F` of ∑ᵢ `a η i`·tr `ρ η i` (`h`). Let `Q η i`
kill `s` on `ρ η i`, let all degrees be below `n`, and let the traces also converge when weighted by
each coefficient of `Q η i` and of `P` (`h_coeff`). If `(s, k)` is a Weil pair through `L` (`s⁻¹` is
a Frobenius for `ℓ ^ k`), then the restriction of `r` to the decomposition group is potentially
crystalline and `P` kills its linearized Frobenius in degree `k` (`IsKilledBy`). -/
theorem isKilledBy (h : IsTraceLimit r A F a ρ) [L : PadicPlaceEmbedding E A ℓ] {s : Gal(Ω/E)}
    (hs : s ∈ decompGroup Gal(Ω/E) A) {k n : ℕ} {P : (PadicAlgCl ℓ)[X]}
    {Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]} (hP : P.natDegree < n)
    (hQ : ∀ (η : I) (i : ι η), (Q η i).natDegree < n)
    (h_kill : ∀ (η : I) (i : ι η), PolyKillsAt (ρ η i).rep A s (Q η i))
    (h_coeff : ∀ l : ℕ, TendstoUniformly
        (fun (η : I) (g : Gal(Ω/E)) ↦
          ∑ i : ι η, a η i * (Q η i).coeff l * ((ρ η i).rep g).val.trace)
        (fun g : Gal(Ω/E) ↦ P.coeff l * (r g).val.trace) F)
    (hw : IsWeilPair (L.toGp ⟨s, hs⟩) k) :
    IsKilledBy (decompRep r A) ⟨s, hs⟩ k P := by
  -- The powers of the Weil element have bounded denominators on the twisted lattices `T θ`, and
  -- linear forms on `Amax` turn relations between them into group ring relations.
  refine ⟨h.isCrystalline.isPotentiallyCrystalline, (isBaseChange ..).algHom_ext _ _ fun v ↦ ?_⟩
  obtain ⟨t₀⟩ : Nonempty I := F.nonempty_of_neBot
  let Δ : Subgroup Gal(Ω/E) := decompGroup Gal(Ω/E) A
  let X (η : I) : Option (ι η) → PadicRep Gal(Ω/E) ℓ := Option.elim' ⟨r⟩ (ρ η)
  obtain ⟨d, h_limit, h_approx⟩ := h.exists_isCrystallineUpTo_tateTwistHom
  let α : decompGroup Gal(Ω/E) A →* ℤ_[ℓ][Gal(Ω/E)] := tateTwistHom A d
  have h_in (θ : I) (o : Option (ι θ)) : IsCrystallineUpTo (2 * d) (viaGroupRing α (X θ o)) :=
    o.rec h_limit (h_approx θ)
  have h_crys (θ : I) (o : Option (ι θ)) : IsCrystalline (decompRep (X θ o).rep A) :=
    o.rec h.isCrystalline fun x ↦ (h.isGoodAt_approx θ x).right
  have h_cont (η : I) (o : Option (ι η)) : Continuous (X η o).rep :=
    o.rec h.continuous_limit (h.continuous_approx η)
  -- The lattice `T θ` is the image of the group ring in r and the `ρ θ x`, listed as `X θ o`.
  choose T q u hT using fun η ↦ exists_finite_groupRing_quotient Δ (τ := X η) (h_cont η)
  have hT_free (η : I) : Free ℤ_[ℓ] (T η) := (hT η).free
  have hT_finite (η : I) : Module.Finite ℤ_[ℓ] (T η) := (hT η).finite
  have hq (η : I) : (⇑(q η)).Surjective := (hT η).surjective
  have hu (η : I) (o : Option (ι η)) (z : ℤ_[ℓ][Gal(Ω/E)]) :
      u η o (q η z) = groupRingHom (X η o) z :=
    (hT η).factors o z
  -- `δ : Amax` is a unit in `Bmax`, and `δ ⊗ t` lies in the span of the invariants for every
  -- crystalline lattice with jumps in [0, 2 d]; `c` is an ℓ-adic basis of `Amax`.
  obtain ⟨δ, hδ, h_unif⟩ := Lift.uniform_period_bound Δ (2 * d)
  obtain ⟨c⟩ := nonempty_adicBasis_span_natCast ℓ
  have h_span (θ : I) (N : ℕ) : (ℓ ^ (k * d)) ^ (n - N) • δ ⊗ₜ[ℤ_[ℓ]] (1 : T θ) ∈
      span Amax (fixedPeriods (actionRep ℤ_[ℓ] (T θ) ((q θ).toMonoidHom.comp α)) Amax ⊤) :=
    nsmul_mem ((h_unif (finBasis ℤ_[ℓ] (T θ)) ((hT θ).isCrystallineUpTo (h_in θ))).left 1) _
  -- `frobPow θ N` represents `linearFrob` of s ^ N on the element of `h_span`.
  choose frobPow h_frobPow using fun θ N ↦ exists_periodTensorMap_eq_linearFrob
    (fun o ↦ (h_in θ o).left.isPotentiallyCrystalline) (u := fun o ↦ (u θ o).toLinearMap)
    (by simp [hu]) (hw.pow N) (h_span θ N)
  -- The group ring elements that a linear form f reads off `frobPow θ N`.
  let relElt (f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (θ : I) (N : ℕ) : ℤ_[ℓ][Gal(Ω/E)] :=
    surjInv (hq θ) (lift (lsmul ℤ_[ℓ] (T θ) ∘ₗ f) (frobPow θ N))
  -- δ ℓ ^ (k d n) Q' (β) (1 ⊗ v) is the image of some `M θ o hQ' v ∈ Amax ⊗ _` (`hM`), and
  -- `h_read` says how each f reads that element as a relation in the `relElt f θ N`.
  have h_int (θ : I) (o : Option (ι θ)) {Q' : (PadicAlgCl ℓ)[X]} (hQ' : Q'.natDegree < n)
      (v : (X θ o).Index → PadicAlgCl ℓ) :=
    exists_periodTensorMap_eq_and_lift_eq hs hw (h_in θ o) (h_crys θ o) (q θ) (u θ o) (hu θ o) δ
      (frobPow θ) (fun N v ↦ h_frobPow θ N o v) (fun f N ↦ relElt f θ N)
      (fun f N ↦ surjInv_eq (hq θ) _) hQ' v
  choose M hM h_read using h_int
  have h_zero (f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) :
      ∑ N ∈ range n, P.coeff N • groupRingHom ⟨r⟩ (relElt f t₀ N) = 0 := by
    refine h.eq_zero_of_relation (n := n) h_coeff (relElt f)
      (fun θ x ↦ ext_iff_mulVec.mpr fun v ↦ ?_) fun θ ↦ ext_iff_mulVec.mpr fun v ↦ ?_
    · -- `Q θ x` kills s on `ρ θ x`.
      have hMx : M θ x (hQ θ x) v = 0 := by
        obtain ⟨-, h_Q_zero⟩ := (h_kill θ x).right hw
        have h_Q : (δ • (ℓ ^ (k * d) : Bmax) ^ n) • (Q θ x).eval₂
            (coeffEnd (PadicAlgCl ℓ) ((ρ θ x).Index → PadicAlgCl ℓ))
            (linearFrob (decompRep (ρ θ x).rep A) ⟨s, hs⟩ k) (1 ⊗ₜ v) = 0 := by
          rw [h_Q_zero, LinearMap.zero_apply, smul_zero]
        refine periodTensorMap_injective ((hM θ x (hQ θ x) v).trans ?_)
        rw [map_zero]
        exact h_Q
      -- `M θ x = 0`, so the value read off it is `0`
      have h_read_x := h_read θ x (hQ θ x) v f
      rw [hMx, map_zero] at h_read_x
      rw [zero_mulVec]
      exact h_read_x.symm
    · -- For r the element M does not depend on θ.
      have h_indep : M θ none hP v = M t₀ none hP v :=
        periodTensorMap_injective ((hM θ none hP v).trans (hM t₀ none hP v).symm)
      exact (h_read θ none hP v f).symm.trans
        ((congrArg _ h_indep).trans (h_read t₀ none hP v f))
  -- The coordinates of `Amax` separate points, so M vanishes; δ and ℓ are cancelled.
  have hMr : M t₀ none hP v = 0 := by
    refine tensor_eq_zero_of_separating c.eq_zero_of_coord _ fun i ↦ ?_
    -- each coordinate reads `M` as the relation `h_zero` applied to `v`
    exact (h_read t₀ none hP v _).trans
      ((congrArg (· *ᵥ v) (h_zero _)).trans (zero_mulVec v))
  -- `hM` at `t₀` for `r` (`X t₀ none` unfolds to `r`): the scaled value is `0`
  have h_scaled : (δ • (ℓ ^ (k * d) : Bmax) ^ n) •
      P.eval₂ (coeffEnd (PadicAlgCl ℓ) (m → PadicAlgCl ℓ)) (linearFrob (decompRep r A) ⟨s, hs⟩ k)
        (1 ⊗ₜ v) = 0 := by
    have h_t₀ := hM t₀ none hP v
    rw [hMr, map_zero] at h_t₀
    exact h_t₀.symm
  simpa [hδ.ne_zero, Algebra.smul_def δ, (NeZero.of_faithfulSMul ℚ_[ℓ] _ ℓ).out,
    -map_eq_zero, -isUnit_map_iff] using h_scaled

/-- If `Q η i` kills `s` on `ρ η i`, all degrees are below `n`, and the traces also converge when
weighted by each coefficient of `Q η i` and of `P`, then `P` kills `s` on `r`. -/
theorem polyKillsAt (h : IsTraceLimit r A F a ρ) {s : Gal(Ω/E)} {n : ℕ} {P : (PadicAlgCl ℓ)[X]}
    {Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]} (hP : P.natDegree < n)
    (hQ : ∀ (η : I) (i : ι η), (Q η i).natDegree < n)
    (h_kill : ∀ (η : I) (i : ι η), PolyKillsAt (ρ η i).rep A s (Q η i))
    (h_coeff : ∀ l : ℕ, TendstoUniformly
        (fun (η : I) (g : Gal(Ω/E)) ↦
          ∑ i : ι η, a η i * (Q η i).coeff l * ((ρ η i).rep g).val.trace)
        (fun g : Gal(Ω/E) ↦ P.coeff l * (r g).val.trace) F) :
    PolyKillsAt r A s P := by
  refine ⟨fun hA ↦ ?_, @fun chart hs k hw ↦ h.isKilledBy hs hP hQ h_kill h_coeff hw⟩
  -- Off ℓ, the relations `Q θ x (s) = 0` in the `ρ θ x` pass to `P (s) = 0` in `r`.
  exact h.eq_zero_of_relation (n := n) h_coeff (fun _ l ↦ .single s 1 ^ l)
    (by simp [← aeval_eq_sum_range', (h_kill _ _).left hA, hQ]) (by simp [aeval_eq_sum_range' hP])

end IsTraceLimit

end New.GaloisRep

end LocalLimit
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.WeightCongruence
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi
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

/-!
## Density of matrix coefficients of weights

A Stone–Weierstrass theorem over an ultrametric field `k`, applied to matrix coefficients of general
linear groups. For a submodule `N` of `C(X, k)`, `N / N` is the set of its multipliers.
-/

/-! ## Approximation by forms with weights free at chosen places -/

section WeightCongruence

open _root_.NumberField _root_.NumberField.IsCMField _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Submodule _root_.IsUltrametricDist _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.GRHReadable.RingHom _root_.RingHom

namespace New

variable {E : Type} [Field E] [CMType E]
  {N l : ℕ} [Fact l.Prime] [PadicIso l]
  (κ : Weight E) (w : FinPlace E) (hw : star w ≠ w) (g : GL (Fin N) (LocField w))

/-- The statement that the finite place `u` of E induced by the l-adic embedding x ↦ ιΦ_v(x̄)
attached to the infinite place `v` (`New.weightEmbedding`) is w or its conjugate w̄. -/
def InducesPlacePair (v : InfinitePlace E) : Prop :=
  let u : FinPlace E := placeOfEmb (weightEmbedding ιℓ.toRingHom v)
  u = star w ∨ u = w

attribute [local fun_prop] Continuous.if_const

end New

end WeightCongruence

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SplitCase
attribute [-instance] _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice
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

/-- The finite place `x` of `E` is induced by the `ℓ`-adic embedding `θ`, lies over the same split
place of `QuadField D` as `z`, and is apart from `y` and `u` up to conjugation. The infinite place
of the complex embedding `ιℓ⁻¹ ∘ θ` of `E` induces `x` or its conjugate, and induces neither `u` nor
its conjugate (`New.InducesPlacePair`). -/
structure New.GaloisRep.IsPlaceApart {ℓ : ℕ} {E : Type} (D : ℕ) [ThePrime ℓ] [PadicIso ℓ]
    [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield D E]
    (z y u x : FinPlace E) (θ : Ω →+* PadicAlgCl ℓ) : Prop where
  /-- The restriction of `θ` to `E` induces `x`. -/
  placeOfEmb_eq : placeOfEmb (θ.comp (algebraMap E Ω)) = x
  /-- The infinite place of `ιℓ⁻¹ ∘ θ` induces `x` or its conjugate. -/
  inducesPlacePair : InducesPlacePair (l := ℓ) x
    (NumberField.InfinitePlace.mk (RingHom.comp ιℓ.symm (θ.comp (algebraMap E Ω))))
  /-- The infinite place of `ιℓ⁻¹ ∘ θ` induces neither `u` nor its conjugate. -/
  not_inducesPlacePair : ¬InducesPlacePair (l := ℓ) u
    (NumberField.InfinitePlace.mk (RingHom.comp ιℓ.symm (θ.comp (algebraMap E Ω))))
  /-- The place of `QuadField D` below `x` is split and prime to `D`. -/
  isSplitPrimeToDisc : IsSplitPrimeToDisc (x.below (QuadField D))
  /-- The places `x` and `z` lie over the same place of `QuadField D`. -/
  below_eq : x.below (QuadField D) = z.below (QuadField D)
  /-- The place `x` is not `y`. -/
  ne_left : x ≠ y
  /-- The conjugate of `x` is not `y`. -/
  star_ne_left : star x ≠ y
  /-- The place `x` is not `u`. -/
  ne_right : x ≠ u
  /-- The conjugate of `x` is not `u`. -/
  star_ne_right : star x ≠ u

end OddRank
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.OddRank
attribute [-instance] _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Attached Galois representations in odd rank and their descent along weak base change

This file proves that eigenforms on the definite space `New.stdSpace` of odd rank over stably
unramified CM fields have attached Galois representations. It first proves a descent result along
a step of weak base change. The general odd-rank case is then reduced to the split case of
`Lib.GaloisRep.Main.SplitCase` by quadratic base changes, whose representations are glued on open
subgroups of the Galois group.

## Main definitions and results

* `New.IsWeakBaseChange.hasHeckePolyAt_of_decompGroup_le`: along a step of weak base change from f
  to f', at a split place off S and its conjugate whose decomposition group lies in the open
  subgroup N of the step, the Hecke polynomial of f passes to f'.
* `New.IsWeakBaseChange.attached_comp_stepKerInclusion`: a representation r' attached to f',
  restricted to N (`New.QZChar.stepKer`), is attached to the polynomials of f.
* `New.IsWeakBaseChange.descendsAt`: the local conditions on r' pass to every representation
  attached to f (`New.GaloisRep.DescendsAt`).
* `New.GaloisRep.sphericalCompat_of_odd`: the statement `New.GaloisRep.SphericalCompat` (an
  eigenform has an attached Galois representation, and every attached representation is compatible
  at a spherical place w) for the definite space `New.stdSpace` of odd rank over a stably unramified
  CM field (`New.HasPrimitiveRoot5040`). The split case is applied to base changes of f along
  quadratic steps. The representations obtained on open subgroups are glued
  (`New.GaloisRep.exists_attached_of_open_subgroups`), and the local properties at w descend from
  one step (`New.IsWeakBaseChange.isCompatibleAt_of_attached`).

Notions from other files:
* `New.IsWeakBaseChange` μ Z f f': the set Z is finite and, for u above w ∉ Z ∪ Z̄, sphericity
  passes from f to f' at `New.IsStepUnramifiedAt` places, and Hecke polynomials pass from f to f' at
  `New.IsMatched` places.
* `New.IsEigenform`: f ≠ 0, and almost all places w of prime norm are split and f has the Hecke
  polynomial P w at w.
* `New.GaloisRep.Attached` P r i: r is continuous with non-degenerate trace form, i (by default the
  identity) is an open map to Gal(Ω/E), and at most Frobenius elements the characteristic
  polynomials of r are ℓ-adically close to those given by P.

## Relation to the literature

Galois representations attached to forms on definite unitary groups. The form proved
is for the standard definite unitary group of odd rank over a stably unramified CM field
(`New.HasPrimitiveRoot5040`). At a place whose local compact group fixes the form,
each attached ℓ-adic representation is unramified or crystalline with the Hodge–Tate jumps of the
weight, and each Hecke polynomial there kills geometric Frobenius. Here "attached" asks, beyond
continuity and a non-degenerate trace form, only that Hecke polynomials are ℓ-adically close to
characteristic polynomials at most Frobenius elements. The construction uses ℓ-adic limits, and
quadratic base changes whose representations are glued on open subgroups of the Galois group.
Source: Chenevier, Harris, Construction of automorphic Galois
representations II, Camb. J. Math. 1 (2013), Thm 3.2.3; with Labesse, Changement de base CM et
séries discrètes (2011), Cor. 5.3, and Barnet-Lamb, Gee, Geraghty, Taylor, Potential automorphy and
change of weight (2014), Thm 2.1.1.
-/

/-!
## Descent along a step of weak base change

A continuous character χ of Gal(Ω/E) with values in ℚ/ℤ gives the field L = `New.QZChar.stepField` χ
cut out by g ↦ χ g + χ (gᶜ), the idele character `New.QZChar.ideleChar` χ, and the open subgroup
N = `New.QZChar.stepKer` χ = Gal(Ω/L) ∩ ker χ of Gal(Ω/E).

Places of Ω are valuation subrings A (`New.IsPlaceOver`, decomposition group `New.decompGroup`).
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.QZChar

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E n M M' : Type} [Field E] [CMType E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  {χ : QZChar Gal(Ω/E)} {f : Gf E n → M → ℂ} {f' : Gf (stepField χ) n → M' → ℂ}
  {S : Set (FinPlace E)} {P : FinPlace E → Polynomial ℂ}
  {P' : FinPlace (stepField χ) → Polynomial ℂ} {r' : GalRep ℓ (stepField χ) n}

/-- The subgroup Gal(Ω/L) ∩ ker χ of Gal(Ω/E), where L = `New.QZChar.stepField` χ: the elements
killed by χ and by its symmetrisation. -/
noncomputable abbrev QZChar.stepKer (χ : QZChar Gal(Ω/E)) : Subgroup Gal(Ω/E) :=
  ker (symmetrise χ) ⊓ ker χ

lemma QZChar.stepKer_le_fixingSubgroup (χ : QZChar Gal(Ω/E)) :
    stepKer χ ≤ (stepField χ).fixingSubgroup :=
  fun s hs x ↦ x.prop ⟨s, (mem_inf.1 hs).1⟩

/-- The inclusion of Gal(Ω/L) ∩ ker χ in Gal(Ω/L), where L = `New.QZChar.stepField` χ. -/
noncomputable def QZChar.stepKerInclusion (χ : QZChar Gal(Ω/E)) :
    stepKer χ →* Gal(Ω/stepField χ) :=
  (stepField χ).fixingSubgroupEquiv.toMonoidHom.comp (inclusion (stepKer_le_fixingSubgroup χ))

/-- The local conditions at the valuation subring A of Ω pass from the representation r' of
Gal(Ω/L), where L = `New.QZChar.stepField` χ, to the representation r of Gal(Ω/E). -/
structure GaloisRep.DescendsAt (χ : QZChar Gal(Ω/E)) (r' : GalRep ℓ (stepField χ) n)
    (r : GalRep ℓ E n) (A : ClosurePlace) : Prop where
  /-- If r' is of finite type at A, so is r. -/
  isFiniteTypeAt (h : IsFiniteTypeAt r' A) : IsFiniteTypeAt r A
  /-- If r' has the jumps of the weight κ pulled back to L, in rank m, then r has those of κ. -/
  hasJumpsAt {κ : Weight E} (m : ℕ) (h : HasJumpsAt r' A (jumps κ.baseChange m)) :
    HasJumpsAt r A (jumps κ m)
  /-- For s in Gal(Ω/L) ∩ ker χ, a polynomial that kills the image of s in Gal(Ω/L) for r' kills s
  for r. -/
  polyKillsAt (s : stepKer χ) (Q : Polynomial (PadicAlgCl ℓ))
    (h : PolyKillsAt r' A (stepKerInclusion χ s) Q) : PolyKillsAt r A s.val Q

end New

/-! ## The general odd-rank case -/

section QuadraticDescent

open _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Module.End _root_.GRHReadable.New.QZChar

/-- Let `ρ₀` on a normal subgroup `N₀` of `Gal(Ω/E)` and the `ρ T` on open normal subgroups `N T`
be attached to the same system `P` along the inclusions (`New.GaloisRep.Attached`: the
representation is continuous with non-degenerate trace form, the inclusion is open, and the
characteristic polynomials are `ℓ`-adically close to those of `P` at most Frobenius elements). Let
`I` be a set such that every subgroup containing `I` meets every coset of `N₀`, and such that each
conjugate of an element of `I` lies in every `N T` and is killed by `ρ T`. If every arithmetic
Frobenius element at a place `A` of `Ω` over a place `y` of prime norm lies in some `N T`, then a
representation of `Gal(Ω/E)` is attached to `P`. -/
lemma New.GaloisRep.exists_attached_of_open_subgroups {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {E n : Type} [Field E] [EmbeddedNumberField E] [CMType E] [Fintype n] [DecidableEq n]
    {P : FinPlace E → Polynomial ℂ} {N₀ : Subgroup Gal(Ω/E)} [N₀.Normal]
    {ρ₀ : N₀ →* GL n (PadicAlgCl ℓ)} (hρ₀ : Attached P ρ₀ N₀.subtype)
    {N : ℕ → Subgroup Gal(Ω/E)} [∀ T : ℕ, (N T).Normal] (N_open : ∀ T : ℕ, (N T).IsOpen)
    {ρ : (T : ℕ) → N T →* GL n (PadicAlgCl ℓ)} (hρ : ∀ T : ℕ, Attached P (ρ T) (N T).subtype)
    {I : Set Gal(Ω/E)}
    (h_gen : ∀ H : Subgroup Gal(Ω/E), I ⊆ H → ∀ g : Gal(Ω/E), ∃ h ∈ H, g * h ∈ N₀)
    (h_kill : ∀ s ∈ I, ∀ (c : Gal(Ω/E)) (T : ℕ),
      ∃ h_mem : c * s * c⁻¹ ∈ N T, ρ T ⟨c * s * c⁻¹, h_mem⟩ = 1)
    (h_frob : ∀ (y : FinPlace E) (A : ClosurePlace) (s : Gal(Ω/E)),
      y.q.Prime → IsPlaceOver A y → IsFrob A y.q s → ∃ T : ℕ, s ∈ N T) :
    ∃ R : GalRep ℓ E n, Attached P R := by
  -- Extend `ρ₀` by `1` on the largest normal subgroup `K` inside the kernels of all the `ρ T`.
  let K : Subgroup Gal(Ω/E) := (⨅ T : ℕ, (ρ T).ker.map (N T).subtype).normalCore
  -- `ρ₀` and `ρ T` are attached to the same `P`, so where both are defined they have the same
  -- traces and are conjugate, by `Q T`; and `ρ T` is trivial on `K`.
  have exists_conj (T : ℕ) : ∃ Q : GL n (PadicAlgCl ℓ), ∀ g : ↥(N₀ ⊓ N T),
      (ρ₀ (inclusion inf_le_left g)).val * Q = Q * ρ T (inclusion inf_le_right g) := by
    have normal_range {M : Subgroup Gal(Ω/E)} (h_le : N₀ ⊓ N T ≤ M) :
        (inclusion h_le).range.Normal := by
      rw [inclusion_range]
      infer_instance
    have h_left : IsTraceNondeg (ρ₀.comp (inclusion (inf_le_left : N₀ ⊓ N T ≤ N₀))) :=
      hρ₀.isTraceNondeg.comp _ (normal_range inf_le_left)
    have h_right : IsTraceNondeg ((ρ T).comp (inclusion (inf_le_right : N₀ ⊓ N T ≤ N T))) :=
      (hρ T).isTraceNondeg.comp _ (normal_range inf_le_right)
    have h_trace (g : ↥(N₀ ⊓ N T)) :
        (ρ₀ (inclusion inf_le_left g)).val.trace = (ρ T (inclusion inf_le_right g)).val.trace :=
      hρ₀.trace_eq (hρ T) _ rfl
    exact h_left.exists_conj_of_trace_eq _ (AlgHom.id (PadicAlgCl ℓ) _) h_right.hasSemiprimeSpan
      h_trace
  choose Q hQ using exists_conj
  have h_conj (T : ℕ) (g : N T) (y : Gal(Ω/E)) (hy : y ∈ K) (hgy : g.val * y ∈ N₀) :
      ρ₀ ⟨g.val * y, hgy⟩ = Q T * ρ T g * (Q T)⁻¹ := by
    obtain ⟨y, hy_ker, rfl⟩ := mem_iInf.1 (normalCore_le _ hy) T
    have h_mul : ρ T g = ρ T (g * y) := by rw [map_mul, MonoidHom.mem_ker.1 hy_ker, mul_one]
    rw [h_mul]
    exact eq_mul_inv_of_mul_eq (Units.ext (hQ T ⟨g.val * y, hgy, (g * y).prop⟩))
  have I_subset : I ⊆ (K : Set Gal(Ω/E)) := by
    refine fun s hs c ↦ mem_iInf.2 fun T ↦ ?_
    obtain ⟨h_mem, h_one⟩ := h_kill s hs c T
    exact ⟨⟨c * s * c⁻¹, h_mem⟩, h_one, rfl⟩
  -- So for every `g` there is `σ g ∈ K` with `g * σ g ∈ N₀`. As `ρ₀` kills `K ⊓ N₀`, the map
  -- `R g = ρ₀ (g * σ g)` is a homomorphism that extends `ρ₀`.
  choose σ σ_mem mul_σ_mem using h_gen K I_subset
  have ρ₀_kills (y : N₀) (hy : y.val ∈ K) : ρ₀ y = 1 := by
    simpa using h_conj 0 1 y hy (by simp)
  have ρ₀_congr {x z : N₀} (h : (z.val : Gal(Ω/E) ⧸ K) = x.val) : ρ₀ x = ρ₀ z :=
    ρ₀.eq_iff.2 (ρ₀_kills (z⁻¹ * x) (QuotientGroup.eq.1 h))
  have ρ₀_mul (g g' : Gal(Ω/E)) : ρ₀ ⟨g * g' * σ (g * g'), mul_σ_mem (g * g')⟩ =
      ρ₀ ⟨g * σ g, mul_σ_mem g⟩ * ρ₀ ⟨g' * σ g', mul_σ_mem g'⟩ := by
    rw [← map_mul]
    exact ρ₀_congr (by simp [σ_mem])
  let R : GalRep ℓ E n := .mk' (fun g ↦ ρ₀ ⟨g * σ g, mul_σ_mem g⟩) ρ₀_mul
  have R_eq (x : N₀) : ρ₀ x = R x := ρ₀_congr (by simp [σ_mem])
  -- `R` agrees with `ρ₀` on the open subgroup `N₀`, and both have the same image.
  have R_cont : Continuous R := by
    have h_cont : Continuous fun x : N₀ ↦ R x := hρ₀.continuous.congr R_eq
    exact continuous_of_continuousAt_one R fun W hW ↦
      hρ₀.isOpenMap.nhds_le 1 (h_cont.tendsto 1 hW)
  have R_nondeg : IsTraceNondeg R := by
    intro x hx h_zero
    have h_range : (Set.range fun g : Gal(Ω/E) ↦ (R g).val) ⊆
        Set.range fun g : N₀ ↦ (ρ₀ g).val := by simp [R, Set.range_subset_iff]
    exact hρ₀.isTraceNondeg x (Submodule.span_mono h_range hx) fun g ↦ by rw [R_eq, h_zero]
  have R_conj (T : ℕ) (g : N T) : R g = Q T * ρ T g * (Q T)⁻¹ :=
    h_conj T g (σ g) (σ_mem g) (mul_σ_mem g)
  refine ⟨R, R_cont, R_nondeg, .id, fun η hη V hV hV_ne ↦ ?_⟩
  -- By Chebotarev `V` holds a Frobenius element at a place of prime norm, so `V` meets some
  -- `N T`. The estimate for `ρ T` on an open part `O` of `V ∩ N T` passes to its conjugate `R`.
  obtain ⟨y, -, hy, A, hA, s, s_mem_V, s_frob, -⟩ := chebotarev hV hV_ne Set.finite_empty
  obtain ⟨T, s_mem_N⟩ : ∃ T : ℕ, s ∈ N T := h_frob y A s hy hA s_frob
  obtain ⟨O, hO, O_open, O_nonempty, h_close⟩ :=
    (hρ T).eventually_norm_coeff_le hη (V ∩ N T) (hV.inter (N_open T)) ⟨s, s_mem_V, s_mem_N⟩
  refine ⟨O, hO.trans Set.inter_subset_left, O_open, O_nonempty, ?_⟩
  filter_upwards [h_close] with v hv B g hv_prime hB g_frob hg
  have g_mem : g ∈ N T := Set.mem_of_mem_inter_right (hO hg)
  have h_charpoly : (R g).val.charpoly = (ρ T ⟨g, g_mem⟩).val.charpoly := by
    simp [R_conj T ⟨g, g_mem⟩]
  simpa [h_charpoly] using hv B g hv_prime hB g_frob hg ⟨g, g_mem⟩ rfl

end QuadraticDescent
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.HeckeTransfer
attribute [-instance] _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.CharUnramifiedAt end GRHReadable.New.CharUnramifiedAt
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.HeckeChar end GRHReadable.New.HeckeChar
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke polynomials pass through a theta lift

Let `w` be a split place of norm q, let S and T be hermitian spaces of ranks n and n + k, and let
the characters `a`, `b` be unramified at `w`. On the vacuum at `w` of the Weil representation
`New.pairWeil S T a b`, the Hecke operators of S and of T count subspaces of the kernels of an
integral matrix and of its transpose modulo `w`. By the q-binomial theorem the Hecke polynomial for
T at `w` is then the rescaled polynomial for S at w̄ times ∏_{l<k}(1 − q^l X), which is
`New.SiegelWeil.qPochhammer q k X`. This identity passes to theta lifts.

## Main definitions and results

* `New.AutChar.frobValue`: the complex number `χ(ϖ_w) q_w^(N/2)`, with
  `χ = New.AutChar.spaceChar a N` and `N = Fintype.card n`.
* `New.SiegelWeil.heckePolyOp_pairWeilTarget`: the identity on the vacuum.
  `New.SiegelWeil.hecke_transfer_of_equivariant` is its image under an equivariant linear map.
* `New.SiegelWeil.hecke_transfer_of_pairing`, `New.SiegelWeil.lift_swap_heckePolyOp`: the transfer
  through an equivariant bilinear map and through the transposed theta lift.
* `New.SiegelWeil.hasHeckePolynomial_of_pairing`, `New.SiegelWeil.hasHeckePolynomial_formLift`: the
  Hecke polynomial of a lift.
* `New.SiegelWeil.hasHeckePolynomial_qPochhammer`: the Hecke polynomial of a fixed vector.

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.
* `New.ofSplitPlace`: the map GL_n(E_w) → G_f, g ↦ the unitary element that is g at w and 1 off w,
  w̄.
* `New.LocField`: the completion E_w of E at the finite place w.

## Relation to the literature

Known result: the unramified theta correspondence for GL_n, stated for operators. Compare R. Howe,
θ-series and invariant theory, Corvallis 1979; S. Rallis, Langlands' functoriality and the Weil
representation, Amer. J. Math. 104 (1982); S. Kudla, On the local theta-correspondence, Invent.
Math. 83 (1986).
-/

/-!
## The value at a uniformiser of the character attached to a character of [U(1)]

In this section, `a` is a character of `[U(1)]` (`New.AutChar`), `n` is a finite index type of
cardinality `N`, and `w` is a finite place.
-/

/-!
## Transfer of Hecke polynomials through the Weil representation

The Hecke polynomial `New.heckePolyOp π hw X` is the operator ∑_i (−X)^i q^(i choose 2) T_{w,i};
`New.heckePolyCoeff X U` = (−X)^i q^(i choose 2) for a subspace U of dimension i, and
`New.basicCosetRep U` is a coset representative in T_{w,i} with kernel U mod w.

Here `hw` is a proof that w is split.

`New.pairWeil S T a b` is the Weil representation of U(S) × U(T) twisted by the characters a, b; a
vacuum at w is a datum fixed by `projOn {w}`, the averaging operator over integral vectors at w and
w̄; K_w = `New.maxCompactAt n w` is the part above w and w̄ of the maximal compact subgroup.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.AutChar _root_.GRHReadable.New.HeckeChar _root_.Valued _root_.GRHReadable.New.Space _root_.GRHReadable.New.G _root_.GRHReadable.New.CharUnramifiedAt
open _root_.Finset hiding card
open _root_.GRHReadable.Finset

section Transfer

variable {E n m W Z : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {w : FinPlace E} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  {π : Representation ℂ (Gf E n) W} {a b : AutChar E} {k : ℕ}

/-! ### Hecke polynomials as sums over subspaces of the residue space -/

lemma FinPlace.coe_q_eq_sq_sqrt : (w.q : ℂ) = √w.q ^ 2 := mod_cast by simp

/-! ### The Hecke polynomial of a character -/

end Transfer

/-! ### A maximum principle -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.AllRanks
attribute [-instance] _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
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

section SphericalAllRanks

open _root_.GRHReadable.New _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Filter _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.AutChar _root_.Metric _root_.Units _root_.NumberField.Units
open scoped _root_.Classical

/-- If `P` and `Q` kill `s` for `r` at `A`, so does `P + Q`. -/
lemma New.GaloisRep.PolyKillsAt.add {ℓ : ℕ} {E n : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [Fintype n] [DecidableEq n] {r : GalRep ℓ E n} {A : ClosurePlace}
    {s : Gal(Ω/E)} {P Q : (PadicAlgCl ℓ)[X]} (hP : PolyKillsAt r A s P) (hQ : PolyKillsAt r A s Q) :
    PolyKillsAt r A s (P + Q) := by
  grind [PolyKillsAt, Period.IsKilledBy, eval₂_add]

/-- If `P * a` and `P * b` kill `s` for `r` at `A`, and `a` and `b` are coprime, then `P` kills
`s`. -/
lemma New.GaloisRep.PolyKillsAt.of_mul_of_isCoprime {ℓ : ℕ} {E n : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [Fintype n] [DecidableEq n] {r : GalRep ℓ E n} {A : ClosurePlace}
    {s : Gal(Ω/E)} {P a b : (PadicAlgCl ℓ)[X]} (ha : PolyKillsAt r A s (P * a))
    (hb : PolyKillsAt r A s (P * b)) (hab : IsCoprime a b) :
    PolyKillsAt r A s P := by
  obtain ⟨u, v, huv⟩ := hab
  -- A sum of two killing polynomials kills, and so does a multiple of one.
  have hP_eq : P = P * a * u + P * b * v := by linear_combination -P * huv
  rw [hP_eq]
  exact (ha.of_dvd (dvd_mul_right _ u)).add (hb.of_dvd (dvd_mul_right _ v))

/-- Let `ρ`, of rank `card n + card T`, be attached to the polynomials `P w * ∏ l, (X - c l w)`.
Suppose that at most Frobenii `P w` is monic of degree `card n` (`hP_monic`) and `ιℓ (c l w)` is the
value of the continuous character `ψ l` at the Frobenius element (`hψ_val`). Along Frobenii
tending to `g`, minus the coefficient of degree `card n - 1` of `P w` (the sum of its roots) tends
to `tr ρ g - ∑ l, ψ l g`. -/
lemma New.GaloisRep.Attached.tendsto_trace_sub {ℓ : ℕ} {E n m T : Type} [ThePrime ℓ] [PadicIso ℓ]
    [Field E] [EmbeddedNumberField E] [Fintype n] [Nonempty n] [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype T] {P : FinPlace E → ℂ[X]} {c : T → FinPlace E → ℂ} {ρ : GalRep ℓ E m}
    {ψ : T → Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}
    (hρ : Attached (P * fun w : FinPlace E ↦ ∏ l : T, (X - C (c l w))) ρ)
    (hcard : Fintype.card m = Fintype.card n + Fintype.card T) (hψ : ∀ l : T, Continuous (ψ l))
    (hP_monic : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (P y.place).IsMonicOfDegree (Fintype.card n))
    (hψ_val : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, ∀ l : T,
      (ψ l y.frob).val = ιℓ (c l y.place))
    (g : Gal(Ω/E)) :
    Tendsto (fun y : FrobeniusDatum E ↦ -ιℓ ((P y.place).coeff (Fintype.card n - 1)))
      (mostFrobeniiAt E g) (nhds ((ρ g).val.trace - ∑ l : T, (ψ l g).val)) := by
  -- `tr ρ g` is minus the coefficient of degree `card m - 1` of `det (X - ρ g)`, the limit of that
  -- coefficient of `P w * ∏ l, (X - c l w)`; this coefficient is additive for monic products.
  rw [trace_eq_neg_charpoly_coeff]
  let R (w : FinPlace E) : ℂ[X] := ∏ l : T, (X - C (c l w))
  have h_charpoly : Tendsto
      (fun y : FrobeniusDatum E ↦ ιℓ ((P y.place * R y.place).coeff (card m - 1)))
      (mostFrobeniiAt E g) (nhds ((ρ g).val.charpoly.coeff (card m - 1))) :=
    hρ.tendsto_charpoly_coeff g (card m - 1)
  have h_chars : Tendsto (fun y : FrobeniusDatum E ↦ ∑ l : T, (ψ l y.frob).val)
      (mostFrobeniiAt E g) (nhds (∑ l : T, (ψ l g).val)) :=
    tendsto_mostFrobeniiAt fun g : Gal(Ω/E) ↦ ∑ l : T, (ψ l g).val
  have h_coeff : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      -ιℓ ((P y.place * R y.place).coeff (card m - 1)) - ∑ l : T, (ψ l y.frob).val =
        -ιℓ ((P y.place).coeff (card n - 1)) := by
    filter_upwards [hP_monic, hψ_val] with y hy_monic hy_val
    have h_next : (P y.place * R y.place).nextCoeff =
        (P y.place).nextCoeff + (R y.place).nextCoeff :=
      hy_monic.monic.nextCoeff_mul (monic_prod_X_sub_C (fun l ↦ c l y.place) univ)
    -- `↓`: `prod_X_sub_C_nextCoeff` must act before `nextCoeff` is unfolded.
    simpa [R, hy_val, ↓prod_X_sub_C_nextCoeff, nextCoeff, hy_monic.monic.natDegree_mul,
      hy_monic.natDegree_eq, hcard, monic_prod_X_sub_C, sub_eq_iff_eq_add'] using
      congrArg (fun z : ℂ ↦ -ιℓ z) h_next
  exact (h_charpoly.neg.sub h_chars).congr' (mem_inf_of_left h_coeff)

/-- Let `ρ` be attached to `P * R`, where at most Frobenii `ιℓ (R w)` is `∏ l, (X - ψ l s)`, with
`s` the Frobenius element and `ψ l` continuous characters. A representation `r` with
non-degenerate trace form and trace `tr ρ - ∑ l, ψ l` is attached to `P`. -/
lemma New.GaloisRep.Attached.of_trace_sub {ℓ : ℕ} {E n m T : Type} [ThePrime ℓ] [PadicIso ℓ]
    [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype T] {P R : FinPlace E → ℂ[X]} {ρ : GalRep ℓ E m} {r : GalRep ℓ E n}
    {ψ : T → Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ} (hρ : Attached (P * R) ρ) (hψ : ∀ l : T, Continuous (ψ l))
    (hr_nondeg : IsTraceNondeg r)
    (htr : ∀ g : Gal(Ω/E), (ρ g).val.trace - ∑ l : T, (ψ l g).val = (r g).val.trace)
    (hR : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (R y.place).map ιℓ.toRingHom = ∏ l : T, (X - C (ψ l y.frob).val)) :
    Attached P r := by
  -- `r` is continuous because its trace is.
  have hρ_cont : Continuous ρ := hρ.continuous
  have h_diff_cont : Continuous fun g : Gal(Ω/E) ↦ (ρ g).val.trace - ∑ l : T, (ψ l g).val := by
    fun_prop
  refine ⟨hr_nondeg.continuous_of_trace (h_diff_cont.congr htr), hr_nondeg, IsOpenMap.id,
    fun η hη ↦ ?_⟩
  filter_upwards [hρ.eventually_norm_coeff_le hη, hR] with y hy hRy
  -- Comparing traces of powers factors the characteristic polynomial of `ρ`.
  have h_trace_pow (k : ℕ) : ((ρ y.frob).val ^ k).trace =
      ((r y.frob).val ^ k).trace + ∑ l : T, (ψ l y.frob).val ^ k := by
    simpa [sub_eq_iff_eq_add] using htr (y.frob ^ k)
  have hchar :
      (ρ y.frob).val.charpoly = (r y.frob).val.charpoly * ∏ l : T, (X - C (ψ l y.frob).val) :=
    charpoly_eq_mul_of_trace_pow_add (ρ y.frob).val univ (fun l ↦ (ψ l y.frob).val) h_trace_pow
  -- Cancel the monic factor from the approximation for `ρ`.
  refine forall_eq.mpr
    (norm_coeff_le_of_mul_monic (monic_prod_X_sub_C (fun l ↦ (ψ l y.frob).val) univ) ?_)
  simpa [sub_mul, hchar, ← hRy] using hy

/-- Let `ρ 0`, `ρ 1` be attached to the polynomials `P w * ∏ l, (X - c i l w)`. Suppose that at most
Frobenii `P w` is monic of degree `card n` (`hP_monic`) and `ιℓ (c i l w)` is the value of the
continuous character `ψ i l` at the Frobenius element (`hψ_val`), and that no `ψ 0 l` equals a
`ψ 1 l'`. Then some representation of rank `card n` is attached to `P`, and every representation
`r` attached to `P` has trace `tr ρ i - ∑ l, ψ i l` for both `i`. -/
lemma New.GaloisRep.Attached.exists_attached_of_mul_prod {ℓ : ℕ} {E n m T : Type} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [EmbeddedNumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m] [Nonempty m] [Fintype T] {P : FinPlace E → ℂ[X]}
    {c : Fin 2 → T → FinPlace E → ℂ} {ρ : Fin 2 → GalRep ℓ E m}
    {ψ : Fin 2 → T → Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}
    (hρ : ∀ i : Fin 2, Attached (P * fun w : FinPlace E ↦ ∏ l : T, (X - C (c i l w))) (ρ i))
    (hcard : Fintype.card m = Fintype.card n + Fintype.card T)
    (hψ : ∀ (i : Fin 2) (l : T), Continuous (ψ i l)) (hne : ∀ l l' : T, ψ 0 l ≠ ψ 1 l')
    (hP_monic : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (P y.place).IsMonicOfDegree (Fintype.card n))
    (hψ_val : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      ∀ (i : Fin 2) (l : T), (ψ i l y.frob).val = ιℓ (c i l y.place)) :
    (∃ r : GalRep ℓ E n, Attached P r) ∧
    ∀ r : GalRep ℓ E n, Attached P r → ∀ (i : Fin 2) (g : Gal(Ω/E)),
      (r g).val.trace = (ρ i g).val.trace - ∑ l : T, (ψ i l g).val := by
  -- Both `tr ρ i - ∑ l, ψ i l` are the limit of minus a coefficient of `P w`, so they agree, and
  -- cancelling the characters gives a representation with this trace.
  have htrace (g : Gal(Ω/E)) (i : Fin 2) :
      Tendsto (fun y : FrobeniusDatum E ↦ -ιℓ ((P y.place).coeff (Fintype.card n - 1)))
        (mostFrobeniiAt E g) (nhds ((ρ i g).val.trace - ∑ l : T, (ψ i l g).val)) :=
    (hρ i).tendsto_trace_sub hcard (hψ i) hP_monic (hψ_val.mono fun _ hy_val ↦ hy_val i) g
  obtain ⟨r₀, hnd, hr₀⟩ : ∃ r₀ : GalRep ℓ E n, IsTraceNondeg r₀ ∧
      ∀ g : Gal(Ω/E), (ρ 0 g).val.trace - ∑ l : T, (ψ 0 l g).val = (r₀ g).val.trace :=
    IsTraceNondeg.exists_cancel_chars hcard (fun i ↦ (hρ i).isTraceNondeg) hne
      fun i g ↦ eq_add_of_sub_eq (tendsto_nhds_unique (htrace g i) (htrace g 0))
  refine ⟨⟨r₀, (hρ 0).of_trace_sub (hψ 0) hnd hr₀ ?_⟩, fun r hr i g ↦ ?_⟩
  · filter_upwards [hψ_val] with y hy_val
    simp [hy_val, Polynomial.map_prod]
  · -- The trace of `r` is the same limit.
    rw [trace_eq_neg_charpoly_coeff]
    exact tendsto_nhds_unique (hr.tendsto_charpoly_coeff g (Fintype.card n - 1)).neg (htrace g i)

/-- Let `σ` be attached to `Q` and let `ν` be a continuous character. Suppose that at most Frobenii
`ν` takes the value `ιℓ (z w)`, `Q w` is monic of degree `card m`, and `Q w` with its roots
multiplied by `z w` is `P w`. Then the twist of `σ` by `ν` is attached to `P`. -/
lemma New.GaloisRep.Attached.twistByChar_of_scaleRoots_eq {ℓ : ℕ} {E m : Type} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [EmbeddedNumberField E] [IsCMField E] [Fintype m] [DecidableEq m]
    {P Q : FinPlace E → ℂ[X]} {z : FinPlace E → ℂ} {σ : GalRep ℓ E m}
    {ν : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ} (hσ : Attached Q σ) (hν : Continuous ν)
    (hev : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, (ν y.frob).val = ιℓ (z y.place) ∧
      (Q y.place).IsMonicOfDegree (Fintype.card m) ∧
      (Q y.place).scaleRoots (z y.place) = P y.place) :
    Attached P (twistByChar ν σ) := by
  have hσ_cont : Continuous σ := hσ.continuous
  refine ⟨.of_coeHom_comp (.smul (by fun_prop) (by fun_prop)), hσ.isTraceNondeg.twist ν,
    IsOpenMap.id, fun η hη ↦ ?_⟩
  filter_upwards [hσ.eventually_norm_coeff_le hη, hev] with y hy ⟨hν_val, hQ_monic, hQ_scale⟩
  -- Twisting scales the roots by the value of `ν`, of norm one, so each coefficient of the
  -- difference keeps its norm.
  have hν_norm : ‖(ν y.frob).val‖ = 1 := norm_eq_one_of_continuous hν y.frob
  have hy_frob (i : ℕ) : ‖(σ y.frob).val.charpoly.coeff i - ιℓ ((Q y.place).coeff i)‖ ≤ η := by
    simpa [coeff_sub, coeff_map] using hy y.frob rfl i
  simpa [← hQ_scale, Units.smul_def, charpoly_smul_coeff, hQ_monic.natDegree_eq, ← hν_val,
    mul_comm (ιℓ _), ← mul_sub, hν_norm] using hy_frob

end SphericalAllRanks

/-!
## Isotypic spaces of eigenforms and their Galois representations

Decomposition of algebraic modular forms on a definite unitary group by their Hecke eigenvalues at
almost all places. `V.forms κ` is the space of forms of weight `κ`, `V.formTranslation κ` the action
of the finite adelic group on it by right translation, and `New.heckeSplit` the Hecke operator
`T_{w,j}` at a split place `w`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.LocalGlobal.LabelCompatibility
attribute [-instance] _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame exponents of inertia and local-global compatibility for labelled forms

Let `w` be a finite place of `E` whose residue field `k_w` has order `q`, let `A` be a valuation
subring of an algebraic closure `Ω` lying over `w`, and let `T` be an injective complex-valued
multiplicative character of an algebraically closed extension `K` of `k_w`.

## Main definitions and results

* `New.GaloisRep.IsTameExponent w A T f s a`: the inertial element `s` moves a `(q ^ f - 1)`-th root
  of a uniformiser by the root of unity that `T` reads as `exp (2πi a / (q ^ f - 1))`.
* `New.GaloisRep.IsLabelledAt`: for a polynomial `c` over the residue field, the polynomial with
  roots `ιℓ ((T ^ a) x)` satisfies a given condition at each such `s`. Here `x` runs over the roots
  of `c`, `ιℓ` is the fixed map from `ℂ` to `PadicAlgCl ℓ`, and `T ^ a` is the `a`-th power of the
  character `T`.
* `New.GaloisRep.IsTameExponent.pow_apply_charName`: comparison with the local Artin map, for
  characters of `k_wˣ`.
* `New.GaloisRep.exists_isTameExponent`: exponents exist when `f` is a factorial.
* `New.GaloisRep.Attached.isLabelledAt`: if an eigenform has, at a split place `w`, a type for
  `GL n` of the residue field given by a label (`New.HasProductLabel`: a polynomial `c` of degree
  `d` and characters `χ l` with multiplicities `t l`, where `d + ∑ l, t l` is the rank and the roots
  of `c` and the names of the `χ l` are all distinct), then inertia at `w` acts on the attached
  Galois representation through the tame characters given by the roots of the polynomial of the
  label (`New.GaloisRep.IsLabelledAt`, `New.GaloisRep.IsTameExponent`). The proof uses base changes
  of prime degree in which `w` is inert to reduce to the case where `c` splits into linear factors.
  That case follows from `New.GaloisRep.Attached.local_global_of_eigencharacter` applied to local
  units.

Notions from other files:
* `New.IsPlaceOver A w`: the valuation subring `A` of `Ω` lies over `w`, that is, an integer of `E`
  is in the maximal ideal of `A` exactly when it lies in `w`.
* `New.Cohomology.centrePrime Ω A`: the integers of `Ω` that lie in the maximal ideal of `A`.
* `New.charName T χ`: the unit of `k_w` that names the character `χ` of `k_wˣ`; the map `χ ↦ x_χ` is
  an isomorphism from the character group of `k_wˣ` to `k_wˣ` that depends on `T`.
* `New.GaloisRep.PolyKillsAt r A s Q`: the polynomial `Q` kills `r s` if `ℓ` is a unit at `A`, and
  kills the action of `s` on the periods of `r` if `A` lies above `ℓ`.

## Relation to the literature

Known result: Local-global compatibility at tame level, away from ℓ and at ℓ. Here it is proved only
at split places, for depth-zero types induced from a squarefree type and characters of the
determinant. It is stated as polynomials that kill inertia elements, without the local Langlands
correspondence, and it is reduced by cyclic base change to the case of sorted tame Iwahori
eigencharacters. Source: Harris, Taylor, The geometry and cohomology of some simple Shimura
varieties (2001); Taylor, Yoshida, J. Amer. Math. Soc. 20 (2007); Barnet-Lamb, Gee, Geraghty,
Taylor, Local-global compatibility for l = p, II (2014), Thm 1.1.

See also `Lib.ClassField.Local.ArtinMap`.
-/

/-! ## Tame exponents of inertial elements and inertia acting through labels -/

namespace New.GaloisRep

open _root_.NumberField _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.IsAlgClosed _root_.IsLocalRing _root_.GRHReadable.RingHom _root_.RingHom _root_.algebraMap

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [EmbeddedNumberField E]
  (w : FinPlace E) (A : ClosurePlace)
  {K : Type} [Field K] [Algebra (ResField w) K]
  (T : MulChar K ℂ) [IsFaithfulMulChar K T] (f : ℕ) (s : Gal(Ω/E)) (a : ℕ)

/-- The automorphism `s` has tame exponent `a` at level `f`. With `q = w.q` the order of the residue
field `k_w` and `Q = q ^ f`: (a) `A` lies over `w`; (b) `f ≠ 0`; (c) `s` lies in the inertia group
of `A`; and there are (d) a ring homomorphism `φ : 𝓞 Ω →+* K` that kills the centre of `A` and
extends the map `𝓞 E → k_w → K`, (e) a uniformiser `π ∈ E` and `z ∈ Ω` with `z ^ (Q - 1) = π`, and
(f) an integer `t` of `Ω` equal to `s z / z` with `T (φ t) = exp (2πi / (Q - 1)) ^ a`. -/
def IsTameExponent : Prop :=
  IsPlaceOver A w ∧ f ≠ 0 ∧
  s ∈ inertiaGroup Gal(Ω/E) A ∧
  ∃ (φ : 𝓞 Ω →+* K) (π : E) (z : Ω) (t : 𝓞 Ω),
    centrePrime Ω A ≤ ker φ ∧
    (∀ x : 𝓞 E,
      φ (algebraMap (𝓞 E) (𝓞 Ω) x) = algebraMap (ResField w) K (algebraMap (𝓞 E) (ResField w) x)) ∧
    IsUniformiser A π ∧
    z ^ (w.q ^ f - 1) = algebraMap E Ω π ∧
    (t : Ω) = s z / z ∧
    T (φ t) = Complex.exp (2 * Real.pi * Complex.I / (w.q ^ f - 1 : ℕ)) ^ a

variable {w A f s a}

open _root_.GRHReadable.Nat _root_.Nat

-- Without this, `IsDomain K` is found through the faithful character of the section variables.
attribute [-instance] New.Variety.IsAbsIntegrallyClosedLocal.toIsDomain in
/-- Inertia acts through the tame characters of level `f` given by the roots of `c`. This is in the
sense of the relation `P` between automorphisms and polynomials (such as "the polynomial kills the
image of `s`"). Whenever `s` has tame exponent `a` (`New.GaloisRep.IsTameExponent`), `P` holds for
`s` and `∏ x, (X - ιℓ ((T ^ a) x))`. The product is over the roots `x` of `c` in `K`, with
multiplicity. Here `T ^ a` is the `a`-th power of the character `T`. -/
def IsLabelledAt {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] (A : ClosurePlace) (T : MulChar K ℂ) (f : ℕ)
    (P : Gal(Ω/E) → (PadicAlgCl ℓ)[X] → Prop) (c : (ResField w)[X]) :
    Prop :=
  ∀ ⦃s : Gal(Ω/E)⦄ ⦃a : ℕ⦄,
    IsTameExponent w A T f s a → P s ((c.aroots K).map fun x : K ↦ X - C (ιℓ ((T ^ a) x))).prod

end New.GaloisRep

/-! ## Local-global compatibility at a split place for a labelled form -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.BesselVector
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Bessel vector at the finite places

Let `A` collect finitely many finite places, with integers `R` and character `ψ`, and let `F` be a
large lattice datum of modulus `g` for the unitary group `T.G`. Write `𝖴 = T.besselU`, `K(g)` for
the principal congruence subgroup and `K = K(1)`, and let `K(g) ≤ Z ≤ K`. This file constructs a cut
Bessel function from the translates of the Bessel character by the cosets of `K(g)` in `Z`, and
computes its correlations and norms.

## Main definitions and results

* `New.Floors.IntegralPlace.extendedBesselChar`: the Bessel character of `𝖴`, extended to `𝖴 K(g)`
  and by zero outside it.
* `New.Floors.PlaceData.IntermediateGroup.besselVector`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.isCut_besselVector`: the vector of its translates by
  the cosets of `K(g)` in `Z`; it is a cut Bessel function.
* `New.Floors.IntegralPlace.IsLargeLatticeData.unipotentMass_mul_inner_besselVector`: its
  correlations as integrals over `𝖴` of the extended character, cut off by `Z`.
* `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_enorm_sq_besselVector`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.pairingNormSq_mul_le_massRatio`: its norms.

Notions from other files:
* `New.Shape.Form.besselU`: the Bessel unipotent group `𝖴` of the block upper unitriangular
  isometries of `T.splitGram`.
* `New.simpleRootSum`: the sum `σ(s)` of the entries of `s` just above the diagonal of its block on
  the frame vectors.
* `New.unitaryLevel`: `unitaryLevel R g J` is the group `K(g)` of integral isometries of `J` that
  are congruent to `1` modulo the unit `g`.
* `New.Floors.PlaceData`: the data `F` of a place, among them the modulus `F.levelUnit`, the compact
  set `F.boxSet` and the measures whose product over all floors is `F.groupMeasure`.
* `New.Floors.PlaceData.IsCut`: a Bessel function of frequency `F.levelUnit⁻¹` that vanishes off the
  translates of `F.boxSet` by `𝖴`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.InnerProductSpace _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.SemilocalField _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A}

section Phase

open scoped _root_.Classical in
/-- The function χ_g on the unitary group: equal to ψ(σ(u) / g) on u K(g) for `u` in the Bessel
unipotent group 𝖴 = `besselU`, and to 0 off 𝖴 K(g). Here ψ is the character of the place,
σ = `simpleRootSum` is the sum of the entries at the simple roots, and K(g) is the principal
congruence subgroup of level `g`. The value does not depend on the chosen `u`: see
`extendedBesselChar_eq`. -/
def IntegralPlace.extendedBesselChar (g : Aˣ) (z : T.G) : ℂ :=
  if h : ∃ u ∈ T.besselU, u⁻¹ * z ∈ unitaryLevel integers g T.splitGram then
    P.ψ (g⁻¹.val * simpleRootSum h.choose)
  else
    0

end Phase

variable [IsHermitianUnit T.splitGram]

/-- The type of all subgroups Z with K(g) ≤ Z ≤ K. Here K(g) = `F.congruenceSubgroup` is the
principal congruence subgroup of the place datum `F` and K is the integral unitary group. -/
abbrev PlaceData.IntermediateGroup (F : PlaceData ι T (m + 1)) : Type :=
  ↥(Set.Icc F.congruenceSubgroup (unitaryLevel integers 1 T.splitGram))

/-- The number ϰ(Z) = ∫_G |∫_Z χ_g(y x y⁻¹) dy|² dx for a subgroup `Z` of the unitary group G, both
integrals for the measure `F.groupMeasure`, with χ_g = `New.Floors.IntegralPlace.extendedBesselChar
F.levelUnit`. -/
def PlaceData.massIntegral (F : PlaceData ι T (m + 1)) (Z : Subgroup T.G) : ℝ≥0∞ :=
  ∫⁻ x : T.G, ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2
    ∂F.groupMeasure

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

/-- Every intermediate group `Z` of the place datum `F` lies in
`unitaryLevel integers 1 T.splitGram`, the group of unitary elements with integral entries. -/
theorem PlaceData.IntermediateGroup.le_unitaryLevel_one (Z : F.IntermediateGroup) :
    Z.val ≤ unitaryLevel integers 1 T.splitGram :=
  Z.prop.2

/-- The cosets K(g) a of K(g) = `F.congruenceSubgroup` in a group `Z` with K(g) ≤ Z ≤ K, for a in
`Z`. -/
def PlaceData.IntermediateGroup.Cosets (Z : F.IntermediateGroup) : Type :=
  Quotient (rightRel (F.congruenceSubgroup.subgroupOf Z))

/-- The group K(g) has finitely many cosets in `Z`. -/
instance instFintypeCosets : Fintype Z.Cosets :=
  -- The open subgroup K(g) has finite index in the compact integral group, hence in `Z`.
  letI : Fintype (Z ⧸ F.congruenceSubgroup.subgroupOf Z) :=
    fintypeOfIndexNeZero fun h_zero ↦
      unitaryLevel_open_compact.2.relIndex_ne_zero unitaryLevel_open_compact.1
        (relIndex_eq_zero_of_le_right Z.le_unitaryLevel_one h_zero)
  fintypeQuotientRightRel

/-- The number vol(Z) · vol(K(g)) / fl² for a group `Z` with K(g) ≤ Z ≤ K, where
vol = `F.groupMeasure`, K(g) = `F.congruenceSubgroup` and fl = `F.unipotentMass`. -/
def PlaceData.IntermediateGroup.massRatio (Z : F.IntermediateGroup) : ℝ≥0∞ :=
  F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup / F.unipotentMass ^ 2

/-- The finite Bessel vector of `y`: its coordinate at the coset K(g) z in `Z` is χ_g(y z⁻¹), with
χ_g = `extendedBesselChar F.levelUnit`. The definition uses a chosen representative z of each
coset. -/
def PlaceData.IntermediateGroup.besselVector (y : T.G) : EuclideanSpace ℂ Z.Cosets :=
  WithLp.toLp 2 fun c ↦ extendedBesselChar F.levelUnit (y * c.out.val⁻¹)

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.FiberMeasures
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fiber measures of the standard form, and the top quadric by its last entry

At a finite place and in rank at least two, the volume of `κ → A` disintegrates along `ω ↦ ω* ω`
into the fiber measures `Place.normFiberMeasure`. The main result,
`HyperbolicBasis.integral_floorQuadricMeasure_top`, writes the measure of the quadric of vectors of
norm `-N` in `X₀ ⊕ A z` as an integral, over the last entry `t = ⟨z, y⟩` of a vector `y`, of the
fiber measures of the spheres `ω* ω = t t̄ / N - N` in `X₀`.

Notions from other files:

* `Place A`: a locally compact star ring with Haar volume, a multiplicative `modulus`, skew unit
  `δ = skewUnit` and Haar measure `skewMeasure` on the skew elements; `IntegralPlace A` is a finite
  place, or a finite set of finite places read as one ring.
* `P.IsDisintegration μ J l`: the measures `l b`, for skew `b`, are the fiber measures of `μ` on the
  quadrics `x* J x = δ⁻¹ b` and depend continuously on `b`.
* `flatChart S b`, `P.quadricMeasure S b`: coordinates and measure on the quadric of norm `δ⁻¹ b`
  for `planeSumGram S`, the Gram matrix of a hyperbolic plane plus `S`.
* `latticeMiddleGram 𝔰 N`: the Gram matrix of `X₀ ⊕ A z`, where `X₀` has an orthonormal basis `x_i`
  indexed by `𝔰.κ` and `z` has norm `-N`, `N = π π̄`, in the lattice basis `x_i` (`i ≠ k₀`),
  `v = x_{k₀} / π̄ + z / N`, `z`. For such a Gram matrix `T : 𝔰.Form A`, the matrix `T.splitGram`
  is that of the whole space, with hyperbolic planes added.
* `vectorOfLastEntry π t x`: the vector `y = x - (π π̄)⁻¹ t z` of `X₀ ⊕ A z`, in the lattice basis
  of the whole space. Its pairing `⟨z, y⟩` with the last frame vector `z`, called its last entry, is
  `t`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section
namespace New.Floors
open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.GRHReadable.NNReal _root_.NNReal _root_.Sum _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.Function _root_.Function _root_.Filter _root_.Topology

section Place
variable {A ι κ : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [P : Place A] [Fintype ι] [Fintype κ] {𝔰 : Shape} {π : Aˣ} {t : A}

variable (κ) in
/-- The fiber measures `dω / d⟨ω, ω⟩` of the standard hermitian form on `κ → A`: the disintegration
of the volume along `ω ↦ ω* ω`, if there is one (it is unique by `IsDisintegration.unique`), and an
arbitrary family otherwise. At a finite place and in rank at least two the disintegration exists
(`IntegralPlace.isDisintegration_normFiberMeasure`), and the measure at `b` lives on the quadric
`ω* ω = δ⁻¹ b`, where `δ = P.skewUnit` (`IntegralPlace.ae_normFiberMeasure_dotProduct_eq`). -/
def Place.normFiberMeasure [DecidableEq κ] : skewAdjoint A → Measure (κ → A) :=
  Classical.epsilon fun l : skewAdjoint A → Measure (κ → A) ↦
    P.IsDisintegration volume (1 : Matrix κ κ A) l

/-- The top quadric of the form `T.splitGram`: the vectors of `X₀ ⊕ A z`, that is with no component
along the hyperbolic pairs (the indices of floor less than `𝔰.ϱ`), that have the norm of the last
frame vector `z`. -/
def lastVectorQuadric (T : 𝔰.Form A) : Set (𝔰.BesselIndex → A) :=
  {e | (∀ i : 𝔰.BesselIndex, floorOf i < 𝔰.ϱ → e i = 0) ∧
    star e ⬝ᵥ T.splitGram *ᵥ e = T.splitGram 𝔰.z 𝔰.z}

end Place

section TailBasis
variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {π : Aˣ} {t : A}

variable (𝔰 π) in
/-- The orthonormal basis of `X₀` followed by `π⁻¹ z`, in the coordinates of the lattice basis. -/
def middleBasisMatrix : Matrix 𝔰.MiddleIndex (𝔰.κ ⊕ Unit) A :=
  (middleInclusionMatrix 𝔰 π).fromCols (fromRows 0 (scalar Unit (↑π⁻¹ : A)))

end TailBasis

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.FiniteShells
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Shells, decay and mass at the finite places

The positions `x` are sorted by the ideal of the denominators of `(x - 1) / g`, and into dyadic
shells by its index. The sum over the shells gives the decay of the forms in the frequency and the
mass. Here `R = P.integers` is the ring of integers of `A`, `g = F.levelUnit` is the level unit of
the place datum `F`, `ϱ = 𝔰.ϱ`, `n = 𝔰.n = ϱ + 1` and `k = 𝔰.k`.

Notions from other files:
* `New.Floors.IntegralPlace.IsLargeLatticeData.gauge`: the gauge of scale `α`, for a unit `α` of `A`
  that is integral and fixed by the involution; size `j` means `α ^ j * x ∈ R`, and the loss is
  `2 / modulus α`.
* `New.Floors.Size.IsHead`: `p` is a head of length `j` if the inverses of the products
  `p 0 ⋯ p (l - 1)`, `l ≤ j`, have size 1.
* `New.Floors.PlaceData.HasDeepVector`: at a given position, every active point has a vector after
  the head of at least the given depth.
* `New.Floors.PlaceData.formIntegrandL1Norm`, `New.Floors.PlaceData.formMajorant`: the modulus of
  the integrand of the form of floor `j` at a position, and a majorant of it that does not depend on
  the weight.
* `New.Floors.PlaceData.IntermediateGroup`: an integral group `Z` that contains the congruence group
  `K(g) = F.congruenceSubgroup`.

## Main definitions and results

* `New.Floors.PlaceData.dyadicShell`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.isShell_dyadicShell`: the shells; each collects few
  ideals.
* `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le`: the sum over the shells.
* `New.Floors.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le`: the decay in the frequency.
* `New.Floors.IntegralPlace.IsLargeLatticeData.setLIntegral_compl_congruenceSubgroup_le`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.massIntegral_le_main_add_error`: the positions
  outside `K(g)` contribute little to the mass.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.InnerProductSpace _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.SemilocalField _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

variable {j K : ℕ} (r t : ℕ) {p q : ℕ → Aˣ} {ξ : Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ)
  (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) (ht : t + 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.k)

omit h in
/-- The shell of an ideal `J` of `R = P.integers`: the positions `x` for which `J` is the set of the
common denominators in `R` of the entries of `(x - 1) / g`, where `g = F.levelUnit`. -/
def _root_.GRHReadable.New.Floors.PlaceData.idealShell (F : PlaceData ι T (m + 1)) (J : Ideal P.integers) :
    Set T.G :=
  {x ∈ F.positions |
    {ε : A | ε ∈ integers ∧
      ∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers} =
    integers.subtype '' J}

omit h in
/-- The dyadic shell of height `2 ^ t`: the positions for which `2 ^ t` is the least of `1, 2, 4, …`
that bounds the index of the ideal of the common denominators of the entries of `(x - 1) / g`. -/
def _root_.GRHReadable.New.Floors.PlaceData.dyadicShell (F : PlaceData ι T (m + 1)) (t : ℕ) : Set T.G :=
  ⋃ J ∈ {J : Ideal P.integers | J.cardQuot ≠ 0 ∧ Nat.clog 2 J.cardQuot = t}, F.idealShell J

end IntegralPlace.IsLargeLatticeData

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.TopCorrelation
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Scaled orbital integrals of the finite Bessel vector on the floor group

A finite set of finite places is read as one ring (`IntegralPlace`); the docstrings call it a finite
place. This file defines the scaled orbital integrals `PlaceData.scaledOrbitalIntegral`. These are
normalized orbital integrals of the finite Bessel vector at the elements `w_p l⁻¹` with head `p` and
link `l⁻¹`. It also defines the integrand `PlaceData.unfoldedPairing` of their pairing. At a large
lattice datum it shows three things. The scaled orbital integrals are locally constant in the head
and on the floor group G^(ϱ). They vanish off a compact set. Their pairings are integrable over
`besselH`. It also writes the form `F.floorForm 𝔰.ϱ`, with a weight on the last diagonal entry of
`T.frameGram`, as an integral of these pairings. General lemmas give compactly supported step
extensions of locally constant functions and the nonnegativity of sums of integrals against a
matrix.

## Main definitions and results

* `New.Floors.IntegralPlace.IsLargeLatticeData.exists_isCompact_scaledOrbitalIntegral_support`: Let
  `F` be a large lattice datum. The scaled orbital integral `scaledOrbitalIntegral Z p l`, a density
  times `∫ W y ⊗ (W (l w_p⁻¹ y))^*` over the unitary group, with `W` the finite Bessel vector of `Z`
  and `w_p` the Weyl element of the head `p`, vanishes for the `l` in the floor group G^(ϱ) outside
  some compact set.
* `New.Floors.IntegralPlace.IsLargeLatticeData.inner_scaledOrbitalIntegral`: At a large lattice
  datum `F` and for `l` in the floor group G^(ϱ), the pairing of the scaled orbital integrals with
  heads `p`, `q` at `l` is the density `F.headDensity 𝔰.ϱ p q` of the two heads times the integral
  of the integrand `unfoldedPairing Z p q l` over two copies of the group.

Notions from other files:
* `T.floorGroup l`, written G^(l), fixes the basis vectors of the floors below `l` in the unitary
  group `T.G`; `besselH` is `T.floorGroup 𝔰.n` with `𝔰.n = 𝔰.ϱ + 1`, which also fixes the last frame
  vector `z`, in position `𝔰.top`; `orbitPoint 𝔰.top l` is `l⁻¹ z`.
* Place data `F` gives measures on these groups (`F.measureH` on `besselH`) and a congruence
  subgroup `F.congruenceSubgroup`; `P.IsLargeLatticeData F` says that it is large lattice data at a
  finite place `P`.
* `Z` is a group between `F.congruenceSubgroup` and the integral unitary group, and `Z.besselVector`
  is the vector of the finite Bessel functions of the cosets of `F.congruenceSubgroup` in `Z`.
* `weylElem 𝔰.ϱ p` is the Weyl element of a sequence `p` of units. An element `w_p l⁻¹` with `l` in
  the floor group has head `p` and link `l⁻¹`. The sequence is a head for a gauge `Γ` (a family of
  compact bounds on entries) if its inverse partial products are bounded by the gauge.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Set _root_.Set _root_.ENNReal _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Floors.FloorGroups _root_.InnerProductSpace _root_.ComplexOrder _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.PlaceData _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

section Correlation


variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} {T : 𝔰.Form A}
  [P : IntegralPlace A] [IsHermitianUnit T.splitGram] [Fintype ι] [DecidableEq ι]
  {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ)

/-- The normalized orbital integral at the element `w_p l⁻¹` with head `p` and link `l⁻¹`, where
`w_p` is the Weyl element `weylElem 𝔰.ϱ p`: the density `F.headDensity 𝔰.ϱ p 1` times the
correlations of the finite Bessel vector of `Z` with its translate by `w_p l⁻¹`, indexed by pairs of
cosets. Functions of the link are written below as functions of its inverse `l`. -/
def PlaceData.scaledOrbitalIntegral (l : T.G) : EuclideanSpace ℂ (Z.Cosets × Z.Cosets) :=
  (F.headDensity 𝔰.ϱ p 1).toReal •
    besselOrbitalIntegral F.groupMeasure Z.besselVector (weylElem 𝔰.ϱ p * l⁻¹)

/-- The integrand of the pairing of the scaled orbital integrals with heads `p`, `q` at the inverse
link `l`, on two copies of the group: with `W` the finite Bessel vector of `Z`, its value at
`(y₁, y₂)` is `⟪W y₁, W y₂⟫ * ⟪W ((w_q l⁻¹)⁻¹ y₂), W ((w_p l⁻¹)⁻¹ y₁)⟫`. -/
def PlaceData.unfoldedPairing (l : T.G) (y : T.G × T.G) : ℂ :=
  ⟪Z.besselVector y.1, Z.besselVector y.2⟫_ℂ *
    ⟪Z.besselVector ((weylElem 𝔰.ϱ q * l⁻¹)⁻¹ * y.2),
      Z.besselVector ((weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y.1)⟫_ℂ

end Correlation

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.TopFloor
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The density at the last entry

A finite set of finite places is read as one ring (`IntegralPlace`); the docstrings call it a finite
place. This file defines the pairing over a fibre and the density at the last entry. The pairing of
the scaled orbital integrals over the fixer of `z` in G^(ϱ), `PlaceData.fiberPairing`, is a function
of `e = l⁻¹ z` on the last vector quadric. At a large lattice datum it agrees there with a step
function. Its integral over the vectors `e` with a given pairing `⟨z, e⟩` is the density
`PlaceData.lastEntryDensity`. The file proves four things. This density is continuous. Its sums
against positive semidefinite matrices, over heads with one common last entry, are nonnegative. Its
Fourier transform in the last entry is the form of floor `𝔰.ϱ`. Finally, the file bounds, by the
fiber pairing at a point, the sums of the pairings of scaled orbital integrals over the congruence
cosets of the links that lie over that point.

## Main definitions and results

* `New.Floors.IntegralPlace.IsLargeLatticeData.sum_fiberPairing_nonneg`: At a large lattice datum
  `F` and at every vector `e`, the sum of the fiber pairings of the heads `ω a` against a positive
  semidefinite matrix `R` is a nonnegative real.
* `New.Floors.IntegralPlace.IsLargeLatticeData.floorForm_top_eq_integral_floorQuadric`: At a large
  lattice datum `F`, the form `F.floorForm 𝔰.ϱ` with the weight `ψ (ξ θ)` on the last diagonal entry
  `θ` of the frame Gram matrix is the integral, over the points `e` of the last vector quadric, of
  `ψ (ξ ⟨z, e⟩)` (`z` the last frame vector) times any continuous function `Φ` that extends the
  fiber pairing.

Notions from other files:
* `T.floorGroup l`, written G^(l), fixes the basis vectors of the floors below `l` in the unitary
  group `T.G`; `besselH` is `T.floorGroup 𝔰.n` with `𝔰.n = 𝔰.ϱ + 1`, which also fixes the last frame
  vector `z`, in position `𝔰.top`; `orbitPoint 𝔰.top l` is `l⁻¹ z`.
* Place data `F` give measures on these groups (`F.measureH` on `besselH`) and a congruence subgroup
  `F.congruenceSubgroup`; `P.IsLargeLatticeData F` says that they are large lattice data at a finite
  place `P`.
* `Z` is a group between `F.congruenceSubgroup` and the integral unitary group, and `Z.besselVector`
  is the vector of the finite Bessel functions of the cosets of `F.congruenceSubgroup` in `Z`.
* `weylElem 𝔰.ϱ p` is the Weyl element of a sequence `p` of units. An element `w_p l⁻¹` with `l` in
  the floor group has head `p` and link `l⁻¹`. The sequence is a head for a gauge `Γ` (a family of
  compact bounds on entries) if its inverse partial products are bounded by the gauge.
* `PlaceData.scaledOrbitalIntegral` (in `New.Spanning.Frames.TopCorrelation`) is the normalized
  orbital integral of the finite Bessel vector of `Z` at `w_p l⁻¹`, indexed by pairs of cosets.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Set _root_.Set _root_.ENNReal _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Floors.FloorGroups _root_.InnerProductSpace _root_.ComplexOrder _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.PlaceData _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

section FiberPairing

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} {T : 𝔰.Form A}
  [P : IntegralPlace A] [IsHermitianUnit T.splitGram] [Fintype ι] [DecidableEq ι]
  {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) {j : Type} [Fintype j]

open scoped _root_.Classical in
/-- The pairing of the scaled orbital integrals of `Z` with heads `p` and `q` at `k * l`, integrated
over `k` in `besselH`, the fixer of the last frame vector `z` in the floor group G^(ϱ), as a
function of the vector `e = l⁻¹ z` for `l` in G^(ϱ); it is zero off the orbit of `z`. -/
def PlaceData.fiberPairing (e : 𝔰.BesselIndex → A) : ℂ :=
  if h : ∃ l ∈ T.floorGroup 𝔰.ϱ, orbitPoint 𝔰.top l = e then
    ∫ k : T.G, ⟪scaledOrbitalIntegral Z p (k * h.choose),
      scaledOrbitalIntegral Z q (k * h.choose)⟫_ℂ ∂F.measureH
  else 0

/-- The pairings of the scaled orbital integrals of `Z` at `l`, for the heads `ω a`, summed against
a matrix `R`. If `R` is the Gram matrix of vectors `x a`, this is the squared norm of the sum over
`a` of the scaled orbital integrals tensored with the `x a`. -/
def PlaceData.headSumNormSq (R : Matrix j j ℂ) (ω : j → ℕ → Aˣ) (l : T.G) : ℂ :=
  ∑ a : j, ∑ b : j, R a b * ⟪scaledOrbitalIntegral Z (ω a) l, scaledOrbitalIntegral Z (ω b) l⟫_ℂ

end FiberPairing

section TopDensity

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {j : Type} [Fintype j] {N : A}

/-- The density at the last entry `t = p 𝔰.ϱ` of the head `p`: the integral of the fiber pairing of
the heads `p`, `q` over the vectors `e` of the last vector quadric with `⟨z, e⟩ = t` (`z` the last
frame vector), with `(modulus π)⁻¹` times the measure `dx / d⟨x, x⟩` on the sphere over `t`. It is
used with `π * star π = N`, so that this factor is `|N| ^ (-1/2)`, and for heads with `q 𝔰.ϱ = t`,
although the definition does not read `q 𝔰.ϱ`. -/
def PlaceData.lastEntryDensity (π : Aˣ) [IsHermitianUnit (latticeMiddleGram 𝔰 N).splitGram]
    {F : PlaceData ι (latticeMiddleGram 𝔰 N) (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ) :
      ℂ :=
  (P.modulus π)⁻¹.toReal * ∫ x : 𝔰.κ → A, fiberPairing Z p q (vectorOfLastEntry π (p 𝔰.ϱ) x)
    ∂P.normFiberMeasure 𝔰.κ (lastEntrySphereIndex π (p 𝔰.ϱ))

end TopDensity

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.FillingLevel
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The place and level of a set of primes, orbit sums and the set of entries

This file sets up the local theory at a finite set `T` of finite places, stable under conjugation.
It defines the projection `New.Filling.toPlaces` of the finite adelic unitary group to `T` and the
condition `New.Filling.IsIntegralOff` of being integral off `T`. It also defines the orbit sums
`New.Filling.cosetAmplitude`, the finite set `New.Filling.entrySet` of entries and the condition
`New.Filling.IsFillingData`. It shows that the product `New.LocProd T` of the completions at `T` is
a finite place that carries such a datum.

## Main definitions and results

* `New.Filling.exists_isIntegralOff_toPlaces_eq`: every point of the unitary group at `T` is the
  projection of a finite adelic point that is integral off `T`.
* `New.Filling.exists_isFillingData`: `New.LocProd T` is a finite place (`New.Floors.IntegralPlace`)
  with a place datum satisfying `New.Filling.IsFillingData`.

Notions from other files:
* `New.Filling.latticeStabilizer`, `New.Filling.principalLevel`: The group `K` of integral points of
  the finite adelic unitary group, and the kernel `K(M)` of its reduction modulo `M`;
  `New.Floors.PlaceData.congruenceSubgroup` is the group `K(M)` at `T`.
* `New.Filling.amplitude`: The integral of β_c(y) β_c'(γ⁻¹y) W(y) ⊗ W(γ⁻¹y)^* over the infinite
  points y, with β_c the cutoff `New.Filling.classCutoff` and W the full or the cut Bessel function
  at infinity, according to the argument `side`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Function _root_.Function _root_.ComplexOrder _root_.GRHReadable.New.SemilocalField _root_.Measure _root_.MeasureTheory.Measure _root_.Filter _root_.Complex _root_.Function.Complex _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

/-! ### Orbit sums, the set of entries and the projection to `T` -/

section

variable (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable]

/-- The homomorphism from the finite adelic unitary group (lattice basis) to the unitary group
over the product of the completions at T, taking components at T. -/
noncomputable def toPlaces :
    U (S.latticeMiddle (𝔸f E)).splitGram →* U (S.latticeMiddle (LocProd T)).splitGram :=
  U.map (evalPlaces T) (fun x ↦ (star_evalPlaces T x).symm)
    (S.map_splitGram_latticeMiddle (evalPlaces T))

end

/-! ### The product of the completions at `T` as a finite place -/

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.KloostermanSum
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The orbital integral at the finite places is a Kloosterman sum

Let `𝖴` be the unipotent group `New.Shape.Form.besselU` over a finite place, or a product of finite
places, let `K(M)` be the principal congruence subgroup of a level `M`, and let `ψ_𝖴` be the
character of `𝖴`. The finite Bessel function `χ` is `ψ_𝖴(u)` on `u K(M)` and zero off `𝖴 K(M)`.

* `New.Floors.PlaceData.kloostermanSum`: the sum of `ψ_𝖴(u) conj ψ_𝖴(u')` over the pairs `u`, `u'`
  in `𝖴 / (𝖴 ∩ K(M))` with `u⁻¹ x u' ∈ s K(M)`.
* `New.Floors.IntegralPlace.IsLargeLatticeData.besselOrbitalIntegral_besselVector_apply`: the entry
  `(a, b)` of the orbital integral of the finite Bessel vector at `x` is the volume of `K(M)` times
  the Kloosterman sum of `x` at `s = a b⁻¹`.

Notions from other files:
* `New.Shape.Form.splitGram`: the Gram matrix of `𝔰.ϱ` hyperbolic planes and a middle space with
  Gram matrix `T`. The group `T.G` is its unitary group.
* `New.Floors.PlaceData ι T (m + 1)`: the data of a place. They include the level `M = F.levelUnit`
  and a basis of the middle space made of `m + 2` hyperbolic pairs and orthonormal vectors indexed
  by `ι`.
* `New.Floors.IntegralPlace.IsLargeLatticeData`: these data come from the lattice of vectors
  integral over `P.integers`, with conditions on the rank, the character of the place and the group.
* `New.Floors.IntegralPlace.extendedBesselChar`: the finite Bessel function `χ`.
* `New.Floors.PlaceData.IntermediateGroup.besselVector`: for a group `Z` between `K(M)` and the
  integral points, the vector of the translates of `χ` by the cosets of `K(M)` in `Z`.
* `New.besselOrbitalIntegral μ W x`: the orbital integral of `W(y) ⊗ W(x⁻¹ y)^*` over `y`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Function _root_.Function

namespace New.Floors

open _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.New.Floors.PlaceData

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype ι]
  [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] (F : PlaceData ι T (m + 1))

/-- The cosets `u (𝖴 ∩ K(M))` in the unipotent group `𝖴 = T.besselU`, where
`K(M) = F.congruenceSubgroup` is the principal congruence subgroup of the place data `F`. In the
type of `F`, `ι` and `m + 1` give the shape of the basis of the middle space in `F`: `m + 2`
hyperbolic pairs and orthonormal vectors indexed by `ι`. -/
abbrev PlaceData.UnipotentCosets : Type := T.besselU ⧸ F.congruenceSubgroup.subgroupOf T.besselU

open scoped _root_.Classical in
/-- The Kloosterman sum of `x` at `s`: the sum of `χ(u) conj χ(u')` over the pairs of cosets
`u`, `u'` in `𝖴 / (𝖴 ∩ K(M))` with `u⁻¹ x u' ∈ s K(M)`, each coset being read through its chosen
representative. Here `𝖴 = T.besselU` is the Bessel unipotent group, `K(M) = F.congruenceSubgroup` is
the principal congruence subgroup of level `M = F.levelUnit`, and
`χ = extendedBesselChar F.levelUnit` is the finite Bessel function, which on `𝖴` is the character
`ψ_𝖴`. -/
def PlaceData.kloostermanSum (x s : T.G) : ℂ :=
  ∑' w : F.UnipotentCosets × F.UnipotentCosets,
    if s⁻¹ * ((w.1.out : T.G)⁻¹ * x * (w.2.out : T.G)) ∈ F.congruenceSubgroup then
      extendedBesselChar F.levelUnit (w.1.out : T.G) * star
        (extendedBesselChar F.levelUnit (w.2.out : T.G))
    else 0

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.FrameCount
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Frames of near terms: short shared vectors and moves between frames

This file proves lemmas for counting the frames `γ f` of the remaining terms `p = (c', γ)` modulo
moves. Here `f = (e₁, …, e_ϱ, z)` is the standard frame, `New.frameImage γ` is the frame `γ f`, and
`Z = S.frameProducts γ` is the matrix of products of `f` with `γ f`. At boxed points the frames are
uniformly independent, so the vectors shared by the two frames of a near term are short.

## Main definitions and results

* `New.Filling.IsNearTermAt.eq_of_frameImage_eq`: near terms moved by elements of
  `New.Filling.classUnipotent₀` are determined by their frames.
* `New.Filling.HasCellRank.mulVec_eStar_eq_zero_and_sum_indexX₀_le`,
  `New.Filling.col_eq_zero_of_norm_lt_one`: certain vectors have a short `X₀`-part, and a short
  vector of the lattice of `c` in `X₀` is zero.
* `New.Filling.exists_mem_classUnipotent₀_frameImage_mul_eq`: take two terms with the same integral
  `S.frameProducts`, with nonzero leading minor of order `j`, and the same shared vectors, whose
  frames agree outside the first block of rows and differ in that block by `S.frameModulus` times an
  integral matrix. Then an element of `S.classUnipotent₀ c` carries one frame to the other.

Notions from other files:
* `New.Filling.paddedLeading`: the first j rows of Z, completed by rows of the identity matrix.
* `New.Filling.HasCellRank`: γ has cell rank j, that is, the flags of the two frames share vectors
  from the index j on (`NormOnePairOccursFrom`), the leading minor D_j of Z(γ) is nonzero, and the
  discriminant `termDisc` of γ is nonzero exactly when j = ϱ + 1.
* `New.Filling.classUnipotent₀`: the rational unipotent elements of level M for the class c that fix
  every vector of the frame.
* `New.Filling.IsNear`: γ is near if y and γ⁻¹y are both boxed points for some archimedean y.

## Relation to the literature

See `New.Spanning.RemainingTerms.Sum` for related work.
-/

/-!
## Short vectors of terms with a cell rank, and near terms with equal frames

Throughout, "`γ` has cell rank `j`" means `S.HasCellRank j γ` (this is not the level `M = S.M`). In
this section only `IsNearTermAt.eq_of_frameImage_eq` assumes `S.IsAdmissible`, and no lemma assumes
a primitive 5040th root of unity in `E`.
-/

/-!
## Uniform independence of frames at boxed points

At a boxed point `y` the coefficients of a combination of the vectors `y⁻¹ f_l` are bounded by a
power of `b` times its length.
-/

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.Norms.L2Operator

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- The coordinates in the isotropic space `A` spanned by `e₁, …, e_ϱ` of the columns `k ≥ j` of
`γ f · adj Y`, where `f` is the frame, `γ f = frameImage γ`, and `Y` consists of the first `j` rows
of the matrix of products completed by rows of `1`; the columns `k < j` are set to `0`. For `γ` of
cell rank `j` these columns lie both in the span of `f` and in the span of `γ f`. There are none
when `j = ϱ + 1`. -/
noncomputable def sharedVectors (S : Filling E 𝔰) (j : Fin (𝔰.ϱ + 2)) (γ : S.G E) :
    Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E :=
  of fun (a : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)) ↦
    if j.val ≤ k.val then
      (frameImage γ.val.val * (paddedLeading j (S.frameProducts γ)).adjugate) (.inl a) k
    else 0

end New.Filling

/-!
## Moving frames by the unipotent group of the level

Take two frames with the same integral matrix of products, with nonzero leading minor, and the same
shared vectors. If they agree outside the isotropic space and are congruent modulo `frameModulus`,
they are carried to one another by a move, that is, a unipotent element of level `M` that fixes the
standard frame.
-/

section FrameCount

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fin _root_.Matrix.Fin _root_.Pointwise

namespace New.Filling

section Skew

variable {R m n : Type} [CommRing R] [StarRing R] [Fintype m] [Fintype n]

/-- The matrix `σ = δ̄ μ α - δ (μ α)ᴴ - αᴴ Pᴴ μ α`, a skew-hermitian solution of `σ P = δ δ̄ μ` when
`Pᴴ μ` is skew-hermitian and `μ α P = δ μ`. Under these hypotheses, if `δ` is invertible and
`δ⁻¹ μ α`, `δ⁻¹ P α` have the blocks `(μ₁, 0; μ₂, 0)`, `(1, 0; θ, 0)`, then `σ` is `δ δ̄` times the
block matrix `(μ₁ + μ₂ᴴ θ, -μ₂ᴴ; μ₂, 0)`. -/
def skewSolution (P μ : Matrix m n R) (α : Matrix n m R) (δ : R) : Matrix m m R :=
  star δ • (μ * α) - δ • (μ * α)ᴴ - αᴴ * (Pᴴ * μ) * α

end Skew

end New.Filling

end FrameCount
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.AmplitudeSums
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sums of amplitudes over blocks

This file proves convergence, change of weight and the behaviour under the Bessel subgroup of the
block sums `S.amplitudeSum side T c s c'`. The block is the sum, over the rational `γ ∈ T` that lie
over `(c, s, c')` (`New.Filling.termsOver`), of the amplitudes
`∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy`. Here `β_c = S.classCutoff c` is a cutoff for the group
`S.classUnipotent c`, the argument `side : FullOrCut` selects the full or the cut Bessel function
`W`, and `ν = New.Filling.unipotentCovolume`. The listed results assume that `S` is admissible
(`New.Filling.IsAdmissible`).

## Main definitions and results

* `New.Filling.exists_tsum_classCutoff_mul_prod_enorm_le`,
  `New.Filling.tsum_amplitudeMajorant_lt_top`,
  `New.Filling.tsum_lintegral_enorm_besselKernel_sub_cut_le`: the sums are bounded and converge
  absolutely, and cutting `W` changes them little.
* `New.Filling.hasSum_amplitudeSum_of_cutoff`: for stable `T`, any measurable weight with orbit sums
  `1` may replace the product of the cutoffs `S.classCutoff c` and `S.classCutoff c'`.
* `New.Filling.amplitudeSum_mul_mul_inv`, `New.Filling.amplitudeSum_besselU_mul`: moving a block by
  the Bessel subgroup; the unipotent part acts through the character `New.Filling.unipotentChar`.
* `New.Filling.amplitudeSum_eq_zero_of_not_agrees`: the block of a stable set vanishes unless `s`
  agrees.
* `New.Filling.amplitudeSum_besselS_one_eq_ite`: for the full Bessel function only, at `s = 1` the
  Bessel subgroup contributes `S.unipotentCovolume` times the identity if `c = c'`, and `0`
  otherwise.

Notions from other files:
* `New.Filling.latticeStabilizer`, `New.Filling.reduction`, `New.Filling.ResidueGL`: the group K of
  integral elements of the finite adelic unitary group, and its reduction modulo the chosen places
  above p₀ and p₁, with values in the product `ResidueGL` of the general linear groups over the
  residue fields. The kernel is K(M) = `New.Filling.principalLevel`.
* `New.Filling.termsOver`: a rational `γ` is a term over `(c, s, c')` if h_c⁻¹ γ h_c' lies in K and
  has reduction `s`; here h_c = `S.classRep c` represents the class `c`.
* `New.Shape.Form.besselU`, `New.Shape.Form.besselS`, `New.Filling.IsStable`: the group 𝖴 of block
  upper unitriangular isometries, and the Bessel subgroup, which 𝖴 generates together with the
  unitary group of the standard form on κ; a set `T` of rational elements is stable if
  multiplication on either side by rational points of 𝖴 does not affect membership in `T`.
* `New.Filling.IsAdmissible`: the standing hypotheses. The level `sourceLevel` is the preimage of
  K(M), `reduction` is onto, and size inequalities hold between b, M and ϖ, κ_v, N, the second
  moments, the number of Bessel coordinates, an index and the constant `scaledSiegelConst`.
* `New.Filling.classUnipotent`, `New.Filling.unipotentCovolume`: the rational points u of 𝖴 with
  h_c⁻¹ u h_c in the principal congruence subgroup K(M); an explicit positive number built from M,
  N, |κ|, ϱ, the discriminant of E and the scales of the frame at the infinite places.

## Relation to the literature

The results on block sums belong to two steps: the bound for the second moment of the Poincaré
series (`New.Spanning.Unfolding.Moments`, which lists related work) and the bound for degenerate
terms and pairs with different links (`New.Spanning.RemainingTerms.Sum`).
-/

section AmplitudeSums

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New.Filling

section GeneralBlocks

variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} {S : Filling E 𝔰} {side : FullOrCut}

/-! ### Preliminaries on cutoffs, the kernel, sums by layers and majorants -/

/-- The quotient measure of a unimodular Haar measure `ν` on a subgroup of `G₁` is σ-finite, as its
density, a chosen cutoff for `ν`, is almost everywhere finite. -/
instance sigmaFinite_orbitMeasure
    {A : Subgroup 𝔰.G₁} (ν : Measure A) [h : RealPlace.IsUnimodularHaar ν] :
    SigmaFinite (orbitMeasure ν (@volume 𝔰.G₁ _)) :=
  have h_cutoff : IsCutoff ν (chosenCutoff ν) := Classical.epsilon_spec h.out
  .withDensity_of_ne_top (h_cutoff.ae_cutoff_lt_top.mono fun _ hy ↦ hy.ne)

/-! ### Convergence and the tail bound -/

/-! At each place the Bessel functions lie below an invariant majorant `w v`, bounded by a constant
`a v`, with the power `3 i` of the scaled length to spare, `i = r ^ 3 f`. At `γ⁻¹ y` the power `i`
makes the sum over `γ` converge; at `y` we unfold `classCutoff c` and integrate `w`. The power `2 i`
that is left at both points gains `b ^ (-2 i)` where the cut acts, and this beats all the losses. -/

/-! ### Change of weight and moving blocks -/

end GeneralBlocks

/-! ### The identity block -/

end New.Filling

end AmplitudeSums
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.TermStructure
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The structure of a term

An element `γ` gives two frames, with the spans `A⁺` and `γ A⁺`, and two isotropic spaces `A` and
`γ A` with the intersection `I_γ`. This file describes `A⁺_γ = A⁺ + γ A⁺`, its radical and its
orthogonal complement, which modulo `I_γ` is isometric to `X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀` by the map
`framePerpToX₀`. For an element that agrees and has `gr(γ) = 0` it proves that `A = A_{≤j} ⊕ I_γ`
and `γ A = γ A_{≤j} ⊕ I_γ` for `j = n - 1 - rk I_γ`, and that `j` is the cell rank of `γ`. It also
shows that `I_{u γ u'} = u I_γ` for `u`, `u'` in the unipotent group `U₀`, and that agreement
depends only on the double coset `U₀ γ U₀`. Finally it defines the set `Γ*` (`remainingTerms`) of
the terms that are left for the estimate of the second moment.

Here `n = ϱ + 1`, the frame is `e_1, …, e_{n-1}, z_N` (indexed from `0` in the code), `A` is spanned
by `e_1, …, e_{n-1}`, `A⁺ = A + E z_N`, and `A_{≤j}` is spanned by the first `j` vectors of the
frame. The space has rank `r` and `A^⊥ / A = X₀ ⊥ E z_N` with `X₀` of rank `k`. For `y` orthogonal
to `A` and `γ A` the classes of `y` and `γ⁻¹ y` are `y₀ + λ' z_N` and `y₀' + λ z_N`. A pair
`(μ, μ')` occurs at an index `a` if the two frames share a vector with coefficients `μ`, `μ'` at `a`
and `0` above `a`. In names, `_one` and `_coe` after a word for a span, as in `isotropicSpan_one`
and `flagSpan_coe`, refer to the frames `e_•` and `γ e_•`. The hypothesis `HasPrimitiveRoot5040 E`
says that `E` contains a primitive root of unity of order `5040`.

Notions from other files:
* `linkIsometry γ` is the link isometry `Υ_γ` of `X₀ ⊥ E z⁺` with `y₀ + λ z⁺ ↦ y₀' + λ' z⁺`.
* `termDisc γ` is `gr(γ) = |δ_n|² - N² |δ_{n-1}|²` for the leading minors `δ_j` of the matrix
  `frameProducts γ` of products of the two frames.
* `CharsAgree γ` (`γ` agrees) says that the character `unipotentChar` takes the same value at
  rational `u`, `u'` in `U₀` whenever `u γ = γ u'`.
* `HasCellRank j γ` says that one pair `(ζ, 1)` with `ζ ζ̄ = 1` occurs at all indices `a ≥ j`
  (`NormOnePairOccursFrom j γ`), that `δ_j ≠ 0`, and that `j = n` exactly when `gr(γ) ≠ 0`.

## Relation to the literature

See `New.Spanning.Unfolding.Climbing` for related work.
-/

noncomputable section

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Fin _root_.Matrix.Fin _root_.Sum _root_.GRHReadable.Function _root_.Function

namespace New

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ γ' : S.G E}
  {y : 𝔰.BesselIndex → E} {v : 𝔰.κ → E}

/-! ### The sum of the two frames and its orthogonal complement -/

/-! ### The flags of the two frames and the cell rank -/

/-! ### The action of the unipotent group -/

/-! ### The terms that remain -/

variable (S) in
/-- The set `Γ*` of the rational elements `γ` that have `gr(γ) = S.termDisc γ ≠ 0`, or agree and
have `gr(γ) = 0` and `A ≠ γ A`, where `A = ⟨e_1, …, e_ϱ⟩`. -/
def remainingTerms : Set (S.G E) :=
  {γ : S.G E | S.termDisc γ ≠ 0 ∨
    S.CharsAgree γ ∧ S.termDisc γ = 0 ∧ isotropicSpan 1 ≠ isotropicSpan γ.val.val}

end Filling

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Gain
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The gain: a discriminant bound for the common lattice of two terms over one block

Take two terms `γ`, `γ'` over one block `(c, s, c')` whose `s` agrees. The square of the
discriminant of their common lattice `L₁₂` is at most the product of their values of `S.levelGauge`,
divided by a power of `M / 2` if the links differ, and by the square of the norm of the places at
which `s` meets if the links are equal and `S.termDisc` does not vanish
(`New.Filling.pairDiscriminant_sq_le`). A block is a pair of classes `c`, `c'` with an element `s`
of the finite group `S.ResidueGL`. The element `s` agrees if the character `S.unipotentChar` takes
the same value on any two integral unipotents `u`, `u'` whose reductions satisfy `ū s = s ū'`.

The proof descends from the lattice `L⁺_γ` of each link in three steps.

* The congruence (`New.Filling.LinkSplitting.one_le_mul_linkDiscSq`): passing to the intersection of
  the two links gains a power of `M / 2`, as `γ γ'⁻¹` is `1` modulo `M` on `Λ`.
* The cut (`New.Filling.nonempty_linkSplitting`): passing to `commonLink γ γ'`, the vectors of `X₀`
  that both links send to one vector of `X₀`. This gives
  `New.Filling.torsionIndex_mul_discriminant_commonPart_le`, a bound for the parts `S.commonPart` of
  the lattices of the two terms, with the torsion indices saved.
* The index (`New.Filling.submoduleIndex_pairLattice_dvd_torsionIndex`): passing to `L₁₂` costs at
  most the torsion index of the other term.

Here `A` is the span of `e₁, …, e_ϱ`, `Λ` is the lattice of the class `c`, `M` is the level and
`L_γ = S.termLattice c c' γ`. The lattice `L⁺_γ` consists of the vectors of the link of `γ` with an
integral lift whose part in `A` is divisible by `M` (`New.Filling.HasLevelLifts`). The space `X₀`
and the line `E z` make up the middle space of the frame, and `X₀ ⊥ E z⁺` is positive definite, with
`z⁺` of norm `S.N`. The torsion index of `γ` is `S.torsionIndex (S.translateByClassReps c c' γ)`.

Notions from other files:
* `link γ`: the pairs of classes in `A^⊥ / A` of `t` and `γ⁻¹ t`, for `t` orthogonal to `A + γ A`.
* `linkIsometry γ`: the isometry `Υ_γ` of `X₀ ⊥ E z⁺` that the link of `γ` determines.
* `S.termsOver c s c'`: the rational `γ` with `h_c⁻¹ γ h_c'` in the stabilizer of the lattice and
  reducing to `s`; this product is `S.translateByClassReps c c' γ`.
* `S.HasCellRank j γ`: `γ` has cell rank `j ≤ ϱ + 1`, the top one exactly if `S.termDisc γ ≠ 0`.
* `S.levelGauge j c c' γ`: the gauge `𝗀*` of the term, a positive real bound for discriminants.
-/

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Pointwise _root_.ComplexOrder

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰}
  {j j' : Fin (𝔰.ϱ + 2)} {c c' : S.Classes} {γ γ' : S.G E} {s : S.ResidueGL} {x : ℕ}

/-! ### Ranks -/

/-! ### The congruence -/

/-- The matrix whose columns are the vectors `y₀ + λ z⁺` of `X₀ ⊥ E z⁺` attached to the columns
`(y₀ + λ' z, y₀' + λ z)` of `y`. -/
def sourceCols {σ : Type} (y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ E) :
    Matrix 𝔰.MiddleIndex σ E :=
  (of fun a : σ ↦ linkSource E 𝔰 (y.col a))ᵀ

/-! ### The congruence and the cut together -/

/-! ### The index -/

/-! ### The gauge of a near term -/

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.LatticesOfCorank
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sums over lattices of given corank and small discriminant

This file bounds the sum of `(disc L) ^ (-k)` over all classes and all lattices `L ⊂ Λ ∩ X₀` of
given corank and small discriminant (`sum_discriminant_inv_le`).

Notions from other files:
* `X₀ = E ^ κ` is the hermitian space with the standard form, `k` is the cardinality of `κ`, and
  `k₀ = 𝔰.k₀` is a distinguished element of `κ`. `Gf E κ` is the finite adelic unitary group of
  `X₀`, and `stdLevel E κ` is the stabiliser of the standard lattice `Ô ^ κ` in it.
* `S.piN` is the finite idele `π̄` with `π π̄ = N`, and in the bounds `f = numInfPlaces E`.
* `S.Classes` is the set of double cosets of `Gf E κ` under the rational points and the level
  `S.sourceLevel`. If `g` is the chosen representative of the class `c`, then the lattice
  `S.classLatticeX₀ c`, also written `Λ ∩ X₀`, consists of the vectors `v` for which `g⁻¹ v` is
  integral with entry `k₀` divisible by `π̄`.
* `discriminant r L` is the square root of the generalised index `genIndex` of the Gram determinant
  of a basis of the lattice `L` of rank `r`.
-/

noncomputable section

namespace New.Filling

/-! ## Means over the classes, and cosets told apart by one row -/

/-!
## Lattices of given corank

The lattice of a class is the kernel of a row modulo `piN` on a unimodular lattice. One averages
over the rows and counts the rows that vanish modulo `piN` on a given lattice. One then sums over
the sublattices of finite index of a primitive lattice, and finally over the primitive lattices.
-/

section CrudeLattices

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Fintype _root_.ENNReal _root_.Pointwise

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

section Forms

variable {S : Filling E 𝔰}

/-- The unimodular lattice `u Ô ^ κ`: the vectors `v` with `u⁻¹ v` integral. -/
abbrev unimodularLattice (u : Gf E 𝔰.κ) : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
  preimageLattice (Ô E) u.1.inv

/-! ### Unimodular lattices -/

/-! ### Forms and sublattices -/

/-- The weight of the subspace `V` of `E ^ κ`: it is `d ^ (-k-1)` if `V` has codimension `l`, with
`d` the discriminant of the lattice of the adelic points of `V` in `u Ô ^ κ`, and `0` otherwise. -/
abbrev subspaceDiscWeight (u : Gf E 𝔰.κ) (l : ℕ) (V : Submodule E (𝔰.κ → E)) : ℝ≥0∞ :=
  if finrank E V + l = 𝔰.k then ENNReal.ofReal (sublatticeDiscriminant u.1.val_inv V ^ (𝔰.k + 1))⁻¹
    else 0

/-! ### The sum over the forms and the lattices in a unimodular lattice -/

end Forms

/-! ### The constants and the sum over all classes -/

end CrudeLattices

end New.Filling

end
end GRHReadable
end


