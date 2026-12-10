-- Prove2me | Definitions.hex_ac.hex_4b.Def_GRHReadableT154
-- name    : GRHReadableT154
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:47:19.556207+00:00
-- url     : https://prove2.me/theorems/ac4b95ea-08e0-56b2-a909-05076f5314dc
-- title:
--   Definitions bundle GRHReadableT154 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 72 declarations of that development: 25 definitions, 1 inductive type or structure, 1 instance and 45 theorems. The definitions and types are `GRHReadable.New.DescentPair.BlockDescentVanishes`, `GRHReadable.New.DescentPair.descentPairing`, `GRHReadable.New.DescentPair.leftMul`, `GRHReadable.New.DescentPair.translatedBlockFn`, `GRHReadable.New.Exchange.IsPairEdge`, `GRHReadable.New.Exchange.IsSquare`, `GRHReadable.New.Exchange.downIntegrand`, `GRHReadable.New.Exchange.pairLift`, `GRHReadable.New.Exchange.pairTransposedLift`, `GRHReadable.New.Exchange.upIntegrand`, `GRHReadable.New.Filling.HasAmplitudeBlocks`, `GRHReadable.New.Filling.besselTranslate`, `GRHReadable.New.Filling.nearRepresentativesOver`, `GRHReadable.New.Filling.normalizingConst`, `GRHReadable.New.Filling.perpToPositive`, `GRHReadable.New.Filling.piNAt`, `GRHReadable.New.Filling.piece`, `GRHReadable.New.Filling.reducedChar`, `GRHReadable.New.Filling.reducedCharMean`, `GRHReadable.New.Filling.rowCoords`, `GRHReadable.New.Filling.schurIntegral`, `GRHReadable.New.Filling.schurWeight`, `GRHReadable.New.Filling.secondMoment`, `GRHReadable.New.Filling.toFibers`, `GRHReadable.New.FrameClass`, `GRHReadable.New.LevelPlaces.LevelForm.valueCoord`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.PAdicGauge`, `Lib.Adelic.TraceFormula.OrbitalUnfolding`, `Lib.ClassField.Avatar.HeckeBaseChange`, `Lib.ClassField.Avatar.LocalGlobalCompatibility`, `Lib.ClassField.HeckeCharacter.TameModulus`, `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer`, `Lib.GaloisRep.BaseChange.TwistedTraceIdentity`, `Lib.GaloisRep.Main.CuspidalTypes`, `Lib.GaloisRep.Main.OddRank`, `Lib.GaloisRep.Main.SeedRepresentation`, `Lib.GaloisRep.Main.SplitCase`, `Lib.GaloisRep.WeightCongruence`, `Lib.PadicHodge.Limit.TraceLimit`, `Lib.Shimura.IntegralModel.UniversalFamily`, `Lib.Shimura.TraceFormula.MarkedDefiniteSums`, `Lib.Shimura.Transfer.WeightOccurs`, `Lib.Weil.DualPair.HolomorphicData`, `Lib.Weil.DualPair.KernelLaws`, `Lib.Weil.Seesaw`, `New.Determinant.Exchange.OneSquare`, `New.OneLift.ComparisonOperator.OneExchange`, `New.OneLift.FalseLifts.BottomOfTower`, `New.Spanning.Frames.FixedLines`, `New.Spanning.MainTerm.EnergyEstimate`, `New.Spanning.MainTerm.SiegelTopBound`, `New.Spanning.RemainingTerms.Data`, `New.Spanning.RemainingTerms.SchurTest`, `New.Spanning.RemainingTerms.Size`, `New.Spanning.RemainingTerms.Sum`, `New.Spanning.Unfolding.CutoffIntegral`, `New.Spanning.Unfolding.Link`, `New.Spanning.Unfolding.Moments`, `New.UpperBound.Kernels.JetConjugatesAndBounds`.
--
--   **Imports.** It imports the bundles `GRHReadableT126`, `GRHReadableT127`, `GRHReadableT128`, `GRHReadableT134`, `GRHReadableT135`, `GRHReadableT138`, `GRHReadableT139`, `GRHReadableT140`, `GRHReadableT141`, `GRHReadableT142` and `GRHReadableT143` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT166` and `GRHReadableT167`; the statements `GRHReadable.New.Filling.HasAmplitudeBlocks.adjoint_comp_rep_mul_left`, `GRHReadable.New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le`, `GRHReadable.New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le`, `GRHReadable.New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`, `GRHReadable.New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le`, `GRHReadable.New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le`, `GRHReadable.New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le`, `GRHReadable.New.Filling.IsFillingData.siegel_sum_le_lintegral_sphere`, `GRHReadable.New.Filling.enorm_amplitudeSum_mul_le`, `GRHReadable.New.Filling.exists_tsum_schurWeight_le`, `GRHReadable.New.Filling.secondMoment_remainingTerms_le`, `GRHReadable.New.Filling.sum_norm_reducedCharMean_sq_le` and `GRHReadable.New.Filling.sum_secondMoment_le`; the proofs of `GRHReadable.New.Filling.HasAmplitudeBlocks.adjoint_comp_rep_mul_left`, `GRHReadable.New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le`, `GRHReadable.New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le`, `GRHReadable.New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`, `GRHReadable.New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le`, `GRHReadable.New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le`, `GRHReadable.New.Filling.IsFillingData.exists_intermediateGroup_places`, `GRHReadable.New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le`, `GRHReadable.New.Filling.IsFillingData.siegel_sum_le_lintegral_sphere`, `GRHReadable.New.Filling.IsNearPairOverAgreeingBlock.corank_le_and_pairDiscriminant_le`, `GRHReadable.New.Filling.enorm_amplitudeSum_le_of_termDiscNorm_le`, `GRHReadable.New.Filling.enorm_amplitudeSum_mul_le`, `GRHReadable.New.Filling.exists_tsum_schurWeight_le`, `GRHReadable.New.Filling.integral_classCutoff_eq_unipotentCovolume`, `GRHReadable.New.Filling.linkSecondMoment_le_of_le_meetNorm`, `GRHReadable.New.Filling.lintegral_classCutoff_mul_sq_le`, `GRHReadable.New.Filling.minorNorm_sq_le_linkDiscSq_mul`, `GRHReadable.New.Filling.nonempty_linkSplitting`, `GRHReadable.New.Filling.pairDiscriminant_sq_le`, `GRHReadable.New.Filling.secondMoment_remainingTerms_le`, `GRHReadable.New.Filling.sum_norm_reducedCharMean_sq_le`, `GRHReadable.New.Filling.sum_norm_sum_cosetAmplitude_sq_le`, `GRHReadable.New.Filling.sum_secondMoment_le` and `GRHReadable.New.Filling.tsum_lintegral_classCutoff_mul_majorant_le`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_05.hex_9a.Def_GRHReadableT126
import Definitions.hex_ed.hex_62.Def_GRHReadableT127
import Definitions.hex_24.hex_28.Def_GRHReadableT128
import Definitions.hex_f2.hex_4c.Def_GRHReadableT134
import Definitions.hex_f7.hex_27.Def_GRHReadableT135
import Definitions.hex_7c.hex_c3.Def_GRHReadableT138
import Definitions.hex_b7.hex_0a.Def_GRHReadableT139
import Definitions.hex_d0.hex_0a.Def_GRHReadableT140
import Definitions.hex_fa.hex_7c.Def_GRHReadableT141
import Definitions.hex_93.hex_4d.Def_GRHReadableT142
import Definitions.hex_f3.hex_80.Def_GRHReadableT143

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.PAdicGauge
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The p-adic gauge of algebraic forms, class sums, and integral forms of a level

Fix a prime `p` and a map `ιₚ : ℂ →+* ℂ_[p]`, written ι in prose and given by the instance
`[ι : PadicPlace p]`. The gauge `New.weylGauge κ e g ξ` is the largest `p`-adic absolute value of a
coordinate of `g⁻¹ ι(ξ)`, for a finite adelic unitary point `g` acting in weight `(κ, e)`. It
measures the `p`-integrality of the values of algebraic forms (`New.AlgForm`). The file proves
invariance properties of the gauge, bounds the forms `New.deltaForm` on `New.stdSpace E n` that are
supported on one double coset, bounds class sums over `Γ \ G / K`, and studies the sizes of
algebraic forms whose level is cut out at finitely many split places.

## Main definitions and results

* `New.exists_mul_mem_integralAbove`: a rational point moves `g` to a point integral above `p`.
* `New.LevelPlaces.LevelForm`: forms of weight (κ, e) on which the level `New.levelOf` of H acts
  through χ, a finite-dimensional inner product space under the class sum of the Gram pairing.
* `New.gramForm_mem_embValRing`: the Gram pairing of two vectors of gauge at most one, for
  `ι ∘ conj` and for `ι`, is integral; `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`: so is
  the inner product of two such forms, after multiplication by a common multiple of the orders of
  the stabilisers.
* `New.LevelPlaces.LevelForm.valueCoord`, `New.LevelPlaces.LevelForm.valueMetric`: coordinates of a
  form in which the inner product has a rational matrix, if the classes have no nontrivial
  automorphisms.
* `New.Rows.weylGauge_classSum_le_one`: `p`-integrality (gauge `New.weylGauge` at most one) passes
  to the class sum after multiplication by a common multiple of the orders of the stabilisers.

Notions from other files:
* `New.weylGauge`: at the infinite place τ, g⁻¹ acts through its component at the prime induced by
  the embedding x ↦ ι(Φ_τ(x̄)) of E into ℂ_p.
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.integralAbove`: the subgroup of finite adelic unitary points whose components at all primes
  above p are integral invertible matrices.
* `New.classSum`: the class sum of f, that is, the sum over the double cosets c in Γ\G/K of
  f(g_c)/#(Γ ∩ g_c K g_c⁻¹), with g_c a chosen representative; `New.classAut` is Γ ∩ gKg⁻¹.
* `New.stdLevel`: K₀ = G_f ∩ GL_n(Ô), the stabiliser of the standard lattice in the finite adelic
  unitary group G_f = `New.Gf`; `New.maxCompactAt n w` is its part supported at w and w̄.

## Relation to the literature

Known; see `Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` and `Lib.Adelic.Hecke.ClassSums` for
sources.
-/

noncomputable section

/-!
## Invariance of the gauge, integral forms, weak approximation above p

* `New.GaugeLe`, `New.integralFormsAt`: bounds for forms, and the module of integral forms over the
  valuation ring `New.embValRing` of `ι`.
-/

/-!
## Classes at a level and the gauge of delta forms

* `New.StdClasses`: the set of classes `Γ \ G_f / K` at a level `K`, where `G_f = New.Gf E n` is the
  finite adelic group and `Γ` is the image of its rational points.
* `New.Rows.weylGauge_deltaForm_le`: the values of the delta form made from `v` at `x` have gauge at
  most the gauge of `v` at `x`.
* `New.Rows.weylNormSq_deltaForm_le`: after any automorphism `σ` of `ℂ`, the values of the delta
  form have squared norm at most `#Aut(x)²` times that of `σ ∘ v`.
-/

/-!
## Algebraic forms of a level: class sum metrics and integral forms

Algebraic forms on the standard definite space `New.stdSpace` whose level is cut out at finitely
many split places, and their sizes under the automorphisms of ℂ and the embeddings ℂ → ℂ_l.

* `New.LevelPlaces`: two finite families of split places; `New.fockLetters`, `New.letterPoly`:
  substitution of sums of variables into the polynomial of a vector of weight κ.
* `New.LevelPlaces.LevelForm.innerAt`, `New.LevelPlaces.LevelForm.norm_map_inner_le`: the pairing
  after an automorphism σ of ℂ, and Cauchy–Schwarz for σ of the inner product.
* `New.LevelPlaces.LevelForm.integralForms`, `New.LevelPlaces.LevelForm.norm_nsmul_inner_le_one`:
  forms integral at j : ℂ → ℂ_l, and integrality of their inner products.

A form takes values in coordinate vectors indexed by `New.WeylIndex`, paired by the integer matrix
`New.weylGram`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.MvPolynomial _root_.ComplexConjugate _root_.ComplexOrder _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Real _root_.GRHReadable.New.«GL» _root_.GRHReadable.Finset _root_.Finset

namespace LevelPlaces

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {S : LevelPlaces E}
  {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

namespace LevelForm

/-! ### Coordinates of a form -/

/-- The coordinates of the values of a form at fixed representatives of the classes. -/
def valueCoord : S.LevelForm H χ κ e →ₗ[ℂ] ValueIndex H κ → ℂ :=
  LinearMap.pi fun i ↦ LinearMap.proj i.2 ∘ₗ Rows.evalForm i.1.out

lemma posDef_valueMetric :
    ((valueMetric H κ).map (↑) : Matrix (ValueIndex H κ) (ValueIndex H κ) ℂ).PosDef := by
  classical
  simpa [map_valueMetric] using PosDef.one.kronecker weylGramOver_posDef

/-- If the classes have no nontrivial automorphisms, then the class sum of the Gram pairings of the
values conjugated by σ is the pairing of the conjugated coordinates for `valueMetric`. -/
lemma stdClassSum_gramForm_eq
    (h_free : ∀ g : Gf E n, classAut stdRatPoints (levelOf S.placeAt H) g = ⊥) (σ : ℂ ≃+* ℂ)
    (φ φ' : S.LevelForm H χ κ e) :
    (stdClassSum (levelOf S.placeAt H) fun g : Gf E n ↦ gramForm (σ ∘ φ g) (σ ∘ φ' g)) =
      star (σ ∘ valueCoord φ) ⬝ᵥ (valueMetric H κ).map (↑) *ᵥ (σ ∘ valueCoord φ') := by
  -- Each class has weight one, and the Gram matrix acts on each class block by itself.
  classical
  rw [map_valueMetric, stdClassSum, classSum, finsum_eq_sum_of_fintype, dotProduct,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ ↦ ?_
  have h_apply (ψ : S.LevelForm H χ κ e) (i) : valueCoord ψ (c, i) = ψ c.out i := rfl
  simp [h_free, Fintype.sum_prod_type, h_apply, one_apply, gramForm_apply, dotProduct, mulVec]

end LevelForm

end LevelPlaces

end New

/-!
## Integrality and size of class sums

Arithmetic of class sums `New.classSum Γ K f = ∑ f g / #Aut g` over `Γ \ G / K`, for functions with
values in a weight module `New.WeylIndex V κ → ℂ`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.OrbitalUnfolding
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-! ## Orbital integrals and the comparison of traces -/

open _root_.NumberField _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Module _root_.Matrix.Module _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Complex _root_.MulAction _root_.GRHReadable.New.Variety _root_.GRHReadable.Finset _root_.Finset _root_.Equiv _root_.Real _root_.ConjAct _root_.ENNReal
open scoped _root_.Matrix.Norms.L2Operator _root_.InnerProductSpace _root_.ComplexOrder

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Classes of pairs `(x, y)` of a finite adelic frame `x`, up to the unitary group on the right,
and an invertible rational matrix `y`, under `z • (x, y) = (z x, z y z⁻¹)` for rational `z`. For a
space `V` the class of `(V.xFin, γ)` records the conjugacy class of the rational isometry `γ`, so
that the conjugacy classes of different spaces can be compared. A pair is stored as a marked triple
with the trivial mark. -/
abbrev FrameClass (E n : Type) [Field E] [CMType E] [Fintype n] [DecidableEq n] : Type :=
  orbitRel.Quotient (GL n E) (MarkedTriple (U (1 : Matrix n n (𝔸f E))) Unit)

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Avatar.HeckeBaseChange
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-- In a chart `L : PadicPlaceEmbedding E A ℓ` at `A` above `ℓ` (`decompRep` restricts to the
decomposition group at `A`; `cyclotomicGp` is the cyclotomic character of its image `L.toGp g`),
twisting the scalar representation of `μ` by the `d`-th power of the cyclotomic character is its
Tate twist by `d`. -/
lemma decompRep_scalarRep_cyclotomicCharIn_pow_mul [PadicIso ℓ]
    (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ)
    (A : ClosurePlace) (d : ℕ) [L : PadicPlaceEmbedding E A ℓ] (g : decompGroup Gal(Ω/E) A)
    (x : Fin 1 → PadicAlgCl ℓ) :
    decompRep (scalarRep (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ ^ d * μ)) A g x =
      (cyclotomicGp (L.toGp g) ^ (d : ℤ)).val • decompRep (scalarRep μ) A g x := by
  simp [scalarRep, PadicPlaceEmbedding.cyclotomicGp_eq_cyclotomicChar, mul_smul, ← map_pow,
    ← smul_def]

/-- In a chart at `A` above `ℓ`, the scalar representation of `μ` is the Tate twist by `-d` of its
twist by the `d`-th power of the cyclotomic character. -/
lemma decompRep_scalarRep_eq_cyclotomicCharIn_pow_mul [PadicIso ℓ]
    (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ) (A : ClosurePlace) (d : ℕ) [L : PadicPlaceEmbedding E A ℓ]
    (g : decompGroup Gal(Ω/E) A) (x : Fin 1 → PadicAlgCl ℓ) :
    decompRep (scalarRep μ) A g x =
      (cyclotomicGp (L.toGp g) ^ (-d : ℤ)).val •
        decompRep (scalarRep (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ ^ d * μ)) A g x := by
  rw [decompRep_scalarRep_cyclotomicCharIn_pow_mul]
  simp [smul_smul, ← mul_pow]

/-- Twisting a character by the `d`-th power of the cyclotomic character keeps it unramified or
crystalline at `A`. -/
lemma isGoodAt_scalarRep_cyclotomicCharIn_pow_mul [PadicIso ℓ] (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ)
    (A : ClosurePlace) (d : ℕ) (h : IsGoodAt (scalarRep μ) A) :
    IsGoodAt (scalarRep (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ ^ d * μ)) A := by
  obtain ⟨h_inertia, h_crys⟩ := h
  -- The cyclotomic character is trivial on inertia away from `ℓ`; the crystalline part passes to
  -- the Tate twist.
  refine ⟨?_, h_crys.tate_twist d (decompRep_scalarRep_cyclotomicCharIn_pow_mul μ A d)⟩
  simpa +contextual [scalarRep, cyclotomicChar_eq_one_of_mem_inertiaGroup (A := A)] using h_inertia

/-- Twisting a character by the `d`-th power of the cyclotomic character lowers its jumps at `A`
by `d`. -/
lemma hasJumpsAt_scalarRep_cyclotomicCharIn_pow_mul [PadicIso ℓ] (μ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ)
    (A : ClosurePlace) (d : ℕ) (n : (E →+* ℂ) → ℤ)
    (h : HasJumpsAt (scalarRep μ) A fun τ : E →+* ℂ ↦ {n τ + d}) :
    HasJumpsAt (scalarRep (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ ^ d * μ)) A fun τ : E →+* ℂ ↦
      {n τ} := by
  -- The jump `u` of the twist has the multiplicity of the jump `u + d` of `μ`.
  intro L γ τ hτ u
  simp [← jump_twist_cyclotomicGp (-d) (decompRep_scalarRep_eq_cyclotomicCharIn_pow_mul μ A d),
    ← h hτ,
    Multiset.count_singleton]

end HeckeTwist

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.TwistedTraceIdentity
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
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

/-- Twisted trace identity for a step `E'/E` (`IsStep`) and `σ ≠ 1` in its Galois group. Let
`L ≤ K ≤ stdLevel E' n` with `L` open and `σ`-stable, and let every `s ∈ K` of twisted norm one be
`t * (σ t)⁻¹` with `t ∈ K` (`hK_split`). Then for some `c ≠ 0`, an operator `t` on forms of weight
`κ.baseChange` over `E'` (a) turns translation by `g` into that by `σ g`, (b) keeps `L`-fixed forms,
and (c) has `tr (T' * t) = c * tr T` for Hecke operators `T'`, `T` of a matching pair `(φ, f)`. -/
lemma New.twisted_trace_identity {E E' n : Type} [Field E] [CMType E] [Field E'] [Algebra E E']
    [Fintype n] [DecidableEq n] {σ : Gal(E'/E)} (hσ : σ ≠ 1) {μ : (𝔸f E)ˣ →* ℂˣ} [CMTypeOver E E']
    [IsStep (E := E) E' μ] (κ : Weight E) {K L : Subgroup (Gf E' n)} (hK : K ≤ stdLevel E' n)
    (hL : L ≤ K) (hL_open : L.IsOpen) (hL_σ : L.comap (galoisGf σ) = L)
    (hK_split : ∀ s ∈ K,
      twistedNorm (galoisGf σ) (finrank E E') s = 1 → ∃ t ∈ K, galoisGf σ t = s⁻¹ * t) :
    ∃ c ≠ (0 : ℂ), ∃ t : End ℂ ((stdSpace E' n).forms κ.baseChange),
      -- (a) the operator `t` on forms over `E'` turns translation by `g` into translation by `σ g`
      (∀ (g : Gf E' n) (ψ : (stdSpace E' n).forms κ.baseChange),
        t ((stdSpace E' n).formTranslation κ.baseChange g ψ) =
          (stdSpace E' n).formTranslation κ.baseChange (galoisGf σ g) (t ψ)) ∧
      -- (b) `ht`: `t` preserves the `L`-fixed forms
      ∃ ht : ∀ x ∈ levelSpace ((stdSpace E' n).formTranslation κ.baseChange) L,
        t x ∈ levelSpace ((stdSpace E' n).formTranslation κ.baseChange) L,
        -- (c) for a matching pair of functions, the twisted trace is `c` times the trace
        ∀ (f : Gf E n → ℂ) (φ : U (1 : Matrix n n (𝔸f E')) → ℂ),
        IsMatchingPair (adeleMap_star σ) (finrank E E') 1 (kerCompNorm E' μ) baseChangeGf K f φ →
        ∀ (T : End ℂ (levelSpace ((stdSpace E n).formTranslation κ) (L.comap baseChangeGf)))
          (T' : End ℂ (levelSpace ((stdSpace E' n).formTranslation κ.baseChange) L)),
          IsOperatorOf ((stdSpace E n).formTranslation κ) (L.comap baseChangeGf) T f →
          IsOperatorOf ((stdSpace E' n).formTranslation κ.baseChange) L T' φ →
          (T' * t.restrict ht).trace ℂ
              (levelSpace ((stdSpace E' n).formTranslation κ.baseChange) L) =
            c * T.trace ℂ
              (levelSpace ((stdSpace E n).formTranslation κ) (L.comap baseChangeGf)) := by
  -- Both traces are weighted sums of orbital terms (`isSampleTotal_twisted_trace`), over pairs
  -- `(y, γ)` for `E` and `(x, δ)` for `E'`. A rational `A ν` and an adelic `B ν`, built from the
  -- roots in `IsMatchingPair`, send `(y, γ)` to a pair `(B⁻¹ y, A⁻¹)` with the same term, `A⁻¹`
  -- having twisted norm `j γ`. By `hK_split` and the Hasse principle every non-zero term over `E'`
  -- is reached up to a move; `IsSampleTotal.mul_eq_mul_of_bijOn` counts the moves.
  have h_wt := exists_trace_mul_weightRep_eq_of_twistedNorm_eq (n := n) hσ κ
  extract_lets j ω ρ at h_wt
  obtain ⟨s, hs, h_wt⟩ := h_wt
  -- `s` intertwines `ρ δ` with `ρ (ω δ)` (`hs`), and `tr (s * ρ δ)` is the character of weight `κ`
  -- at `γ` when `δ` has twisted norm `j γ` (`h_wt`).
  let e : U (1 : Matrix n n E') →* Gf E' n :=
    U.map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
      (map_one (algebraMap E' (𝔸f E')).mapMatrix)
  have h_emb : (stdSpace E' n).embFin = e := by simp [e, U.map, DFunLike.ext_iff, Gf.val_ext_iff]
  have h_maps : New.IsBaseChangeMaps σ j ω e := New.isBaseChangeMaps μ hσ
  -- The trace formula over `E` (untwisted) and over `E'` (twisted by `σ`, as an automorphism).
  -- `τ` and `θ` are data built by tactics; `erw`: `simp` leaves `σ⁻¹` and `σ` composed as an
  -- unnamed identity ring hom, which `adeleMap_id` matches only up to unfolding.
  let τ : U 1 ≃* U 1 := by
    apply ω.toMulEquiv (mapEnd (map_star_CM ↑σ⁻¹)) <;> ext <;> simp [ω, U.map]
  let θ : Gf E' n ≃* Gf E' n := by
    apply (galoisGf σ).toMulEquiv (galoisGf σ⁻¹) <;> ext <;> simp [U.map, Gf.atPlace,
      RingHom.comp] <;> erw [adeleMap_id]
  have hK_E : K.comap baseChangeGf ≤ stdLevel E n := fun _ h ↦ baseChangeGf_mem_stdLevel.1 (hK h)
  obtain ⟨c, hc, h_forms, h_level, h_tr⟩ :=
    (stdSpace E n).isSampleTotal_twisted_trace κ 1 continuous_id hK_E (L.comap_mono hL)
      (hL_open.preimage continuous_baseChangeGf) rfl 1 (by simp) 1 (by simp)
  have h_tr'_of := (stdSpace E' n).isSampleTotal_twisted_trace κ.baseChange θ
    (continuous_map : Continuous (galoisGf σ⁻¹)) hK hL hL_open hL_σ τ
  rw [h_emb] at h_tr'_of
  obtain ⟨c', hc', ht, ht', h_tr'⟩ := h_tr'_of h_maps.map_apply_eq_galoisGf s hs
  refine ⟨c' / c, div_ne_zero hc' hc,
    (s.compLeft (Gf E' n) ∘ₗ LinearMap.funLeft ℂ (WeylIndex n κ.baseChange.1 → ℂ) θ.symm).restrict
      ht, fun g ψ ↦ ?_, ht', fun f φ h_pair T T' hT hT' ↦ ?_⟩
  · -- The operator precomposes with `σ⁻¹`, which turns translation by `g` into that by `σ g`.
    ext
    simp [show θ.symm (galoisGf σ g) = g from θ.symm_apply_apply g]
  rw [div_mul_eq_mul_div, eq_div_iff hc]
  obtain ⟨Good, A, B, h_roots : New.IsMatchingRoots σ K f φ j ω e Good A B⟩ :=
    New.exists_isMatchingRoots hσ h_pair h_maps
  -- `m` sends a pair over `E` to the pair over `E'` with the same term.
  let m (p : Gf E n × U (1 : Matrix n n E)) : Gf E' n × U (1 : Matrix n n E') :=
    ((B (j p.snd))⁻¹ * baseChangeGf p.fst, (A (j p.snd))⁻¹)
  let F (p : Gf E n × U 1) : ℂ := f (p.fst⁻¹ * (stdSpace E n).embFin p.snd * p.fst) *
    ((stdSpace E n).weightRep κ.1 κ.2 p.snd).trace ℂ _
  let F' (p : Gf E' n × U 1) : ℂ :=
    φ (p.fst⁻¹ * e p.snd * galoisGf σ p.fst) * (ρ p.snd * s).trace ℂ _
  refine IsSampleTotal.mul_eq_mul_of_bijOn (B := U 1) (F := F) F' (h_tr hT) (h_tr' hT') m
    {p | Good (j p.snd)} (fun p hp ↦ ?_) (fun p hp y g ⟨hk, hg⟩ ↦ ?_) fun (x, δ) hx ↦ ?_
  · -- A non-zero term over `E` has a good `j γ`.
    exact h_roots.good_of_apply_ne_zero p.fst p.snd (left_ne_zero_of_mul hp)
  · -- A move from `y` to `m p` keeps the value of `φ`, by twisted `K`-invariance, and the trace.
    have h_val : φ (y.fst⁻¹ * e y.snd * galoisGf σ y.fst) =
        f (p.fst⁻¹ * (stdSpace E n).embFin p.snd * p.fst) := by
      rw [h_roots.apply_inv_mul_embFin_mul_eq h_maps p.fst p.snd hp,
        ← h_roots.apply_inv_mul_mul_galoisGf _ hk ((m p).fst⁻¹ * _ * _)]
      simp [m, ← hg, h_maps.map_apply_eq_galoisGf, τ, mul_assoc]
    have h_trace :
        (ρ y.snd * s).trace ℂ _ = ((stdSpace E n).weightRep κ.1 κ.2 p.snd).trace ℂ _ := by
      simp [m, τ, ← hg, ← h_wt _ _ (h_roots.twistedNorm_inv h_maps hp), ← hs,
        (ρ g⁻¹).trace_mul_comm, s.trace_mul_comm, ← ρ.map_mul g, mul_assoc]
    simp only [F, F', h_val, h_trace]
  -- A non-zero term `(x, δ)` over `E'` is reached from a pair over `E`.
  exact h_roots.exists_bijOn_of_ne_zero hK_split h_maps τ (fun _ ↦ rfl) m (fun _ ↦ rfl)
    (left_ne_zero_of_mul hx)

end TwistedTraceIdentity
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.PrimeDegreeTransfer
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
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

/-- For the empty set of places and trivial local groups, the constant functions 1 are matching
local data (`New.IsLocalMatching`). -/
lemma isLocalMatching_empty [hμ : IsStep (E := E) E' μ] :
    IsLocalMatching μ ∅ (1 : Unit →* Gf E n) (1 : Unit →* Gf E' n) ⊤ ⊤ {()} 1 1 := by
  -- Take the whole group for `K`; the idempotent of the empty set of places is `0`.
  have h_idem : idem ∅ = (0 : 𝔸f E') := by
    ext u
    simp
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(E'/E), σ ≠ 1 := hμ.exists_gal_ne_one
  -- Take some `σ ≠ 1` and the trivial retractions. The empty set is finite, and `⊤` is open and
  -- `σ`-stable, with pull-back `⊤` under base change.
  refine ⟨σ, hσ, 1, 1, ⟨?_, ?_, ?_, toFinite _, by simp⟩, by simp, isOpen_univ, ⊤, ?_, ?_, ?_⟩
  · simp [IsHeckeFunction, toFinite]
  · simp [IsLocalRetraction, trivialOn]
  · simp [IsLocalRetraction, trivialOn, placesAbove]
  · -- The level above no place is the whole group.
    exact ⟨le_top, fun g _ ↦ mem_localLevel.mpr (by simp [placesAbove])⟩
  · -- Above no place every cocycle splits, with `t = 1`.
    exact fun s _ _ ↦ ⟨1, Subgroup.mem_top 1, by simp [placesAbove, h_idem]⟩
  · -- With the idempotent `0`, the matching conditions for the constant functions `1` hold.
    simp [placesAbove, IsMatchingPair, IsNormRoot, IsRootQuotient, twistedNorm_map_eq_prod, h_idem]

/-- Let `m` be a base change level below the stabiliser of the form `f` (`New.IsBaseChangeLevel`).
For a place `w` that is unramified in the step and at which `f` is spherical, each `m u` with `u`
above `w` or `w̄` is the maximal compact subgroup `localIntGL n u`. -/
lemma IsBaseChangeLevel.eq_localIntGL_of_mem_sphericalAt {σ : Gal(E'/E)} {κ : Weight E}
    {f : (stdSpace E n).forms κ} {m : (u : FinPlace E') → Subgroup (GL n (LocField u))}
    (hm : IsBaseChangeLevel σ μ (rightStabilizer f.val) m) {w : FinPlace E}
    (hw_unram : IsStepUnramifiedAt E' μ w)
    (hf : f ∈ sphericalAt ((stdSpace E n).formTranslation κ) w) :
    ∀ u ∈ placesAbove E' {w}, m u = localIntGL n u := by
  refine hm.eq_localIntGL w hw_unram ?_
  simpa [LE.le, funext_iff] using mem_levelSpace_formTranslation_iff.mp hf

/-- Let `σ ≠ 1`, let `f` be a form of weight `κ` over `E`, and let `Z` be a set of places of `E`.
Let `L₁` be an open `σ`-stable subgroup over `E'` that contains the elements trivial above
`Z ∪ Z̄`, and let `K ⊇ L₁` consist of elements integral above `Z ∪ Z̄`, with `σ`-cocycles that
split above `Z ∪ Z̄`. Then there is a level `𝓛` with the properties of `IsTransferLevel`. -/
lemma exists_isTransferLevel [hμ : IsStep (E := E) E' μ]
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) {κ : Weight E}
    (f : (stdSpace E n).forms κ) {Z : Set (FinPlace E)} {K L₁ : Subgroup (Gf E' n)}
    (h_off : trivialOn n (placesAbove E' Z) ≤ L₁) (hL₁_open : L₁.IsOpen)
    (hL₁_σ : ∀ k : Gf E' n, galoisGf σ k ∈ L₁ ↔ k ∈ L₁) (hL₁_le : L₁ ≤ K)
    (hK_le : K ≤ localLevel n (placesAbove E' Z))
    (hK_coh : CocyclesSplit (finrank E E') (idem (placesAbove E' Z)) K (galoisGf σ)) :
    ∃ (X : Set (FinPlace E)) (K₁ C 𝓛 : Subgroup (Gf E' n)),
      IsTransferLevel σ μ f Z X K L₁ K₁ C 𝓛 := by
  -- The level `𝓛` is `L₁` above `Z ∪ Z̄` and `N` elsewhere, where `N` is cut out by the local
  -- levels `m u` that `exists_isBaseChangeLevel` gives for the stabiliser of `f`. `X` is the set
  -- of split matched places off `Z ∪ Z̄` above which the `m u` are maximal, and `Y` the remaining
  -- places.
  obtain ⟨f_open, -⟩ := f.property
  obtain ⟨m, hm⟩ := exists_isBaseChangeLevel hσ f_open
  let X : Set (FinPlace E) := {w | w ∉ Z.conjClosure ∧
    (∀ u ∈ placesAbove E' {w}, m u = localIntGL n u) ∧ w.IsSplit ∧ IsMatched E' μ w}
  have X_notMem (w : FinPlace E) : w ∈ X → w ∉ Z.conjClosure :=
    fun ⟨hw_off, _hw_max, _hw_split, _hw_matched⟩ ↦ hw_off
  have X_eq_Kw (w : FinPlace E) : w ∈ X → ∀ u ∈ placesAbove E' {w}, m u = localIntGL n u :=
    fun ⟨_hw_off, hw_max, _hw_split, _hw_matched⟩ ↦ hw_max
  let N : Subgroup (Gf E' n) := localLevel n (placesAbove E' Z)ᶜ m

  obtain ⟨Y, idem_XY, on_X_le, XY_eq, idem_sum, N_eq⟩ : ∃ Y : Set (FinPlace E),
      idem (placesAbove E' X) * idem (placesAbove E' Y) = 0 ∧
      supportedOn n (placesAbove E' X) ≤ localLevel n (placesAbove E' Y) m ∧
      placesAbove E' (X ∪ Y) = (placesAbove E' Z)ᶜ ∧
      idem (placesAbove E' X) + idem (placesAbove E' Y) = 1 - idem (placesAbove E' Z) ∧
      N = localLevel n (placesAbove E' X) ⊓ localLevel n (placesAbove E' Y) m :=
    exists_remaining_places (fun w hw ↦ not_or.mp (X_notMem w hw)) fun x ↦ X_eq_Kw x x.property
  have N_level : IsMatchingLevel σ μ (X ∪ Y) N := by
    simpa [N, ← XY_eq] using hm.isMatchingLevel (X ∪ Y)
  have N_coh : CocyclesSplit (finrank E E') (idem (placesAbove E' Z)ᶜ) N (galoisGf σ) := by
    simpa [← XY_eq] using N_level.cocyclesSplit
  have Z_σ (u : FinPlace E') : u.comap σ ∈ placesAbove E' Z ↔ u ∈ placesAbove E' Z := by
    simp [placesAbove]
  refine ⟨X, K ⊓ N, localLevel n (placesAbove E' Y) m, L₁ ⊓ N,
    { le_stdLevel := ?_
      le := inf_le_inf_right N hL₁_le
      isOpen := hL₁_open.inter N_level.isOpen
      comap_galoisGf := ?_
      -- `K` has no `σ`-cohomology above `Z ∪ Z̄` and `N` none elsewhere.
      exists_coboundary := exists_mem_inf_galoisGf_eq_inv_mul_of_cocyclesSplit Z_σ
        (h_off.trans hL₁_le)
        trivialOn_le_localLevel hK_coh N_coh
      eq_inf := by rw [← N_eq]
      supportedOn_le := ?_
      supportedOn_placesAbove_le := on_X_le
      isSplit := fun _w ⟨_hw_off, _hw_max, hw_split, _hw_matched⟩ ↦ hw_split
      isMatched := fun _w ⟨_hw_off, _hw_max, _hw_split, hw_matched⟩ ↦ hw_matched
      notMem_conjClosure := X_notMem
      kf_inf_supportedOn_le := fun w hw _ hS ↦
        inf_supportedOn_le_inf_localLevel h_off (X_notMem w hw) (X_eq_Kw w hw) hS
      isMatchingPair_mul := ?_
      mem_levelSpace := ?_
      kf_inf_supportedOn_le_of_mem_sphericalAt := fun w hw hw_unram hf _ hS ↦
        inf_supportedOn_le_inf_localLevel h_off hw (hm.eq_localIntGL_of_mem_sphericalAt hw_unram hf)
          hS
      mem_of_isMatched := fun w hw hw_split hw_matched hf ↦
        ⟨hw, hm.eq_localIntGL_of_mem_sphericalAt hw_matched.isStepUnramifiedAt hf, hw_split,
          hw_matched⟩ }⟩
  · -- `K` is integral above `Z ∪ Z̄`, and `N` elsewhere.
    rintro g ⟨hg_K, hg_N⟩
    refine mem_stdLevel_iff.mpr fun u ↦ ?_
    by_cases hu : u ∈ placesAbove E' Z
    exacts [hK_le hg_K u hu, hm.le_localIntGL u (hg_N u hu)]
  · ext k
    simp [hL₁_σ, N_level.galoisGf_mem_iff]
  · rw [← N_eq]
    exact (supportedOn_le_trivialOn (by simp)).trans trivialOn_le_localLevel
  · intro f₁ f₂ φ₁ φ₂ h₁ h₂
    rw [N_eq]
    exact h₁.mul_mul h₂ (hm.isMatchingLevel Y).isMatchingPairAbove_indicator idem_XY idem_sum
  · -- An element of `𝓛` over `E` that is trivial on `Z` lies in every `m u`, so it fixes `f`.
    rw [mem_levelSpace]
    rintro ⟨g, g_off, -, g_N⟩
    have hg_stab : g ∈ rightStabilizer f.val :=
      hm.comap_le (baseChangeGf_mem_localLevel_univ g_off g_N)
    simpa [Subtype.ext_iff, funext_iff] using hg_stab

/-- In prime degree, let `σ ≠ 1`, and let `t` preserve the `L`-fixed vectors and turn the action of
`g` into that of `σ g`. Let all places above `w` be split with `L` maximal there, and let `A u` be
the `i`-th spherical operator at `u` on the `L`-fixed vectors. If `Θ u = Θ v` whenever
`t * A u = A v * t`, then `Θ` takes the same value at all places above `w`. -/
lemma apply_eq_of_twist_heckeSplit [IsGalois E E'] [Fact (finrank E E').Prime]
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) {W : Type*} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (Gf E' n) W} {L : Subgroup (Gf E' n)} {t : End ℂ W}
    (t_twist : ∀ (g : Gf E' n) (x : W), t (π g x) = π (galoisGf σ g) (t x))
    (t_mem : ∀ x ∈ levelSpace π L, t x ∈ levelSpace π L) {w : FinPlace E}
    (h_split : ∀ u : {u : FinPlace E' // u.below E = w}, u.val.IsSplit)
    (h_max : ∀ u : {u : FinPlace E' // u.below E = w}, maxCompactAt n u.val ≤ L) {i : ℕ}
    {A : {u : FinPlace E' // u.below E = w} → End ℂ (levelSpace π L)}
    (hA : ∀ (u : {u : FinPlace E' // u.below E = w}) (x : levelSpace π L),
      (A u x : W) = heckeSplit π (h_split u) i x)
    {Θ : {u : FinPlace E' // u.below E = w} → ℂ}
    (hΘ : ∀ u v : {u : FinPlace E' // u.below E = w},
      t.restrict t_mem * A u = A v * t.restrict t_mem → Θ u = Θ v)
    (u v : {u : FinPlace E' // u.below E = w}) : Θ u = Θ v := by
  -- `t` carries the spherical operator at `u'.comap σ` to the one at `u'`, so `Θ` agrees at these
  -- two places; `σ` generates the Galois group.
  have Θ_comap (u' v' : {u : FinPlace E' // u.below E = w}) (h_comap : v'.val = u'.val.comap σ) :
      Θ v' = Θ u' := by
    refine hΘ v' u' (LinearMap.ext fun x ↦ Subtype.ext ?_)
    have hx_spherical : t x ∈ sphericalAt π u'.val :=
      levelSpace_anti (h_max u') (t_mem x x.property)
    have h_carry : ∀ hv' : v'.val.IsSplit,
        t (heckeSplit π hv' i x) = heckeSplit π (h_split u') i (t x) := by
      rw [h_comap]
      exact fun hv' ↦ map_heckeSplit_comap t_twist hv' (h_split u') i hx_spherical
    calc t (A v' x) = t (heckeSplit π (h_split v') i x) := by rw [hA]
      _ = heckeSplit π (h_split u') i (t x) := h_carry (h_split v')
      _ = A u' (t.restrict t_mem x) := (hA u' (t.restrict t_mem x)).symm
  let Agree (u' : FinPlace E') : Prop := ∀ hu' : u'.below E = w, Θ ⟨u', hu'⟩ = Θ v
  have agree_comap (u' : FinPlace E') (h_agree : Agree u') : Agree (u'.comap σ) := by
    intro hσu'
    have hu' : u'.below E = w := by rwa [below_comap] at hσu'
    rw [← h_agree hu']
    exact Θ_comap ⟨u', hu'⟩ _ rfl
  exact FinPlace.induction_on_comap (p := Agree) hσ agree_comap
    (v.property.trans u.property.symm) (fun _hv ↦ rfl) u.property

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Limit.TraceLimit
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.hodgeTateMaps end GRHReadable.New.Period.hodgeTateMaps
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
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

/-- Limits of traces keep the local clauses: unramified or crystalline, the jumps, and the
polynomials that kill a Weil element (`IsTraceLimit.isGoodAt`, `.jumpsRelAt`, `.polyKillsAt`). -/
lemma local_clauses_of_trace_limit [PadicIso ℓ] {r : GalRep ℓ E m} {A : ClosurePlace}
    {F : Filter I} [NeBot F] {a : (η : I) → ι η → PadicAlgCl ℓ}
    {ρ : (η : I) → ι η → PadicRep Gal(Ω/E) ℓ}
    (h : IsTraceLimit r A F a ρ) {R R' : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ}
    {J' : (η : I) → ι η → (E →+* ℂ) → Multiset ℤ}
    (h_jump : ∀ (η : I) (i : ι η), JumpsRelAt (ρ η i).rep A R' (J' η i))
    (h_rel : ∀ (τ : E →+* ℂ) (u : ℤ) (x : (η : I) → ι η → ℕ) (n : ℕ),
      (∀ (η : I) (i : ι η), R' ((J' η i τ).count u) (x η i)) →
      Tendsto (fun η : I ↦ ∑ i : ι η, a η i * x η i) F (nhds n) →
      R ((J τ).count u) n) :
    IsGoodAt r A ∧
    JumpsRelAt r A R J ∧
    ∀ ⦃s : Gal(Ω/E)⦄ ⦃n : ℕ⦄ ⦃P : (PadicAlgCl ℓ)[X]⦄ ⦃Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]⦄,
      P.natDegree < n →
      (∀ (η : I) (i : ι η), (Q η i).natDegree < n ∧ PolyKillsAt (ρ η i).rep A s (Q η i)) →
      (∀ l : ℕ, TendstoUniformly
          (fun (η : I) (g : Gal(Ω/E)) ↦
            ∑ i : ι η, a η i * (Q η i).coeff l * ((ρ η i).rep g).val.trace)
          (fun g : Gal(Ω/E) ↦ P.coeff l * (r g).val.trace) F) →
      PolyKillsAt r A s P :=
  ⟨h.isGoodAt, h.jumpsRelAt h_jump h_rel, fun _ _ _ _ hP hQ h_coeff ↦
    h.polyKillsAt hP (fun η i ↦ (hQ η i).left) (fun η i ↦ (hQ η i).right) h_coeff⟩

end New.GaloisRep

end LocalLimit
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.CuspidalTypes
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-- Suppose that for each embedding `τ` there is a continuous `ρ` which, at `F`-almost all places
`w`, is unramified or crystalline, has every member of `J τ` among its jumps at `τ`, and has
geometric Frobenius killed by `P w`. (`Set.indicator {τ} J` is `J τ` at `τ` and the empty multiset,
no condition, elsewhere.) Then there is one continuous `r` such that (a) every diagonal matrix is
in the span of its image, and (b) the same conditions hold at `F`-almost all `w`, with the jumps
`J τ` at all `τ` at once. -/
lemma New.GaloisRep.exists_rep_span_diagonal {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E]
    [EmbeddedNumberField E] (F : Filter (FinPlace E)) (J : (E →+* ℂ) → Multiset ℤ)
    (P : FinPlace E → (PadicAlgCl ℓ)[X])
    (h_each : ∀ τ : E →+* ℂ, ∃ ρ : PadicRep Gal(Ω/E) ℓ,
      Continuous ρ.rep ∧
      ∀ᶠ w in F, IsSphericalAbove ρ.rep OccursIn (Set.indicator {τ} J) w (P w)) :
    ∃ (b : ℕ) (r : GalRep ℓ E (Fin b)),
      Continuous r ∧
      -- (a)
      (∀ v : Fin b → PadicAlgCl ℓ,
        diagonal v ∈ span (PadicAlgCl ℓ) (Set.range fun g : Gal(Ω/E) ↦ (r g).val)) ∧
      -- (b)
      ∀ᶠ w in F, IsSphericalAbove r OccursIn J w (P w) := by
  classical
  -- Let `σ` be semisimple with the trace of the sum of the `ρ τ`; the clauses pass to `σ` by
  -- `local_clauses_of_trace_limit`. Take for `r` the sum of the distinct irreducible constituents
  -- of `σ`, each once: a retract of `σ`, in which all the jumps of `σ` still occur.
  choose ρ ρ_cont hρ using h_each
  obtain ⟨σ, σ_cont, σ_ss, σ_trace⟩ := exists_continuous_isTraceNondeg_trace_eq_sum ρ ρ_cont
  -- By Wedderburn, `σ = f ∘ s`, where the image of `s` spans a product of matrix algebras and `f`
  -- kills no block unit `piMatrixUnit i`.
  obtain ⟨b, d, d_ne_zero, s, f, f_ne, s_span, hf : ∀ g : Gal(Ω/E), f (s g) = (σ g).val⟩ :=
    exists_wedderburn _ (MonoidHom.id Gal(Ω/E)) σ_ss.hasSemiprimeSpan ⟨by simp⟩
  -- `f'` is the block diagonal embedding of the product.
  let f' : PiMatrix (PadicAlgCl ℓ) d →ₐ[PadicAlgCl ℓ]
      Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) (PadicAlgCl ℓ) :=
    (reindexAlgEquiv _ (PadicAlgCl ℓ) (finSigmaFinEquiv (n := d))).toAlgHom.comp blockDiagonalAlgHom
  have f'_trace (i : Fin b) : trace (f' (piMatrixUnit i)) = 1 := by
    simp +contextual [f', -coe_reindexAlgEquiv, Fintype.sum_eq_single i, trace_blockDiagonal']
  -- Each factor occurs in `f` and occurs once in `f'`, so `f'` is a retract of `f`.
  obtain ⟨incl, proj, h_proj_incl, h_incl⟩ :=
    exists_retract_of_trace_map_piMatrixUnit_eq_one f f' f_ne f'_trace
  let r : GalRep ℓ E (Fin (∑ i, d i)) := .toHomUnits (.comp f' s)
  have intertwine (g : Gal(Ω/E)) : (σ g).val * incl = incl * (r g).val :=
    (congrArg (· * incl) (hf g).symm).trans (h_incl (s g))
  refine ⟨_, r, .of_coeHom_comp ?_, diagonal_mem_span_range_blockDiagonal s s_span, ?_⟩
  · -- `r g = proj * σ g * incl`
    refine .congr (f := fun g ↦ proj * ((σ g).val * incl)) (by fun_prop) fun g ↦ ?_
    simp [intertwine, ← proj.mul_assoc, h_proj_incl]
  -- Fix `w` where the clauses hold for every `ρ τ`, and a place `A` over `w`.
  filter_upwards [eventually_all.mpr hρ] with w h_spherical A hA
  -- The clauses for each `ρ τ` at `A`.
  have hρ_at (τ : E →+* ℂ) :
      IsGoodAt (ρ τ).rep A ∧
      JumpsRelAt (ρ τ).rep A OccursIn (Set.indicator {τ} J) ∧
      ∀ s : Gal(Ω/E), IsFrob A w.q s⁻¹ → PolyKillsAt (ρ τ).rep A s (P w) :=
    h_spherical τ hA
  choose hρ_good hρ_jumps hρ_poly using hρ_at
  -- The clauses for `σ`, by `local_clauses_of_trace_limit` for a family with one member: an element
  -- of `J τ` is a jump of `ρ τ`, so the sum of the multiplicities is not `0`.
  have σ_limit : IsTraceLimit σ A (pure ()) 1 fun _ ↦ ρ :=
    { continuous_limit := σ_cont
      isTraceNondeg := σ_ss
      continuous_approx := fun _ ↦ ρ_cont
      isGoodAt_approx := fun _ τ ↦ hρ_good τ
      finite_or_hasJumpsAt := .inl inferInstance
      tendstoUniformly_trace := by simp [σ_trace, tendstoUniformly_iff] }
  obtain ⟨σ_good, (σ_jump : JumpsRelAt σ A OccursIn J), σ_poly⟩ :=
    local_clauses_of_trace_limit σ_limit (R := OccursIn) (J := J) (fun _ τ ↦ hρ_jumps τ)
    fun τ u x n h_occ h_tendsto hu_count hn_zero ↦ by
      have h_count_ne : (Set.indicator {τ} J τ).count u ≠ 0 := by simpa using hu_count
      -- the limit `n = 0` is the sum of the natural numbers `x () τ'`, so each of them is `0`
      have hx_zero : x () τ = 0 := by simp_all [Tendsto, ← Nat.cast_sum]
      exact h_occ () τ h_count_ne hx_zero
  -- Finite type and killing polynomials pass to the retract `r`.
  obtain ⟨(r_finite : IsFiniteTypeAt σ A → IsFiniteTypeAt r A), -, r_poly⟩ :=
    local_clauses_of_retract (A := A) (c := 1) (i := 1) (φ := .id _) (hi := by simp) (hφ := by simp)
      (hφ_open := .id) (hS := univ_mem) (h_comm := fun g _ ↦ intertwine g) (hP := h_proj_incl)
  replace r_poly (s : Gal(Ω/E)) (Q : (PadicAlgCl ℓ)[X]) :
      PolyKillsAt σ A s Q → PolyKillsAt r A s Q :=
    r_poly s ⟨⟩
  refine ⟨?_, ?_, fun s hs ↦ ?_⟩
  · obtain ⟨σ_finite, σ_inertia⟩ := (isGoodAt_iff ..).mp σ_good
    exact (isGoodAt_iff ..).mpr ⟨r_finite σ_finite, fun s hs ↦ r_poly s _ (σ_inertia s hs)⟩
  · -- A jump of `σ` is a jump of its retract `r`.
    intro L γ g hg u hu
    exact mt (jump_eq_zero_of_jump_eq_zero_of_trace_eq_one f f' hf f'_trace) (σ_jump hg u hu)
  · refine r_poly s _ (σ_poly .refl (fun _ τ ↦ ⟨.refl, hρ_poly τ s hs⟩) ?_)
    simp [σ_trace, Finset.mul_sum, tendstoUniformly_iff]

end MultiplicityFreeSum

/-! ## The Hodge–Tate cocharacter and the Zariski closure of the image -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.IntegralModel.UniversalFamily
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.ThetaFamily end GRHReadable.New.ThetaFamily
namespace GRHReadable.New.ThetaObject end GRHReadable.New.ThetaObject
namespace GRHReadable.New.ThetaObject.TorusModel end GRHReadable.New.ThetaObject.TorusModel
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.ValuativeArc end GRHReadable.New.ValuativeArc
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.ModuliPoint end GRHReadable.New.Variety.ModuliPoint
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The universal family: models along arcs, rigid fibres and points of linear data

This file studies the universal abelian scheme 𝒜 → S of PEL data D and describes its complex points
by linear algebra. Over an arc `O` (`New.ValuativeArc`, a valuation ring with fraction field `ℂ`), a
description of the generic fibre as a complex torus (`New.ThetaObject.TorusModel`) is also a
description of the object over `O`. The geometric fibres of such a modelled object are rigid
(`New.ThetaObject.HasSpanningCoords`): on each of their pull-backs to a noetherian local ring `B`,
global functions come from the base (`New.HasConstFunctions`), and the coordinates span the sections
of the line bundle `N` of the object over `B`. A linear datum a = (x, ℓ, P)
(`New.Variety.ModuliPoint`) consists of an adelic frame x, a reflection ℓ of ℂⁿ (1 on a line, −1 on
a complement), and vectors P_i.

## Main definitions and results

* `New.Variety.UniversalFamily`: the universal object, with the standing hypotheses.
* `New.ThetaFamily.IsPointOf`, `New.Variety.UniversalFamily.datumPoint`: the point of a fibre power
  of 𝒜 given by a fibre modelled on a, its non-zero 𝔪-torsion points and the images of the P_i.
* `New.ThetaFamily.IsPointOf.eq_iff`, `New.Variety.UniversalFamily.datumPoint_eq_iff`: two such
  points are equal exactly when the data are isomorphic (`New.Variety.ModuliPoint.IsLevelIso`) at
  level K(𝔑) ∩ K(𝔪), where K is the principal level `New.Variety.levelGU` and 𝔑 the level of D. Here
  a ≅ b via z in GL_n(E) means: b.x⁻¹ z a.x lies in the level group, z conjugates a's reflection to
  b's, and z P_i − b.P_i lies in the lattice of b.x.
* `New.Variety.UniversalFamily.GraphClosure`: the closure of the graph of finitely many translations
  a ↦ a·(g_j, 1).
* `New.Variety.UniversalFamily.smooth_and_isDenseFamily_and_exists_comp_eq_act`: at level 1 the
  fibre power is smooth over R, and the points of linear data are dense in it.

Notions from other files:
* `New.ThetaObject`: an object of the family X over a scheme T: a morphism from T to the base of X;
  `x.IsPullbackAlong f y` means x = f ≫ y, the pull-back of y along f.
* `New.Variety.ModuliPoint.act`: a·(g, α) = (x g, ℓ, α_i P_i) for a = (x, ℓ, P), an adelic
  similitude g and integers α_i of E.
* `New.ThetaObject.TorusModel.π`: for a model m, the map from (E ⊗ ℝ)ⁿ to the sections of the
  object; `m.fullStructure.torsionPoint` labels the torsion sections by `New.AdelicTorsion`.
* `New.Variety.NonzeroTorsion`: for a non-zero element 𝔪 of O_E, the set of non-zero elements of
  (𝔸_f / Ô)ⁿ ≅ (E / O_E)ⁿ killed by 𝔪.

## Relation to the literature

Known result: the sections of an ample line bundle on an abelian variety are spanned by theta
functions. Here it is stated for the coordinates of an object with a torus model, on the pull-backs
of its geometric fibres to noetherian local rings (`hasSpanningCoords_of_specMap_comp_eq`). Spanning
of the sections is proved by reduction from the complex numbers rather than by Riemann–Roch, and the
only consequence drawn is that a map of such objects respecting the pairing and the level points
lies over the family, which gives the criterion for equal points (`IsPointOf.eq_iff`). Source: D.
Mumford, On the equations defining abelian varieties I, Invent. Math. 1 (1966), §§1–2; S. W. Shin,
Abelian varieties and Weil representations, Algebra Number Theory 6 (2012), Prop. 2.12 (over a
base); M. Bolognesi, A. Massarenti, Comment. Math. Helv. 91 (2016), Lemma 4.1 (odd type).

See also `Lib.Shimura.ArcExtension` and `Lib.Shimura.IntegralModel.TowerExistence`.
-/

noncomputable section

/-! ## Models of the generic fibre as models along the arc -/

/-!
## Rigidity of the geometric fibres of a modelled object

The idea: Serre's theorem `New.Variety.eventually_span_coordSection` gives the sections of
`[c]^* N ≅ N ^ (c ^ 2)` for large `c`, and the trace over the `c`-torsion brings them down to `N`.
-/

/-! ## The universal family, its fibre powers and points of linear data -/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.NumberField _root_.GRHReadable.New.Variety _root_.GRHReadable.New.ThetaFamily _root_.Submodule _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.CategoryTheory.Over _root_.Fintype _root_.nonZeroDivisors _root_.GRHReadable.New.ThetaObject.TorusModel _root_.GRHReadable.New.ValuativeArc _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.New.Variety.ModuliPoint _root_.GRHReadable.Function _root_.Function

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMBase E]

variable {D : PEL E} {R : Subalgebra (𝓞 E) E} {κ : Sort _} {ν : ℕ} [Finite κ]
  {T Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] {U : UniversalFamily D R} {𝔪 : (𝓞 E)⁰}
  {y : ThetaObject X T} {Q : κ → (𝟙_ (Over T) ⟶ y.groupScheme)} {a : ModuliPoint E D.Index ν}

/-! ### Fibre powers and the points of linear data -/

variable {t : Spec ⟨O⟩ ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
  {b : ModuliPoint E D.Index ν} {J : Sort _} [Finite J] {γ : J → (𝓞 E)⁰ × GUPlus E D.Index}
  {s : Spec (CommRingCat.of ℂ) ⟶ (X.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}
  {u : Spec (CommRingCat.of ℂ) ⟶ (U.family.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν)).left}

namespace Variety.UniversalFamily

/-! ### Closures of graphs, smoothness and density -/

/-- The closure `C.scheme` is projective over the base, as a closed subscheme of a product of fibre
powers. -/
instance instHasProjEmbeddingHomSchemeSchemeModuliPointIndex (C : U.GraphClosure γ ν) : HasProjEmbedding C.scheme.hom := .of_isClosedImmersion_pi C.incl

end Variety.UniversalFamily


end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.TraceFormula.MarkedDefiniteSums
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeFibrePower _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeTotal _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instTraceOne𝔸f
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

/-- Let `Γ` permute the blocks `π p` of a partition of `X`, and let `F` be a function on the orbits.
Suppose that at every point where `F` is not zero the stabiliser is trivial, and that the block of
such a point has finite intersection with the support of `F` and sum zero. Then the sum of `F` over
the orbits is zero. -/
lemma finsum_orbits_eq_zero_of_free_of_blocks {F : orbitRel.Quotient Γ X → ℂ} (π : X → Set X)
    (h_self : ∀ p : X, p ∈ π p) (h_equivariant : ∀ (z : Γ) {p q : X}, p ∈ π q → π (z • p) = z • π q)
    (h_free : ∀ s : X, F ⟦s⟧ ≠ 0 → stabilizer Γ s = ⊥)
    (h_finite : ∀ s : X, F ⟦s⟧ ≠ 0 → (π s ∩ {p : X | F ⟦p⟧ ≠ 0}).Finite)
    (h_sum : ∀ s : X, F ⟦s⟧ ≠ 0 → ∑ᶠ p ∈ π s, F ⟦p⟧ = 0) :
    ∑ᶠ c : orbitRel.Quotient Γ X, F c = 0 := by
  classical
  -- Group the classes `c` by the orbit of the block `π c.out` and show each group sums to zero.
  have h_block (p q : X) : p ∈ π q ↔ π p = π q :=
    ⟨fun h ↦ by simpa using h_equivariant 1 h, fun h ↦ by simpa only [← h] using h_self p⟩
  have h_smul (z : Γ) (p : X) : π (z • p) = z • π p := h_equivariant z (h_self p)
  obtain hF | hF := F.support.finite_or_infinite.symm
  · exact finsum_of_infinite_support hF
  rw [finsum_eq_sum F hF]
  refine Finset.sum_cancels_of_partition_cancels
    ((orbitRel Γ (Set X)).comap fun c ↦ π c.out) fun c hc ↦ ?_
  have hc_ne : F ⟦c.out⟧ ≠ 0 := by rwa [Quotient.out_eq, ← mem_support, ← hF.mem_toFinset]
  set T : Set X := π c.out ∩ {p : X | F ⟦p⟧ ≠ 0}
  -- The action is free on `T`, so all fibres of the map from `T` to the orbits have one size.
  have h_card (p : X) (hp : p ∈ T) : Nat.card {s ∈ T | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} =
      Nat.card (stabilizer Γ (π c.out)) := by
    obtain ⟨hp_mem : p ∈ π c.out, hp_ne : F ⟦p⟧ ≠ 0⟩ := hp
    have h_fibre : {s ∈ T | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} =
        {s ∈ π c.out | (⟦s⟧ : orbitRel.Quotient Γ X) = ⟦p⟧} :=
      Set.ext fun s ↦ and_congr_left fun hs ↦ and_iff_left (by rwa [mem_ofPred_eq, hs])
    rw [h_fibre, ← (h_block p c.out).1 hp_mem,
      card_block_inter_orbit h_block h_smul (h_free p hp_ne)]
  have h_sum_T : ∑ᶠ p ∈ T, F ⟦p⟧ = 0 :=
    (finsum_mem_inter_support (fun p ↦ F ⟦p⟧) (π c.out)).trans (h_sum c.out hc_ne)
  have h_sum_image : ∑ᶠ a ∈ Quotient.mk (orbitRel Γ X) '' T, F a = 0 :=
    finsum_image_eq_zero_of_fibers (h_finite c.out hc_ne) _ h_sum_T fun p hp ↦ by rw [h_card p hp]
  -- On the support of `F`, the image of `T` is the group of `c`.
  have h_image (a : orbitRel.Quotient Γ X) (ha : F a ≠ 0) :
      a ∈ Quotient.mk (orbitRel Γ X) '' T ↔ π a.out ∈ orbit Γ (π c.out) := by
    rw [← mem_image_block_iff h_block h_smul]
    exact ⟨fun h ↦ image_mono inter_subset_left h,
      fun ⟨p, hp, h⟩ ↦ ⟨p, ⟨hp, by rwa [mem_ofPred_eq, h]⟩, h⟩⟩
  rw [← h_sum_image]
  refine (finsum_cond_eq_sum_of_cond_iff F fun {a} ha ↦ ?_).symm
  rw [Finset.mem_filter, hF.mem_toFinset, mem_support, and_iff_right ha]
  exact h_image a ha

/-- The form of `finsum_orbits_eq_zero_of_free_of_blocks` with one hypothesis `h_cancel`: at a point
where `F` is not zero the stabiliser is trivial, and `F` has finite support and sum zero on the
block. -/
lemma finsum_orbits_eq_zero_of_blocks {F : orbitRel.Quotient Γ X → ℂ} (π : X → Set X)
    (h_self : ∀ p : X, p ∈ π p) (h_equivariant : ∀ (z : Γ) {p q : X}, p ∈ π q → π (z • p) = z • π q)
    (h_cancel : ∀ s : X, F ⟦s⟧ ≠ 0 → stabilizer Γ s = ⊥ ∧
      (π s ∩ {p : X | F ⟦p⟧ ≠ 0}).Finite ∧ ∑ᶠ p ∈ π s, F ⟦p⟧ = 0) :
    ∑ᶠ c : orbitRel.Quotient Γ X, F c = 0 :=
  finsum_orbits_eq_zero_of_free_of_blocks π h_self h_equivariant (fun s hs ↦ (h_cancel s hs).1)
    (fun s hs ↦ (h_cancel s hs).2.1) (fun s hs ↦ (h_cancel s hs).2.2)

end Orbits

/-! ### An idempotent that is a polynomial in the element, and its radical -/

/-! ### The blocks of triples -/

/-! ### The classes with reducible polynomial -/

section Reducible

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E}
  {f : heckeAlgebra n ℂ 𝔑} {w₀ : SplitFinPlace E} {ε : Prop} {u : E[X] → n → ℂ} {x : GL n (𝔸f E)}
  {y : GL n E} {μ : n}

/-- Let `𝔑` be neat (non-zero, with only trivial automorphisms of signed frames) and let `f` be a
regular Hecke function of level `𝔑` (its terms vanish unless the characteristic polynomial is
separable) with the cuspidal type `(J, χ)` at the split place `w₀` (`f` turns vectors fixed by the
level into `χ`-eigenvectors of `J`, and `χ` is non-trivial on `J` in each proper unipotent
radical). If the weight `u` vanishes on irreducible polynomials, so that only classes with reducible
characteristic polynomial contribute, then `countTerm ε f u` (the value of `f` times `u`, at classes
with the sign condition of `ε`) has sum zero over all classes, for the marked count (`ε` true) and
for the definite count (`ε` false). -/
lemma finsum_countTerm_eq_zero_of_reducible (hN : IsNeat n 𝔑) (h_regular : IsRegularHecke f)
    {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ} (hχ : IsCuspidalType J χ)
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ)
    (hu : ∀ P : E[X], Irreducible P → u P = 0) (ε : Prop) :
    ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), countTerm ε f u c = 0 := by
  classical
  have hK : levelGU n 𝔑 ≤ GU E n := inf_le_left
  refine finsum_orbits_eq_zero_of_blocks (blockOf w₀) (mem_blockOf_self w₀) (blockOf_smul w₀ hK)
    fun s hs ↦ ?_
  obtain ⟨x, y, μ, rfl⟩ : ∃ x y μ, markedTriple (levelGU n 𝔑) x y μ = s :=
    ⟨_, _, _, markedTriple_out s⟩
  obtain ⟨h_sign, hf_ne, hu_ne⟩ : IsSignedFrame x (eigenReflection ε y μ) ∧
      heckeCosetFn f (invAutInFrame y x) ≠ 0 ∧ u y.val.charpoly μ ≠ 0 := by
    rwa [markedTriple, countTerm_mk, ite_ne_right_iff, mul_ne_zero_iff] at hs
  -- The characteristic polynomial of `g = localAut w₀ y x` is that of `y`: separable as `f` is
  -- regular, and not irreducible as the weight `u` is not zero at it. So the idempotent of `g` is
  -- not `0` or `1`, and `χ` is not trivial on the radical of `g`.
  have h_sep : (localAut w₀ y x).val.charpoly.Separable := by
    simpa only [charpoly_localAut] using (h_regular hf_ne).map
  have h_red : ¬Irreducible (localAut w₀ y x).val.charpoly := fun h ↦ by
    rw [charpoly_localAut] at h
    exact hu_ne (congrFun (hu _ ((charpoly_monic y.val).irreducible_of_irreducible_map _ _ h)) μ)
  have : Nonempty n := ⟨μ⟩
  obtain ⟨j, hj, hχj⟩ := hχ.exists_mem_range_splittingRadical h_sep h_red
  rw [blockOf_markedTriple w₀ hK]
  exact ⟨stabilizer_markedTriple hN h_sign, finite_tripleBlock_inter_support hN.1 h_sign,
    finsum_tripleBlock_eq_zero hJ h_sign (heckeAlgebra.mem_GUPlus_of_ne_zero hf_ne).1 hj hχj⟩

end Reducible

/-! ### The classes with irreducible polynomial -/

/-! ### The comparison -/

section Comparison

variable {E n : Type} [Field E] [CMBase E] [Fintype n] [DecidableEq n] {𝔑 : 𝓞 E}

/-- The marked and the definite orbit sums agree. Assume that `𝔑` is neat and the rank is odd; that
`f` is a regular Hecke function of level `levelGU n 𝔑`; that in every representation `f` sends
vectors of that level to `χ`-eigenvectors of `J`, acting through `conjAtSplit` at the split place
`w₀`, where `(J, χ)` is a cuspidal type (`χ` is non-trivial on `J` within each proper unipotent
radical); and that with weight `1` finitely many classes have a non-zero marked term and finitely
many a non-zero definite term. Then for every weight `w` the sums over all classes of the marked and
of the definite terms are equal. -/
lemma finsum_markedTerm_eq_finsum_definiteTerm (hN : IsNeat n 𝔑) (hn : Odd (Fintype.card n))
    {f : heckeAlgebra n ℂ 𝔑} (h_regular : IsRegularHecke f) {w₀ : SplitFinPlace E}
    {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ} (hχ : IsCuspidalType J χ)
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ) (w : E[X] → n → ℂ)
    (h_marked : (markedTerm f 1).support.Finite)
    (h_definite : (definiteTerm f 1).support.Finite) :
    ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), markedTerm f w c =
      ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), definiteTerm f w c := by
  classical
  -- Split `w` into the part `u` on the polynomials that are not irreducible, for which both sums
  -- vanish, and the rest `w - u`, for which a change of signs matches the classes.
  let u (P : E[X]) : n → ℂ := if Irreducible P then 0 else w P
  have h_split (ε : Prop) (h_finite : (countTerm ε f 1).support.Finite) :
      ∑ᶠ c, countTerm ε f w c = ∑ᶠ c, countTerm ε f (w - u) c := by
    have h_red : ∑ᶠ c, countTerm ε f u c = 0 :=
      finsum_countTerm_eq_zero_of_reducible hN h_regular hχ hJ (fun P hP ↦ ite_eq_left hP) ε
    rw [finsum_countTerm_eq_sum u h_finite] at h_red
    simp only [finsum_countTerm_eq_sum _ h_finite, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
      h_red, sub_zero]
  calc ∑ᶠ c, markedTerm f w c = ∑ᶠ c, markedTerm f (w - u) c := h_split True h_marked
    _ = ∑ᶠ c, definiteTerm f (w - u) c :=
      finsum_markedTerm_eq_of_irreducible hn f fun P hP ↦ sub_eq_zero.2 (ite_eq_right hP).symm
    _ = ∑ᶠ c, definiteTerm f w c := (h_split False h_definite).symm

/-- The sums of `countTerm ε f w` over all classes agree for `ε = True` (the marked count) and
`ε = False` (the definite count): the level `𝔑` is neat, the rank is odd, `f` is a regular Hecke
function (its terms vanish unless the characteristic polynomial is separable) of cuspidal type
`(J, χ)` at the split place `w₀`, and with weight `1` finitely many classes have a non-zero term.

Known result: the comparison of orbit sums in the simple trace formula on a definite group. -/
lemma finsum_countTerm_marked_eq_definite (hN : IsNeat n 𝔑) (hn : Odd (Fintype.card n))
    {f : heckeAlgebra n ℂ 𝔑} (h_regular : IsRegularHecke f) {w₀ : SplitFinPlace E}
    {J : Subgroup (GL n (LocField w₀.1))} {χ : J →* ℂ} (hχ : IsCuspidalType J χ)
    (hJ : f.val ∈ fixedToEigen (levelGU n 𝔑) (conjAtSplit w₀) J χ) (w : E[X] → n → ℂ)
    (h_finite : ∀ ε : Prop, (countTerm ε f 1).support.Finite) :
    ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), countTerm True f w c =
      ∑ᶠ c : orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n), countTerm False f w c :=
  finsum_markedTerm_eq_finsum_definiteTerm hN hn h_regular hχ hJ w (h_finite True) (h_finite False)

end Comparison

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Transfer.WeightOccurs
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeFibrePower _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeTotal _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Variety.AnalyticFamily.ballPoint _root_.GRHReadable.New.Variety.ballPeriod _root_.GRHReadable.New.Variety.placeTorsionMap_comp _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coefficient systems from weights and the degrees where Hecke eigensystems occur

A weight `κ` gives a coefficient system on `GL_a(E)`. Its Hecke eigensystems occur in the degrees
given by the jumps of `κ`, in the sense of `New.Variety.OccursInWeight`: the local terms of the
Lefschetz side do not all cancel.

`Φ v` is the embedding that the CM type chooses at `v`, and `v₀` is the base infinite place fixed by
`New.CMBase E`.

* `New.Variety.occursInWeight_of_isTestEigenform`: the Hecke eigenvalues of a test eigenform occur,
  if the character of the coefficients is given by a Schur polynomial and powers of the determinant.
* `New.Variety.exists_isCoefficientSystem`: the coefficient system attached to a weight, and the
  occurrence of the eigensystems of its test vectors.

Notions from other files:
* `New.Weight`: For `κ : Weight E` and an infinite place `v` of `E`, `κ.1 v h` is the number of
  columns of height `h` of a Young diagram, and `κ.2 v` is an integer exponent of the determinant.
* `New.Variety.entryConj`: The endomorphism of the unitary group {g : gᴴg = 1} of matrices over R
  indexed by `n` that applies the involution of R to each entry.
* `New.jumps`: The multiset {j − 1 − λ_j} if σ is in the CM type, else {λ_j + a − j}, 1 ≤ j ≤ a,
  with λ the highest weight of κ at σ.
* `New.Space.weightRep`: The representation of the rational unitary group on coordinate vectors of
  weight `(κ.1, κ.2)`, through its components at the infinite places and `New.conjWeylRep`.

## Relation to the literature

Known result: Transfer of eigensystems between unitary inner forms differing at a real place. Only
the occurrence is proved here, namely that the Hecke eigensystem of a definite form occurs, in each
Hodge weight, on the variety for signature (1, n-1), with n odd and a cuspidal type at one split
place. It is proved by comparing two finite counts, without stabilisation. Source: Harris and
Labesse, Conditional base change for unitary groups, Asian J. Math. 8 (2004), Thm 2.1.2; Labesse,
Changement de base CM et séries discrètes (2011), Thm 5.4; count as in Goresky and MacPherson, The
topological trace formula (2003), and Shimura, On the trace formula for Hecke operators, Acta Math.
132 (1974).
-/

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.IsAlgClosed _root_.LinearMap _root_.Submodule _root_.GRHReadable.New.QuadField _root_.Fin _root_.Matrix.Fin

/-- Comparison of trace formulas, for `a` odd and `𝔑` neat. Let the trace of `ξ y⁻¹` at regular `y`
be the product of the values of `q σ` at the eigenvalues of `σ y` (`q` as in
`sum_basis_comp_mul_prod_rootCoeffEval_eq`), and let `f` be regular of cuspidal type `χ` at `w₀`. If
`f` is null (`New.Variety.IsNullHecke`) in the weight `l j + m (a - 1 + a (n - 1))`, `n` the number
of infinite places of `E`, then `f` has trace zero on the definite forms with coefficients in
`ξ`. -/
lemma New.Variety.trace_definiteForms_rep_eq_zero_of_isNullHecke {E : Type} [Field E] [CMBase E]
    {a : ℕ} [NeZero a] (ha : Odd a) {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    {ξ : Representation ℂ (GL (Fin a) E) W} {q : (E →+* ℂ) → MvPolynomial (Fin a) ℤ}
    {l : Fin a → ℕ} {m : ℕ}
    (h_char : ∀ y : GL (Fin a) E, y.val.charpoly.Separable →
      (ξ y⁻¹).trace ℂ W = ∏ σ : E →+* ℂ, rootCoeffEval (y.val.charpoly.map σ).roots (q σ))
    (hq : q (Φ v₀) = genericSchur l) (hq_conj : q (star (Φ v₀)) = (-MvPolynomial.X 0) ^ m)
    (hq_other : ∀ v : InfinitePlace E, v ≠ v₀ → q (Φ v) = (-MvPolynomial.X 0) ^ m)
    {𝔑 : 𝓞 E} (hN : IsNeat (Fin a) 𝔑)
    {f : heckeAlgebra (Fin a) ℂ 𝔑} (h_reg : IsRegularHecke f) {w₀ : SplitFinPlace E}
    {J : Subgroup (GL (Fin a) (LocField w₀.val))} {χ : J →* ℂ} (hχ : IsCuspidalType J χ)
    (h_type : f.val ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w₀) J χ) {j : Fin a}
    (h_null : IsNullHecke (∑ σ : E →+* ℂ, (q σ).totalDegree + 1)
      (m * (a - 1 + a * (Core.numInfPlaces E - 1)) + l j) f) :
    (definiteForms.rep 𝔑 ξ f).trace ℂ (definiteForms 𝔑 ξ) = 0 := by
  classical
  -- The definite trace formula writes the trace as an orbit sum weighted by the `X ^ d`
  -- coefficients of the local terms, divided by `mult`. By `finsum_countTerm_marked_eq_definite`
  -- this equals the marked orbit sum, which `h_null` kills.
  set d : ℕ := m * (a - 1 + a * (Core.numInfPlaces E - 1)) + l j
  have h_fin : (countTerm True f 1).support.Finite := (h_null h_reg 1).left
  have h_sum (α : Fin (∑ σ, (q σ).totalDegree + 1) → 𝓞 E) :
      ∑ᶠ c, countTerm True f (fun P μ ↦ (localTerm (2 * α) P μ).coeff d) c = 0 :=
    (h_null h_reg α).right
  -- `X ^ d` occurs `mult` times in the sum of powers of `X` in
  -- `sum_basis_comp_mul_prod_rootCoeffEval_eq`.
  let mult : ℕ := #{k | l j = l k}
  have h_mult : (mult : ℂ) ≠ 0 := by simp [mult]
  let lagrange (P : E[X]) (k : Fin a) : ℂ[X] :=
    (Lagrange.basis univ (numberedRoots (Φ v₀) P) k).comp (X * C (numberedRoots (Φ v₀) P k))
  let w (P : E[X]) (k : Fin a) : ℂ :=
    (lagrange P k * ∏ σ, rootCoeffEval (lieRoots P (numberedRoots (Φ v₀) P k) σ) (q σ)).coeff d /
      mult
  have h_weight (y : GL (Fin a) E) (hy : y.val.charpoly.Separable) :
      (ξ y⁻¹).trace ℂ W = ∑ k, w y.val.charpoly k := by
    rw [← sum_div, ← finsetSum_coeff, sum_basis_comp_mul_prod_rootCoeffEval_eq ha hq hq_conj
      hq_other hy, ← h_char y hy,
      eq_div_iff h_mult]
    simp [d, mult]
  have h_both : ∀ ε : Prop, (countTerm ε f 1).support.Finite :=
    Prop.forall_iff.mpr ⟨finite_support_countTerm_definite hN f 1, h_fin⟩
  have h_trace : (definiteForms.rep 𝔑 ξ f).trace ℂ (definiteForms 𝔑 ξ) =
      ∑ᶠ c, countTerm True f w c := by
    calc _ = ∑ᶠ c, countTerm False f w c :=
          trace_definiteForms_eq_finsum_countTerm ξ hN h_reg h_weight
      _ = _ :=
          (finsum_countTerm_marked_eq_definite hN (by simpa using ha) h_reg hχ h_type w h_both).symm
  rw [h_trace]
  -- Both sums run over the finite set `h_fin.toFinset`, and the constant `mult` cancels.
  simp_rw [finsum_countTerm_eq_sum _ h_fin, ← sum_coe_sort h_fin.toFinset, w, mul_div_assoc',
    ← sum_div, div_eq_zero_iff, h_mult, or_false] at h_sum ⊢
  -- A class `c` has a characteristic polynomial `P c` and a marked root, numbered `μ c`. Now
  -- `h_sum` says that the linear form `L` (multiply by the Lagrange factor, take the `X ^ d`
  -- coefficient, sum over classes) kills the products `∏ (1 - σ (2 α) t)`, `t` in `lieRoots`, for
  -- all `α`; by `map_prod_rootCoeffEval_eq_zero` it then kills the products of the `q σ`.
  -- `c.val.out` is a triple (frame, element `y`, marked index), as in `countTerm`
  let P (c : h_fin.toFinset) : E[X] := c.val.out.snd.fst.val.charpoly
  let μ (c : h_fin.toFinset) : Fin a := c.val.out.snd.snd
  let L : (h_fin.toFinset → ℂ[X]) →ₗ[ℂ] ℂ :=
    dotProductBilin ℂ ℂ (fun c : h_fin.toFinset ↦ countTerm True f 1 c) ∘ₗ
      (lcoeff ℂ d).compLeft h_fin.toFinset ∘ₗ mulLeft ℂ fun c ↦ lagrange (P c) (μ c)
  have h_card (c : h_fin.toFinset) (σ : E →+* ℂ) :
      (lieRoots (P c) (numberedRoots (Φ v₀) (P c) (μ c)) σ).card = a := by
    simp [P, lieRoots, card_roots_eq_natDegree]
  have h_degree (σ : E →+* ℂ) :
      (q σ).totalDegree ≤ Fintype.card (Fin (∑ τ, (q τ).totalDegree + 1)) := by
    simp [sum_eq_add_sum_subtype_ne _ σ, add_assoc]
  change L (fun c ↦ ∏ σ, rootCoeffEval
    (lieRoots (P c) (numberedRoots (Φ v₀) (P c) (μ c)) σ) (q σ)) = 0
  exact map_prod_rootCoeffEval_eq_zero h_degree algebraicIndependent_embedding_two_mul h_card L
    h_sum

/-- Let `a` be odd and `𝔑` neat. Suppose the trace of `ξ y⁻¹` at regular `y` is the product over `σ`
of the values of `q σ` at the eigenvalues of `σ y`, where `q` is the Schur polynomial of `l` at
`Φ v₀` and `(-X 0) ^ m` at the other `Φ v` and at the conjugate of `Φ v₀`. Let `θ` be the Hecke
eigenvalues at the safe places of a test eigenform of level `𝔑` with coefficients in `ξ`. Then `θ`
occurs (`New.Variety.OccursInWeight`, with parameter `∑ σ, deg (q σ) + 1`) in the weight
`l j + m (a - 1 + a (n - 1))` for every `j`, where `n` is the number of infinite places of `E`:
every combination `p` of `tauHecke` words with `p θ = 1` has a Hecke multiple `b p` that is not null
in that weight. -/
lemma New.Variety.occursInWeight_of_isTestEigenform {E : Type} [Field E] [CMBase E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] [NeZero a] (ha : Odd a) {W : Type} [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ W] {ξ : Representation ℂ (GL (Fin a) E) W}
    {q : (E →+* ℂ) → MvPolynomial (Fin a) ℤ} {l : Fin a → ℕ} {m : ℕ}
    (h_char : ∀ y : GL (Fin a) E, y.val.charpoly.Separable →
      (ξ y⁻¹).trace ℂ W = ∏ σ : E →+* ℂ, rootCoeffEval (y.val.charpoly.map σ).roots (q σ))
    (hq : q (Φ v₀) = genericSchur l) (hq_conj : q (star (Φ v₀)) = (-MvPolynomial.X 0) ^ m)
    (hq_other : ∀ v : InfinitePlace E, v ≠ v₀ → q (Φ v) = (-MvPolynomial.X 0) ^ m)
    {𝔑 : 𝓞 E} (hN : IsNeat (Fin a) 𝔑)
    {φ : GL (Fin a) (𝔸f E) → W} {θ : SafePlace 𝔑 → ℕ → ℂ} (h_form : IsTestEigenform 𝔑 ξ φ θ)
    (j : Fin a) :
    OccursInWeight a (∑ σ : E →+* ℂ, (q σ).totalDegree + 1) θ
      (m * (a - 1 + a * (Core.numInfPlaces E - 1)) + l j) := by
  -- Suppose all `b * p` are null in this weight, where the polynomial `p` in the Hecke operators
  -- fixes `φ`. For the test function `b` all positive powers of `b * p` then have trace zero, so
  -- `b * p` acts nilpotently on forms; but none of its powers kills `φ`.
  have hφ : φ ∈ definiteForms 𝔑 ξ := h_form.mem_definiteForms
  obtain ⟨w₀, w₁, J, χ, h_test⟩ := h_form.exists_isTestVector
  -- `p` is the combination `∑ c L • L` of words `L ∈ s` in the Hecke operators, with
  -- `∑ c L * θ(L) = 1` (`hc`); `h_null` says that every `b * p` is null in this weight
  intro s c hc h_null
  set p : heckeAlgebra (Fin a) ℂ 𝔑 := ∑ L ∈ s, c L • (L.map tauHecke).prod with hp
  -- `coe_list_prod` is left out of the two `simp` calls: it would rewrite the coerced products to
  -- `List.map (Subtype.val ∘ tauHecke)`, which the lemmas on words no longer match
  have h_supp : p.val ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w₁).ker).carrier := by
    simp [hp, prod_map_tauHecke_mem_spanOn h_test.mem_snd, sum_mem, smul_mem,
      -SubmonoidClass.coe_list_prod]
  have h_fix : (rightRegular ℂ (GL (Fin a) (𝔸f E)) W).asAlgebraHom p.val φ = φ := by
    simp [hp, asAlgebraHom_prod_map_tauHecke_apply h_form.heckeSum_apply, hc, smul_smul,
      ← Finset.sum_smul, -SubmonoidClass.coe_list_prod]
  -- No power of `b * p` kills `φ`; the positive ones are regular and of type `χ` at `w₀`.
  obtain ⟨b, hb⟩ : ∃ b : heckeAlgebra (Fin a) ℂ 𝔑, ∀ m : ℕ,
      (rightRegular ℂ (GL (Fin a) (𝔸f E)) W).asAlgebraHom ((b * p) ^ m).val φ ≠ 0 ∧
        IsRegularHecke ((b * p) ^ (m + 1)) ∧
        ((b * p) ^ (m + 1)).val ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w₀) J χ :=
    exists_test_function (Submodule.mem_inf.mp hφ).right h_test h_supp h_fix
  have h_finite_forms : Module.Finite ℂ (definiteForms 𝔑 ξ) := finite_definiteForms ξ hN
  have h_nilpotent : IsNilpotent (definiteForms.rep 𝔑 ξ (b * p)) := by
    refine isNilpotent_of_trace_pow_succ_eq_zero fun k ↦ ?_
    obtain ⟨-, h_reg, h_type⟩ := hb k
    rw [← map_pow]
    refine trace_definiteForms_rep_eq_zero_of_isNullHecke ha h_char hq hq_conj hq_other hN h_reg
      h_test.isCuspidalType h_type
      (j := j) ?_
    rw [pow_succ, ← mul_assoc]
    exact h_null _
  obtain ⟨k, hk⟩ := h_nilpotent
  have h_kill : definiteForms.rep 𝔑 ξ ((b * p) ^ k) ⟨φ, hφ⟩ = 0 := by
    rw [map_pow, hk, LinearMap.zero_apply]
  exact (hb k).left (congrArg Subtype.val h_kill)
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SeedRepresentation
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-- One representation from one for each embedding. Let `P w` be monic of degree `a` along the
filter `mostFrobenii E` (each nonempty open set of the Galois group has a nonempty open part whose
Frobenii have the property at almost all places).
Let the `a` jumps of `κ` at `ε` be free integers `e i` (`HasNoSmallRelations`), with
the place of `ε` in `F`. Suppose that for each embedding `τ₀` some continuous `ρ`, eventually along
those places and `F`, satisfies `IsSphericalAbove` with `OccursIn`: it is good above `w`, the jumps
of `κ` at `τ₀` occur in `ρ`, and `P w` kills its geometric Frobenii. Then one continuous `r` of rank
`a` has characteristic polynomial `P w` along `mostFrobenii E` and, eventually along `F`, exactly
the jumps of `κ`. -/
lemma New.GaloisRep.exists_galRep_charpoly_eq_of_forall_embedding {ℓ : ℕ} {E : Type} {a : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [NeZero a] (κ : Weight E)
    {P : FinPlace E → Polynomial (PadicAlgCl ℓ)}
    (h_monic : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      ↑ℓ ∉ y.place.asIdeal ∧ (P y.place).IsMonicOfDegree a)
    {ε : Ω →+* PadicAlgCl ℓ} {e : Fin a → ℤ} (he_free : HasNoSmallRelations e)
    (he_jumps : ∀ i : Fin a, e i ∈ jumps κ a (RingHom.comp ιℓ.symm (ε.comp (algebraMap E Ω))))
    {F : Filter (FinPlace E)} (hF : pure (placeOfEmb (ε.comp (algebraMap E Ω))) ≤ F)
    (h_one : ∀ τ₀ : E →+* ℂ, ∃ ρ : PadicRep Gal(Ω/E) ℓ,
      Continuous ρ.rep ∧
      ∀ᶠ w : FinPlace E in (mostFrobenii E).map (fun y : FrobeniusDatum E ↦ y.place) ⊔ F,
        IsSphericalAbove ρ.rep OccursIn (Set.indicator {τ₀} (jumps κ a)) w (P w)) :
    ∃ r : GalRep ℓ E (Fin a),
      Continuous r ∧
      (∀ᶠ y : FrobeniusDatum E in mostFrobenii E, (r y.frob).val.charpoly = P y.place) ∧
      ∀ᶠ w : FinPlace E in F, IsSphericalAbove r Eq (jumps κ a) w (P w) := by
  obtain ⟨b, r, hr, h_diag, h_frob, h_F⟩ := exists_rep_span_diagonal _ (jumps κ a) P h_one
  -- At the place of `ε`, which `F` contains: `r` is good there and the jumps of `κ` occur.
  obtain ⟨h_good, h_jump, -⟩ := Filter.eventually_pure.mp (hF h_F) (isPlaceOver_placeOfEmb ε)
  have h_kill : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (P y.place).aeval (r y.frob).val = 0 ∧ (P y.place).IsMonicOfDegree a := by
    filter_upwards [h_frob, h_monic] with y h_sph ⟨hyℓ, hy⟩
    obtain ⟨-, -, h_kills⟩ := h_sph y.isPlaceOver
    exact ⟨(h_kills _ y.isFrob_inv).left (y.isPlaceOver.valuation_natCast_eq_one_iff.mpr hyℓ), hy⟩
  obtain ⟨h_card, h_charpoly⟩ := card_eq_and_eventually_charpoly_eq_of_hasNoSmallRelations κ r hr
    h_diag h_kill he_free he_jumps h_good h_jump
  obtain rfl : a = b := by simpa using h_card.symm
  refine ⟨r, hr, h_charpoly, Filter.Eventually.mono h_F fun w hw A hA ↦ ?_⟩
  obtain ⟨h_good', h_occ, h_poly⟩ := hw hA
  refine ⟨h_good', fun L γ g hγ u ↦ ?_, h_poly⟩
  -- The `a` distinct jumps of `κ` occur among the jumps of `r`, of which there are only `a`.
  obtain ⟨K, hK_card, hK⟩ := h_good'.right.isPotentiallyCrystalline.exists_hasJumps γ
  let σ : E →+* PadicAlgCl ℓ := .comp ↑g⁻¹ (L.e.comp (algebraMap E Ω))
  have h_le : jumps κ a (RingHom.comp ιℓ.symm σ) ≤ K :=
    (Multiset.le_iff_subset (κ.nodup_jumps ..)).mpr fun z ↦ by
      simpa [hK _, OccursIn] using h_occ hγ z
  have h_card_le : K.card ≤ (jumps κ a (RingHom.comp ιℓ.symm σ)).card := by simp [hK_card, jumps]
  rw [hK, Multiset.eq_of_le_of_card_le h_le h_card_le]
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.WeightCongruence
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.principalMinor_sign_ne_zero _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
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

/-- The values `ιℓ (f g i)` of an algebraic form `f` of weight `κ` all lie in one finite extension
`L` of `ℚ_[l]` inside its algebraic closure. -/
lemma exists_padic_field_of_form_values {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ}
    (hf : f ∈ (stdSpace E n).forms κ) :
    ∃ L : IntermediateField ℚ_[l] (PadicAlgCl l),
      Module.Finite ℚ_[l] L ∧ ∀ (g : Gf E n) (i : WeylIndex n κ.1), ιℓ (f g i) ∈ L := by
  -- `L` is generated by the images of `E` and the values of `f` at representatives of the finitely
  -- many classes at the level `K`, which fixes `f`.
  obtain ⟨hf_open, hf_equiv⟩ := hf
  let K : Subgroup (Gf E n) := stdLevel E n ⊓ rightStabilizer f
  have hK_level : IsLevel K := ⟨inf_le_left, isOpen_stdLevel.inter hf_open⟩
  let L : IntermediateField ℚ_[l] (PadicAlgCl l) :=
    adjoin ℚ_[l]
      ((⋃ v, .range (weightEmbedding (E := E) ιℓ v)) ∪ ⋃ c : StdClasses K, .range (ιℓ ∘ f c.out))
  refine ⟨L, ?_, fun g i ↦ ?_⟩
  · unfold L
    rw [adjoin_union, adjoin_iUnion]
    -- Each image of `E`, and each finite set of algebraic elements, generates a finite extension
    -- (both are instances).
    have (S : Set (PadicAlgCl l)) [Finite S] : FiniteDimensional ℚ_[l] (adjoin ℚ_[l] S) :=
      finiteDimensional_adjoin fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    apply finiteDimensional_sup
  · have h_emb (v : NumberField.InfinitePlace E) (x : E) : weightEmbedding ιℓ v x ∈ L :=
      subset_adjoin _ _ (.inl (Set.mem_iUnion.mpr ⟨v, x, rfl⟩))
    have h_rep (c : StdClasses K) (j : WeylIndex n κ.1) : ιℓ (f c.out j) ∈ L :=
      subset_adjoin _ _ (.inr (Set.mem_iUnion.mpr ⟨c, j, rfl⟩))
    -- Write `g = γ c k`; `k` fixes `f` and `γ` acts by a matrix with entries in `ιℓ⁻¹ L`.
    obtain ⟨c, γ, k, rfl⟩ := exists_eq_map_mul_rep_mul stdEmbFin K (fun c ↦ c.out_eq) g
    obtain ⟨-, hk_stab⟩ := Subgroup.mem_inf.mp k.property
    rw [mem_rightStabilizer.mp hk_stab, hf_equiv, stdSpace_weightRep_apply]
    refine (L.toSubring.comap ιℓ.toRingHom).sum_mem fun j _ ↦
      mul_mem (weylRep_entry_mem _ ?_ ..) (h_rep c j)
    simpa [mem_intGL, ← map_inv] using fun v ↦ ⟨fun _ _ ↦ h_emb v _, fun _ _ ↦ h_emb v _⟩

end New

end EllAdicModel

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

/-- An embedding of `E` that induces the place `w` lies over an infinite place inducing `w` or its
conjugate. -/
lemma inducesPlacePair_mk (σ : E →+* ℂ) (h : inducedPrime σ = w) :
    InducesPlacePair w (InfinitePlace.mk σ) := by
  -- `σ` is the embedding of the CM type at its place, or the conjugate of that embedding.
  obtain hσ | hσ := Φ_mk_eq_or_star_eq σ
  · -- the place of `ιℓ ∘ Φ ∘ conj` is the conjugate of the place of `ιℓ ∘ σ`, which is `w`
    left
    show placeOfEmb (weightEmbedding ιℓ.toRingHom (InfinitePlace.mk σ)) = star w
    rw [weightEmbedding, placeOfEmb_comp_star, hσ, ← h]
  · -- `ιℓ ∘ Φ ∘ conj` is `ιℓ ∘ star Φ`, and `star Φ = σ` induces `w`
    right
    show placeOfEmb (weightEmbedding ιℓ.toRingHom (InfinitePlace.mk σ)) = w
    -- elaborator: `isConj_complexConj` is stated with `complexConj E`, which matches
    -- `starRingEnd E` only up to unfolding, hence `erw`
    erw [weightEmbedding, comp_assoc, ← isConj_complexConj]
    exact (congrArg inducedPrime hσ).trans h

/-- An element supported at `w` and its conjugate has component `1` over `τ`, unless `w` lies above
`l` and `τ` induces `w` or its conjugate. -/
lemma padicComponents_ofSplitPlace {τ : InfinitePlace E}
    (h_not_induces : ↑l ∈ w.asIdeal → ¬InducesPlacePair w τ) :
    padicComponents (ofSplitPlace hw g) τ = 1 := by
  -- The place `u` induced by `τ` contains `l`; so by hypothesis it is neither `w` nor `star w`.
  let u : FinPlace E := placeOfEmb (weightEmbedding ιℓ.toRingHom τ)
  have hl : ↑l ∈ u.asIdeal := natCast_mem_placeOfEmb _
  have h_not : ¬(u = star w ∨ u = w) := by
    intro h_ind
    -- `w` or its conjugate is `u`, so `w` contains `l` too
    have hl_w : ↑l ∈ w.asIdeal := by
      obtain h_eq | h_eq := h_ind <;> simpa [h_eq] using hl
    exact h_not_induces hl_w h_ind
  have h_ne : u ≠ w := fun h_eq ↦ h_not (.inr h_eq)
  have h_star_ne : star u ≠ w := fun h_eq ↦ h_not (.inl (by rw [← h_eq, star_star]))
  have h_one : (ofSplitPlace hw g).atPlace u = 1 := atPlace_ofSplitPlace_of_ne hw g h_ne h_star_ne
  -- `erw` is needed, as the component is the one at `u` only after unfolding `padicComponents`
  erw [padicComponents_toFun, h_one, map_one]

/-- If `v` induces `w` or its conjugate and the component of `g` over `v` is `1`, then `g` is `1`
at `w`. -/
lemma InducesPlacePair.atPlace_eq_one {v : InfinitePlace E} {g : Gf E (Fin N)}
    (h : InducesPlacePair w v) (hg : padicComponents (n := Fin N) g v = 1) :
    g.atPlace w = 1 := by
  -- The embedding of the completion is injective, so `g` is `1` at the place induced by `v`;
  -- that place is `star w` or `w`, and `g` is `1` at `star w` only if it is `1` at `w`.
  have h_at : g.atPlace (placeOfEmb (weightEmbedding ιℓ.toRingHom v)) = 1 :=
    (map_eq_one_iff _ (Units.map_injective (map_injective (RingHom.injective _)))).mp hg
  obtain h_eq | h_eq := h
  · rwa [h_eq, Gf.atPlace_star_eq_one_iff] at h_at
  · rwa [h_eq] at h_at

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- For a place `w` distinct from its conjugate and an index `j` there are a scalar `a ≠ 0`, with
(a) `a = -1` when `w` does not contain `l`, and a linear operator `T` on `l`-adic functions such
that: (b) `T` does not increase sup norms; (c) `T F = (a * ιℓ (P.coeff j)) • F` for the model
`F = padicModel κ κ' M f` if `f` has Hecke polynomial `P` at `w` and `M` intertwines weights `κ'`
and `κ` (`κ.1`: column heights) on the elements supported at `w` and its conjugate. -/
lemma GaloisRep.exists_padicModel_hecke_contraction (j : ℕ) :
    ∃ a ≠ (0 : PadicAlgCl l),
      -- (a) the normalizing constant is `-1` away from `l`
      (↑l ∉ w.asIdeal → a = -1) ∧
      ∃ T :
            (Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l) →ₗ[PadicAlgCl l]
              Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l,
        -- (b) `T` does not increase the uniform norm
        (∀ (φ : Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l) (r : ℝ),
          (∀ z : Gf E (Fin N) × WeylIndex (Fin N) κ.1, ‖φ z‖ ≤ r) →
          ∀ z : Gf E (Fin N) × WeylIndex (Fin N) κ.1, ‖T φ z‖ ≤ r) ∧
        -- (c) the model of an eigenform at `w` is an eigenvector of `T`
        ∀ {κ' : Weight E}
          {f : Gf E (Fin N) → WeylIndexFamily (fun _ : InfinitePlace E ↦ Fin N) κ'.1 → ℂ}
          (M : Matrix (WeylIndex (Fin N) κ.1) (WeylIndexFamily (fun _ ↦ Fin N) κ'.1) (PadicAlgCl l))
          (P : Polynomial ℂ),
          let F : Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l :=
            padicModel (n := Fin N) κ κ' M f
          HasHeckePolyAt f w hw P →
          (∀ g : GL (Fin N) (LocField w),
            let z : InfinitePlace E → GL (Fin N) (PadicAlgCl l) :=
              padicComponents (ofSplitPlace hw g)
            weylRep κ.1 κ.2 z * M * weylRep κ'.1 κ'.2 z⁻¹ = M) →
          T F = (a * ιℓ (P.coeff j)) • F := by
  -- `γ U` are the coset representatives of the Hecke operator at `w`. The family `Y` lists `1` and
  -- the entries of the matrices by which they act on the coefficients; `Y y` has the largest norm.
  let γ (U : Submodule _ (Fin N → ResField w)) : Gf E (Fin N) :=
    ofSplitPlace hw (transposeGL (basicCosetRep U))
  let Y : Option (Submodule (ResField w) (Fin N → ResField w) × WeylIndex (Fin N) κ.1 ×
      WeylIndex (Fin N) κ.1) → PadicAlgCl l :=
    Option.elim' 1 fun (U, a, b) ↦ weylRep κ.1 κ.2 (padicComponents (γ U)) a b
  obtain ⟨y, h_max⟩ : ∃ y, ∀ y', ‖Y y'‖ ≤ ‖Y y‖ := Finite.exists_max (fun y ↦ ‖Y y‖)
  have h_pos : 0 < ‖Y y‖ := (Units.norm_pos 1).trans_le (h_max none)
  -- The `(N - j)`-th Hecke operator on `l`-adic functions, and the integer factor of `P.coeff j`.
  let T₀ : Module.End (PadicAlgCl l) (Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l) :=
    ∑ U ∈ {U : Submodule (ResField w) (Fin N → ResField w) | Module.finrank (ResField w) U = N - j},
      .pi fun (g, i) ↦ ∑ b, Y (some (U, i, b)) • LinearMap.proj (g * γ U, b)
  let c : ℤ := if j ≤ N then (-1) ^ (N - j) * w.q ^ (N - j).choose 2 else 0
  refine ⟨-(Y y)⁻¹, by simpa using h_pos, fun hl ↦ ?_, c • -(Y y)⁻¹ • T₀, fun φ r hφ z ↦ ?_, ?_⟩
  · -- If `w ∤ l` the matrices are `1`, so the nonzero `Y y` is `1`.
    cases y with
    | none => simp [Y]
    | some _ => aesop (add simp [weylRep, padicComponents_ofSplitPlace]) (add simp Matrix.one_apply)
  · -- By the ultrametric inequality the sum obeys the bound that each of its terms obeys;
    -- the integer `c` has norm at most `1`.
    have h_sum : ‖T₀ φ z‖ ≤ ‖Y y‖ * r := by
      have hr : 0 ≤ ‖Y y‖ * r := mul_nonneg h_pos.le ((norm_nonneg _).trans (hφ z))
      simp only [T₀, LinearMap.sum_apply, Finset.sum_apply, LinearMap.pi_apply]
      iterate 2 refine norm_sum_le_of_forall_le_of_nonneg hr fun _ _ ↦ ?_
      exact norm_mul_le_of_le (h_max _) (hφ _)
    exact (IsUltrametricDist.norm_zsmul_le ((-(Y y)⁻¹ • T₀) φ z) c).trans
      (show ‖(-(Y y)⁻¹ • T₀) φ z‖ ≤ r by simpa [field] using h_sum)
  · intro κ' f M P F ⟨h_sph, t, hP, h_eig⟩ hM
    -- As `M` intertwines, each summand of `T₀` is `padicModel` of a translate of `f`.
    have h_term (U : Submodule (ResField w) (Fin N → ResField w))
        (z : Gf E (Fin N) × WeylIndex (Fin N) κ.1) :
        ∑ b, Y (some (U, z.2, b)) * F (z.1 * γ U, b) =
        padicModel κ κ' M (rightRegular ℂ _ _ (γ U) f) z := by
      -- elaborator: the two sides match only up to unfolding after `simp`, hence `using!`
      simpa [F, padicModel, ← mulVec_mulVec] using! congrFun (congrArg (· *ᵥ _) (hM _)) _
    -- `heckeGL_eq_sum` writes the Hecke operator applied to `f` as the sum of these translates.
    have h_hecke : T₀ F = ιℓ (t (N - j)) • F := funext fun z ↦ by
      simpa [T₀, h_term, heckeSplit, heckeGL_eq_sum ((mem_sphericalAt_iff _).mp h_sph)] using
        congrArg (padicModel κ κ' M · z) (h_eig (N - j))
    -- `P` is the Hecke polynomial, whose coefficient of degree `j` is `c` times `t (N - j)`
    have h_coeff : P.coeff j = c * t (N - j) := by rw [hP, coeff_heckePoly, Fintype.card_fin]
    simp [funext_iff, h_hecke, h_coeff, mul_left_comm, mul_assoc]

attribute [local fun_prop] Continuous.if_const

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `K` be an open subgroup of `New.stdLevel`, `θ` a character of `K` trivial near `1`, `T` a
set of infinite places and `f` a form of weight `κ` fixed by every `d ∈ K` whose components
(`New.padicComponents`) over `T` are `1`, with `θ d = 1` for these `d`. Suppose the span of `D`
contains `padicModel κ ν M φ` for all weights `ν` equal to `κ` off `T` and free on `T`
(`New.HasNoSmallRelations`), forms `φ` of type `θ`, and matrices `M` intertwining `ν` and `κ` on
the families that are `1` over `T`. Then the `l`-adic model of `f` is a uniform limit from the span
of `D`. -/
lemma padicModel_mem_uniformClosure {K : Subgroup (Gf E (Fin N))} (hK : IsLevel K) {θ : K →* ℂ}
    (hθ : θ =ᶠ[nhds 1] 1) (T : Set (InfinitePlace E)) (f : (stdSpace E (Fin N)).forms κ)
    (h_fix : ∀ d : K, (∀ τ ∈ T, padicComponents d.val τ = 1) →
      d.val ∈ rightStabilizer f.val ∧ θ d = 1)
    {D : Set (Gf E (Fin N) × WeylIndex (Fin N) κ.1 → PadicAlgCl l)}
    (hD : ∀ ν : Weight E, ∀ φ ∈ levelSpace ((stdSpace E (Fin N)).formTranslation ν) K θ,
      -- the weight `ν` agrees with `κ` off `T`
      (∀ τ ∉ T, ν.1 τ = κ.1 τ ∧ ν.2 τ = κ.2 τ) →
      -- and is free on `T`
      (∀ τ ∈ T, HasNoSmallRelations fun j : Fin N ↦ -∑ h ∈ Finset.Ioo ↑j N, (ν.1 τ h + 1)) →
      -- `M` intertwines the actions of the families that are `1` over `T`
      ∀ M : Matrix (WeylIndex (Fin N) κ.1) (WeylIndexFamily (fun _ ↦ Fin N) ν.1) (PadicAlgCl l),
        (∀ z : InfinitePlace E → GL (Fin N) (PadicAlgCl l), (∀ τ ∈ T, z τ = 1) →
          weylRep κ.1 κ.2 z * M * weylRep ν.1 ν.2 z⁻¹ = M) →
        padicModel κ ν M φ ∈ span (PadicAlgCl l) D) :
    padicModel κ κ 1 f.val ∈ uniformClosure D := by
  classical
  -- On the class of `c` write the model of `f` at `c k` as `R c k *ᵥ Φ c k`, where `R` carries the
  -- places off `T` and `Φ` depends only on `padicComponents` over `T`. Summing over rational
  -- elements expresses the model of `f` by bounded operators `L c y` applied to the coordinates of
  -- `Φ c`. These are limits of matrix coefficients, which `L c y` sends to functions as in `hD`.
  -- `s c g` is the finite set of rational `γ` with `q c g γ = c⁻¹ γ g ∈ K`. It has as many elements
  -- as `classAut` at `c` if `c` and `g` have the same double coset, and is empty otherwise.
  let s (c g : Gf E (Fin N)) := transporter K (stdSpace E (Fin N)).embFin c g
  let q (c g : Gf E (Fin N)) (γ : s c g) : K := ⟨_, mem_transporter.1 γ.2⟩
  -- `u c` is locally constant, since elements near `1` fix `f` and have `θ = 1`.
  let u (c : Gf E (Fin N)) (k : K) : PadicAlgCl l × (WeylIndex (Fin N) κ.1 → PadicAlgCl l) :=
    (ιℓ (θ k), ιℓ (θ k⁻¹) • ιℓ ∘ f.1 (c * k))
  have hu (c : Gf E (Fin N)) : Continuous (u c) := continuous_character_smul_form κ hθ f c
  let R (c : Gf E (Fin N)) (k : K) :
      Matrix (WeylIndex (Fin N) κ.1) (WeylIndex (Fin N) κ.1) (PadicAlgCl l) :=
    (u c k).1 • weylRep κ.1 κ.2 (Tᶜ.mulIndicator (padicComponents (c * (k : Gf E (Fin N)))⁻¹))
  let Φ (c : Gf E (Fin N)) (k : K) : WeylIndex (Fin N) κ.1 → PadicAlgCl l :=
    weylRep κ.1 κ.2 (T.mulIndicator (padicComponents (c * (k : Gf E (Fin N)))⁻¹)) *ᵥ (u c k).2
  -- `L c y φ (g, i) = ∑ γ ∈ s c g, R c (q c g γ) i y * φ (q c g γ)`.
  let L (c : Gf E (Fin N)) (y : WeylIndex (Fin N) κ.1) := LinearMap.pi fun x : _ × _ ↦
    dotProductEquiv _ _ (fun γ ↦ R c (q c x.1 γ) x.2 y) ∘ₗ .funLeft _ _ (q c x.1)
  -- Each transporter contributes the value at `g`, by the equivariance of `f` under `γ`.
  obtain ⟨-, hf_equiv⟩ := f.2
  have h_term (c g : Gf E (Fin N)) (γ : s c g) :
      R c (q c g γ) *ᵥ Φ c (q c g γ) = fun i ↦ padicModel κ κ 1 f (g, i) := by
    simp +contextual [Φ, R, u, q, padicModel, mul_assoc, (hf_equiv · g),
      comp_weightRep_eq_weylRep_mulVec,
      ← (weylRep ..).map_mul, Pi.mul_def, Pi.inv_def, ((Group.isUnit _).map θ).ne_zero, mulVec_smul,
      mulIndicator, smul_mulVec]
  -- Only the class of `g` contributes at `g`, with as many terms as `s c c` has elements.
  have h_sum : padicModel κ κ 1 f.1 = ∑ c : StdClasses K,
      ((s c.out c.out).card : PadicAlgCl l)⁻¹ • ∑ y, L c.out y (Φ c.out · y) := by
    simp [L, s, ↓card_transporter, dotProduct, sum_comm, ← mulVec_apply_eq_sum, h_term,
      -mem_classAut, -MonoidHom.coe_range, funext_iff, HasFiniteType.finite_aut,
      DoubleCoset.out_eq', Nat.card_pos.ne']
  rw [h_sum]
  refine sum_mem fun c₀ _ ↦ smul_mem _ _ (sum_mem fun y _ ↦ ?_)
  generalize c₀.out = c
  obtain ⟨hR, hΦ⟩ : Continuous (fun k i ↦ R c k i y) ∧ Continuous (fun k ↦ Φ c k y) := by
    dsimp [R, Φ, weylRep, mulIndicator]
    constructor <;> fun_prop
  -- `Φ c` factors through the components `z` over `T`, by `h_fix`.
  let z : C(K, T → GL (Fin N) (PadicAlgCl l)) := .mk fun k τ ↦ padicComponents (c * k.1)⁻¹ τ
  have h_factor : (fun k ↦ Φ c k y).FactorsThrough z := fun k ↦ by
    refine (mul_left_surjective k).forall.2 fun d hd ↦ ?_
    -- `simp_all` works with `hd` and `h_fix` only
    clear * - hd h_fix
    simp_all +unfoldPartialApp [funext_iff, z, Φ, u, ← mul_assoc, (h_fix ..).1 _, mulIndicator]
  -- By `padicComponents_apply_mem_iSup_adjoin` the entries of `z` over `τ` lie in the finite
  -- extension of `ℚ_[l]` generated by an image of `E`; take the compositum over `τ`. So `Φ c · y`
  -- is a uniform limit from the span of the matrix coefficients `β ⬝ᵥ weylRep a b (z ·) *ᵥ ξ` with
  -- free shifted weights. `R` is bounded on the compact `K`, so `L c y` is bounded by the
  -- ultrametric inequality.
  obtain ⟨B, hB, hR_le⟩ := (isCompact_range hR).isBounded.exists_pos_norm_le
  refine map_mem_uniformClosure_of_bound _ hB (fun φ δ hδ hφ x ↦ ?_) ?_
    (mem_uniformClosure_weylRep_coeff z _
      (fun k τ i j ↦ padicComponents_apply_mem_iSup_adjoin T (c * k.1)⁻¹ τ i j)
      hΦ h_factor)
  · exact norm_sum_le_of_forall_le_of_nonneg (by positivity) fun γ _ ↦
      norm_mul_le_of_le ((norm_le_pi_norm (fun i ↦ R c (q c x.1 γ) i y) x.2).trans
        (hR_le _ ⟨q c x.1 γ, rfl⟩)) (hφ _)
  -- A matrix coefficient of weight `(a, b)` on `T`; let `ν` be `(a, b)` on `T` and `κ` elsewhere.
  rintro _ ⟨a, b, β, ξ, h_free, rfl⟩
  let e {α} := Equiv.piEquivPiSubtypeProd (· ∈ T) α
  let ν : Weight E := (e.symm (a, (e κ.1).2), e.symm (b, (e κ.2).2))
  obtain ⟨ρ, hρ⟩ := exists_weylRep_eq_submatrix_kronecker (N := N) (l := l) T ν.1
    (e.apply_symm_apply _)
  obtain ⟨σ, hσ⟩ := exists_weylRep_eq_submatrix_kronecker (N := N) (l := l) T κ.1 rfl
  -- `M` contracts the `T`-factor with `β`; `φ` is the form on the class of `c` made from `ξ ⊗ e_y`.
  let M : Matrix (WeylIndex (Fin N) κ.1) (WeylIndexFamily (fun _ ↦ Fin N) ν.1) (PadicAlgCl l) :=
    (vecMulVec (col 1 (σ y).1) β ⊗ₖ 1).submatrix σ ρ
  let φ : levelSpace ((stdSpace E _).formTranslation ν) K θ := deltaForm (o := ⟨hθ⟩) _ _ _ c
    (ιℓ.symm ∘ ((replicateCol _ ξ ⊗ₖ 1).submatrix ρ σ *ᵥ Pi.single y 1))
  have hM (x : _ → GL (Fin N) (PadicAlgCl l)) (hx : ∀ τ ∈ T, x τ = 1) :
      weylRep κ.1 κ.2 x * M * weylRep ν.1 ν.2 x⁻¹ = M := by
    simp [M, ν, e, *, ← Pi.one_def, ← map_mul, Pi.mul_def, ← mul_kronecker_mul]
  suffices h_eq : padicModel κ ν M φ.1 = L c y (fun k ↦ β ⬝ᵥ weylRep a b (z k) *ᵥ ξ) by
    rw [← h_eq]
    exact hD ν _ φ.2 (by simp +contextual [ν, e]) (by simpa +contextual [ν, e] using h_free) M hM
  -- Both sides are sums over `s c g` (the model of `φ` by the definition of `deltaForm`); compare
  -- term by term.
  ext
  refine (map_sum (.proj _ ∘ₛₗ padicModel _ ν M ∘ₛₗ .const ∘ₛₗ .applyₗ _) ..).trans
    ((sum_coe_sort ..).symm.trans (Finset.sum_congr rfl fun γ _ ↦ ?_))
  rw [dite_eq_left (q _ _ γ).2]
  -- First move the action of `γ` into `weylRep`, then multiply out the Kronecker products.
  simp [padicModel, Function.comp_def _ (_ ∘ _), comp_weightRep_eq_weylRep_mulVec ν, ← map_mul,
    -mulVec_single, ← (weylRep _ _ _).mul_assoc, M.mul_assoc]
  simp [M, ν, e, z, *, ← Pi.one_def, -mulVec_mulVec, mul_assoc, q, R, vecMulVec_mulVec,
    ← replicateCol_mulVec, ← mul_kronecker_mul, Matrix.one_apply]
  split <;> ring

end New

end WeightCongruence

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SplitCase
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-- Let `z` lie above `ℓ` and over a split place of `QuadField D`, and let `y` and `u` be any places
of `E`. Over the place below `z` there is a place `x`, induced by an `ℓ`-adic embedding `θ`, that
is apart from `y` and `u` up to conjugation (`New.GaloisRep.IsPlaceApart`). -/
lemma New.GaloisRep.exists_place_apart {ℓ : ℕ} {E : Type} {D : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    [Field E] [CMType E] [EmbeddedNumberField E] [HasPrimitiveRoot5040 E] [HasQuadSubfield D E]
    {z : FinPlace E} (hz : ↑ℓ ∈ z.asIdeal) (z_split : IsSplitPrimeToDisc (z.below (QuadField D)))
    (y u : FinPlace E) :
    ∃ (x : FinPlace E) (θ : Ω →+* PadicAlgCl ℓ), IsPlaceApart D z y u x θ := by
  obtain ⟨x, x_below, x_ne_y, star_ne_y, x_ne_u, star_ne_u⟩ :
      ∃ x : FinPlace E, x.below (QuadField D) = z.below (QuadField D) ∧
        x ≠ y ∧ star x ≠ y ∧ x ≠ u ∧ star x ≠ u := z_split.exists_place_above_ne y u
  -- `x` lies above `ℓ`, so some `ℓ`-adic embedding `θ` induces it.
  have hℓ_below : ↑ℓ ∈ (x.below (QuadField D)).asIdeal := by simpa [x_below] using hz
  have hx : ↑ℓ ∈ x.asIdeal := by simpa using hℓ_below
  obtain ⟨θ, hθ⟩ : ∃ θ : Ω →+* PadicAlgCl ℓ, (intQpBar ℓ).comap θ = placeOver x :=
    exists_comap_intQpBar_eq (x.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.mpr hx)
  have h_place : placeOfEmb (θ.comp (algebraMap E Ω)) = x :=
    (isPlaceOver_placeOfEmb θ).unique (by simpa [hθ] using x.isPlaceOver_placeOver)
  let σ : E →+* ℂ := RingHom.comp ιℓ.symm (θ.comp (algebraMap E Ω))
  have hσ : ιℓ.toRingHom.comp σ = θ.comp (algebraMap E Ω) := RingHom.ext fun a ↦ by simp [σ]
  have x_induced : InducesPlacePair (l := ℓ) x (NumberField.InfinitePlace.mk σ) :=
    inducesPlacePair_mk x σ (by rw [inducedPrime, hσ, h_place])
  -- An infinite place induces one place up to conjugation, and `u` is neither `x` nor `star x`.
  have u_not_induced : ¬InducesPlacePair (l := ℓ) u (NumberField.InfinitePlace.mk σ) := by
    rintro (hu | hu) <;> obtain hx' | hx' := x_induced
    · exact x_ne_u (star_injective (hx'.symm.trans hu))
    · exact star_ne_u (star_eq_iff_star_eq.mp (hu.symm.trans hx'))
    · exact star_ne_u (hx'.symm.trans hu)
    · exact x_ne_u (hx'.symm.trans hu)
  exact ⟨x, θ,
    { placeOfEmb_eq := h_place
      inducesPlacePair := x_induced
      not_inducesPlacePair := u_not_induced
      isSplitPrimeToDisc := by rwa [x_below]
      below_eq := x_below
      ne_left := x_ne_y
      star_ne_left := star_ne_y
      ne_right := x_ne_u
      star_ne_right := star_ne_u }⟩

/-- Let `N` be a closed monoid of pairs `(x, φ)` such that `∑ i, t η i * φ (η, i)` tends to `x`
uniformly on `N` as `η → 0`. Let `ρ` and the `r i` be continuous, let `ρ` have a non-degenerate
trace form, and let `N` contain the pairs of traces of `ρ` and of the `r i`. Let each `r i` be
spherical above `u` (good, with the jumps of `κ`, and `ιℓ (Q i)` kills geometric Frobenii), with
`Q i` of degree `a` if `u` is split. For each Hecke polynomial `X` of `f ≠ 0` at `u`, let `N`
contain a nonzero multiple of each pair of coefficients of `X` and the `Q i`. Then `ρ` is compatible
with `f` at every place `A` over `u` (`IsCompatibleAt`: unramified or crystalline, with the jumps of
`κ`, and `ιℓ X` kills geometric Frobenii). -/
lemma New.GaloisRep.isCompatibleAt_of_isApproximatingMonoid {ℓ : ℕ} {E : Type} {a : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] {s : Set.Ioi (0 : ℝ) → ℕ}
    {t : (η : Set.Ioi 0) → Fin (s η) → PadicAlgCl ℓ}
    {N : Submonoid (PadicAlgCl ℓ × ((η : Set.Ioi 0) × Fin (s η) → PadicAlgCl ℓ))}
    (apx : IsApproximatingMonoid s t N) {κ : Weight E}
    {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ} (hf : f ≠ 0) {u : FinPlace E}
    {r : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → GalRep ℓ E (Fin a)}
    {Q : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → ℂ[X]}
    (r_cont : ∀ i : (η : Set.Ioi 0) × Fin (s η), Continuous (r i))
    (r_sph : ∀ i : (η : Set.Ioi 0) × Fin (s η),
      IsSphericalAbove (r i) Eq (jumps κ a) u ((Q i).map ιℓ))
    (Q_deg : star u ≠ u → ∀ i : (η : Set.Ioi 0) × Fin (s η), (Q i).natDegree = a)
    (coeff_mem : ∀ (hu : star u ≠ u) (X : ℂ[X]), HasHeckePolyAt f u hu X → ∀ j : ℕ,
      ∃ c : PadicAlgCl ℓ, c ≠ 0 ∧
        (c * ιℓ (X.coeff j), fun i : (η : Set.Ioi 0) × Fin (s η) ↦ c * ιℓ ((Q i).coeff j)) ∈ N)
    {ρ : GalRep ℓ E (Fin a)} (ρ_cont : Continuous ρ) (ρ_nondeg : IsTraceNondeg ρ)
    (trace_mem : ∀ g : Gal(Ω/E),
      ((ρ g).val.trace, fun i : (η : Set.Ioi 0) × Fin (s η) ↦ (r i g).val.trace) ∈ N)
    {A : ClosurePlace} (hA : IsPlaceOver A u) :
    IsCompatibleAt f a u ρ A := by
  -- The trace of `ρ` is a limit of combinations of the traces of the `r i`, so the local clauses
  -- pass from the `r i` to `ρ`.
  let tr (g : Gal(Ω/E)) : N := ⟨_, trace_mem g⟩
  have r_jump (η : Set.Ioi (0 : ℝ)) (i : Fin (s η)) : HasJumpsAt (r ⟨η, i⟩) A (jumps κ a) :=
    (r_sph ⟨η, i⟩ hA).2.1
  have ρ_limit : IsTraceLimit ρ A atBot t fun η i ↦ ⟨r ⟨η, i⟩⟩ :=
    ⟨ρ_cont, ρ_nondeg, fun η i ↦ r_cont ⟨η, i⟩, fun η i ↦ (r_sph ⟨η, i⟩ hA).1,
      .inr ⟨jumps κ a, r_jump⟩, apx.tendstoUniformly.comp tr⟩
  refine ⟨ρ_limit.isGoodAt, ρ_limit.jumpsRelAt r_jump fun τ k m n h_eq h_lim ↦ ?_,
    fun u_split X hX σ hσ ↦ ?_⟩
  · -- The coefficients `t η i` sum to `1` in the limit (take `1 : N` in `apx`), so the common jump
    -- multiplicity of the `r i` is that of the limit.
    have h_sum : Tendsto (fun η : Set.Ioi (0 : ℝ) ↦ ∑ i : Fin (s η), t η i) atBot (nhds 1) := by
      simpa using apx.tendstoUniformly.tendsto_at 1
    have h_count : Tendsto (fun η : Set.Ioi 0 ↦ ∑ i : Fin (s η), t η i * m η i) atBot
        (nhds ((jumps κ a τ).count k : PadicAlgCl ℓ)) := by
      simpa [← h_eq, sum_mul] using h_sum.mul_const ((jumps κ a τ).count k : PadicAlgCl ℓ)
    exact cast_inj.1 (tendsto_nhds_unique h_count h_lim)
  · have X_deg : X.natDegree = a := by simpa using (hX.isMonicOfDegree hf).natDegree_eq
    refine ρ_limit.polyKillsAt (n := a + 1) (Q := fun η i ↦ (Q ⟨η, i⟩).map ιℓ) (by simp [X_deg])
      (fun η i ↦ by simp [Q_deg u_split]) (fun η i ↦ (r_sph ⟨η, i⟩ hA).2.2 σ hσ) fun j ↦ ?_
    -- Divide the pair `d` of coefficients by `c` and multiply it by the pair of traces.
    obtain ⟨c, hc, c_mem⟩ := coeff_mem u_split X hX j
    let d : N := ⟨_, c_mem⟩
    simpa [tr, d, mul_assoc, hc] using
      apx.tendstoUniformly_eval (c⁻¹ • .X 0 * .X 1) fun g ↦ ![d, tr g]

/-- Let `f` be an eigenform with polynomials `P`, and let the continuous `r i` have characteristic
polynomials `Q i` at most Frobenius elements. Let the monoid `N` of an approximation contain, at
each split place `w` prime to `ℓ` with `w` and its conjugate off `U`, the pairs formed by the
coefficients of the Hecke polynomial of `f` and of the `Q i w`, with the sign changed. Then some `R`
is attached to `P`, and the pairs of the traces of `R` and of the `r i` lie in `N`. -/
lemma New.GaloisRep.exists_attached_of_coeff_mem {ℓ : ℕ} {E : Type} {a : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [NeZero a]
    {s : Set.Ioi (0 : ℝ) → ℕ} {t : (η : Set.Ioi 0) → Fin (s η) → PadicAlgCl ℓ}
    {N : Submonoid (PadicAlgCl ℓ × ((η : Set.Ioi 0) × Fin (s η) → PadicAlgCl ℓ))}
    (apx : IsApproximatingMonoid s t N) {κ : Weight E}
    {f : Gf E (Fin a) → WeylIndex (Fin a) κ.1 → ℂ} (hf : f ∈ (stdSpace E (Fin a)).forms κ)
    {P : FinPlace E → ℂ[X]} (h_eig : IsEigenform f P)
    {r : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → GalRep ℓ E (Fin a)}
    {Q : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → FinPlace E → ℂ[X]}
    (r_cont : ∀ i : (η : Set.Ioi 0) × Fin (s η), Continuous (r i))
    (r_frob : ∀ i : (η : Set.Ioi 0) × Fin (s η), ∀ᶠ p : FrobeniusDatum E in mostFrobenii E,
      (r i p.frob).val.charpoly = (Q i p.place).map ιℓ) {U : Finset (FinPlace E)}
    (coeff_mem : ∀ (w : FinPlace E) (hw : star w ≠ w) (X : ℂ[X]) (j : ℕ),
      w ∉ U → star w ∉ U → ↑ℓ ∉ w.asIdeal → HasHeckePolyAt f w hw X →
      (-ιℓ (X.coeff j), fun i : (η : Set.Ioi 0) × Fin (s η) ↦ -ιℓ ((Q i w).coeff j)) ∈ N) :
    ∃ R : GalRep ℓ E (Fin a),
      Attached P R ∧
      ∀ g : Gal(Ω/E),
        ((R g).val.trace, fun i : (η : Set.Ioi 0) × Fin (s η) ↦ (r i g).val.trace) ∈ N := by
  obtain ⟨hf_ne, h_hecke⟩ := h_eig
  -- The values of `f` lie in a finite, so complete, extension `L` of `ℚ_ℓ`.
  obtain ⟨L, L_finite, hL⟩ : ∃ L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), Module.Finite ℚ_[ℓ] L ∧
      ∀ (g : Gf E (Fin a)) (i : WeylIndex (Fin a) κ.1), ιℓ (f g i) ∈ L :=
    exists_padic_field_of_form_values hf
  obtain ⟨g₀, i₀, hf₀⟩ : ∃ (g : Gf E (Fin a)) (i : WeylIndex (Fin a) κ.1), f g i ≠ 0 := by
    simpa [funext_iff] using hf_ne
  -- `d p j` is the pair of coefficients as an element of `N`, when it lies in `N`.
  let pair (p : FrobeniusDatum E) (j : ℕ) :
      PadicAlgCl ℓ × ((η : Set.Ioi 0) × Fin (s η) → PadicAlgCl ℓ) :=
    (-ιℓ ((P p.place).coeff j), fun i ↦ -ιℓ ((Q i p.place).coeff j))
  have exists_lift (p : FrobeniusDatum E) (j : ℕ) (h_mem : pair p j ∈ N) :
      ∃ d : N, d.val = pair p j := ⟨⟨pair p j, h_mem⟩, rfl⟩
  choose! d hd using exists_lift
  -- Most Frobenius elements are at places off `U` and prime to `ℓ`.
  have most_frob : ∀ᶠ p : FrobeniusDatum E in mostFrobenii E,
      (P p.place).IsMonicOfDegree a ∧
      -ιℓ ((P p.place).coeff (a - 1)) ∈ L ∧
      ∀ j : ℕ, (d p j).val = pair p j := by
    refine eventually_mostFrobenii ((eventually_notMem_star_notMem ℓ U).and h_hecke) ?_
    rintro p ⟨⟨p_off, star_off, p_prime⟩, h_at⟩
    obtain ⟨p_split, p_hecke⟩ := h_at p.prime_q
    exact ⟨by simpa using p_hecke.isMonicOfDegree hf_ne, neg_mem (p_hecke.coeff_pred_mem hL hf₀),
      fun j ↦ hd p j (coeff_mem p.place p_split _ j p_off star_off p_prime p_hecke)⟩
  exact exists_attached_of_isApproximatingMonoid apx r_cont r_frob
    L.toSubmodule.complete_of_finiteDimensional d
    most_frob

end OddRank
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.OddRank
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

lemma QZChar.isOpen_stepKer (χ : QZChar Gal(Ω/E)) : (stepKer χ).IsOpen :=
  (isOpen_ker (symmetrise χ)).inter (isOpen_ker χ)

end New

/-! ## The general odd-rank case -/

section QuadraticDescent

open _root_.NumberField _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Module.End _root_.GRHReadable.New.QZChar

/-- Let the step given by `χ` be an extension of prime degree with idele character
(`New.IsStep`). If the decomposition group of `A` is killed by the symmetrisation of `χ`, so fixes
the field of the step, and `χ` kills inertia, then the step is unramified at the place below `A`
(`New.IsStepUnramifiedAt`: the extension and the character are unramified at each place above). -/
lemma New.GaloisRep.isStepUnramifiedAt_of_decompGroup_le {E : Type} [Field E]
    [EmbeddedNumberField E] [CMType E]
    {χ : QZChar Gal(Ω/E)} (h_step : IsStep (stepField χ) (ideleChar χ))
    {x : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A x)
    (h_dec : decompGroup Gal(Ω/E) A ≤ QZChar.ker (symmetrise χ))
    (h_inertia : inertiaGroup Gal(Ω/E) A ≤ QZChar.ker χ) :
    IsStepUnramifiedAt (stepField χ) (ideleChar χ) x := by
  rintro v rfl
  -- No nontrivial automorphism of the field of the step fixes `v`, so none is in inertia at `v`.
  obtain ⟨-, comap_ne⟩ := hA.q_eq_and_comap_ne_self_of_decompGroup_le h_dec v rfl
  -- As `χ` kills inertia, it kills the Artin symbols of the local units below `v`.
  have h_units : ∀ z : (LocField (v.below E))ˣ, Valued.v z.val = 1 →
      abelianLift χ (artinAt Gal(Ω/E) (v.below E) z) = 1 :=
    (hA.artinAt_units_trivial_iff_inertiaGroup_le χ).mpr fun _ h ↦ h_inertia h
  refine ⟨h_step.exists_gal_ne_one.imp fun σ hσ ↦
    notMem_inertia_of_comap_ne (comap_ne σ hσ), fun y hy ↦ ?_⟩
  change ideleChar χ (locIdele (v.below E) (localNorm E v y)) = 1
  simp [localNorm, ideleAt, h_units, v_adeleNorm_eq_one, locIdele_mem_idelesUnitOff hy]

end QuadraticDescent
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Avatar.LocalGlobalCompatibility
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local-global compatibility for the ℓ-adic avatar of an algebraic Hecke character

Local-global compatibility, including the places above `ℓ`, for the ℓ-adic avatar of an algebraic
Hecke character `θ` of a CM field `E` satisfying `New.HasPrimitiveRoot5040`.

* `New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040`: the statement
  `New.GaloisRep.AvatarCompatAt w θ` at every finite place `w`.

A base change reduces to a split place `w`, one with `star w ≠ w`. There
(`New.GaloisRep.avatarCompatAt_of_isSplit`) `θ = θ₁ (θ / θ₁)`, with `θ₁` the character of a rank one
eigenform (`New.GaloisRep.sphericalCompat_of_odd`, `New.GaloisRep.Attached.exists_det_eq_avatar`)
and `θ / θ₁` of type `0` at the embeddings inducing `w`
(`New.GaloisRep.avatarCompatAt_of_type_eq_zero`).

Notions from other files:
* `New.AlgHeckeChar`: pairs of a character of the finite ideles and its infinity type.
* `New.AlgHeckeChar.avatar`: the ℓ-adic character of `Gal(Ω/E)` attached to such a pair.
* `New.GaloisRep.AvatarCompatAt`: at each place of `Ω` over `w` the avatar has finite type
  (`IsFiniteTypeAt`), its jumps are minus the type of `θ`, and inertia and geometric Frobenius
  elements act through `θ` and local class field theory.
* `New.IsEigenform`, `New.HasHeckePolyAt`: `f ≠ 0` has Hecke polynomial `P u` at almost all places
  `u` of prime norm; `f` is spherical at a split place with the given Hecke polynomial.

## Relation to the literature

Known result: the existence of the ℓ-adic avatar of an algebraic Hecke character and its local
behaviour. The avatar is constructed over totally complex fields (in an imported file). For the CM
fields used here, the behaviour at places above ℓ is read from the rank-one case of the Galois
representations of `Lib.GaloisRep.Main.OddRank` rather than from Lubin–Tate theory. Source: J.-P.
Serre, Abelian ℓ-adic representations and elliptic curves, 1968, II–III (locally algebraic =
Hodge–Tate, Tate's theorem); B. Conrad, Lifting global representations with local properties,
App. B (crystalline case).
-/

open _root_.NumberField _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.AlgHeckeChar _root_.Filter _root_.GRHReadable.New.Variety _root_.Submodule _root_.AlgEquiv

/-- Let `E` be a CM field, with CM type `Φ` (`CMType E`: one embedding from each conjugate pair),
with a primitive root of unity of order `5040`, `w` a split finite place and `κ` a weight. Then
there is an eigenform `f` of weight `κ` on the definite unitary group of rank one
(`stdSpace E (Fin 1)`), with system `P` of Hecke polynomials, that is spherical at `w` with Hecke
polynomial `P w`. -/
lemma New.GaloisRep.exists_eigenform_rank_one {E : Type} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E] {w : FinPlace E} (hw : w.IsSplit) (κ : Weight E) :
    ∃ f ∈ (stdSpace E (Fin 1)).forms κ, ∃ P : FinPlace E → ℂ[X],
      IsEigenform f P ∧ HasHeckePolyAt f w hw (P w) := by
  -- Take principal level at one place `v` of large norm, away from `w` and `star w`.
  obtain ⟨v, hv_star, hv_ne, hv_norm⟩ :
      ∃ v : FinPlace E, v ≠ star w ∧ v ≠ w ∧ 2 ^ Module.finrank ℚ E < v.q := by
    simpa using (((Northcott.finite_le (h := FinPlace.q (E := E)) (2 ^ Module.finrank ℚ E)).insert
      w).insert (star w)).exists_notMem
  let M : Submodule ℂ ((stdSpace E (Fin 1)).forms κ) :=
    levelSpace ((stdSpace E (Fin 1)).formTranslation κ) (levelOf ![v] ⊥)
  -- The level is free because `v.q > 2 ^ [E : ℚ]` (`classAut_eq_bot`), so a form of this level is
  -- an arbitrary family of values on the double cosets: `M` is finite-dimensional and nonzero.
  have h_free (g : Gf E (Fin 1)) : classAut (stdSpace E (Fin 1)).Γf (levelOf ![v] ⊥) g = ⊥ :=
    classAut_eq_bot (w := ![v]) (Function.injective_of_subsingleton _) (by simp [hv_norm]) le_rfl g
  let e : M ≃ₗ[ℂ] (DoubleCosets (stdSpace E (Fin 1)).embFin.range (levelOf ![v] ⊥) →
      WeylIndex (Fin 1) κ.1 → ℂ) := freeLevelEquiv _ _ _ h_free Quot.out_eq
  have : FiniteDimensional ℂ M := e.symm.finiteDimensional
  -- `M` is stable under the Hecke operators off `v`, hence spanned by eigenforms.
  have h_sph : M ≤ levelSpace ((stdSpace E (Fin 1)).formTranslation κ)
      (stdLevel E (Fin 1) ⊓ Gf.trivialOn (Fin 1) ({v} : Finset (FinPlace E))) :=
    levelSpace_anti (.trans (by simp) inf_trivialOn_le_levelOf)
  have h_span : M ≤ span ℂ {f ∈ M | ∃ P : FinPlace E → ℂ[X], IsSphericalOff {v} f.val P} :=
    le_span_isSphericalOff M h_sph fun u _ hu hu' j _ h ↦ heckeSplit_mem_levelSpace _ j
      (levelSpace_le_sphericalAt hu hu' (h_sph h)) levelOf_le_stdLevel h
  obtain ⟨f, ⟨-, P, hf_ne, hf_fix, hf_poly⟩, -⟩ :
      ∃ f ∈ {f ∈ M | ∃ P : FinPlace E → ℂ[X], IsSphericalOff {v} f.val P}, f ≠ 0 := by
    simpa only [ne_eq, span_eq_bot, not_forall, exists_prop] using
      ne_bot_of_le_ne_bot (nontrivial_iff_ne_bot.mp e.nontrivial) h_span
  -- `f` has the Hecke polynomial `P u` at each split `u` with `u, star u ≠ v`; places of prime
  -- norm are split.
  refine ⟨f, f.prop, P, ⟨hf_ne, ?_⟩, hf_poly w hw (by simp [hv_ne.symm]) (by simp [hv_star.symm])⟩
  filter_upwards [eventually_notMem_star_notMem 1 {v}] with u ⟨hu, hu_star, _⟩ hq
  exact ⟨isSplit_of_q_prime hq, hf_poly u _ hu hu_star⟩
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.KernelLaws
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta kernels of unitary pairs modulo an ideal: formal laws and seesaw identities

This file proves the formal laws of the theta kernel θ^{S,T}_{a,b}[Ψ,P](g,h) =
`New.modKernel` S T a b 𝔪 Ψ P g h. Here S and T are spaces of ranks n and n′, and a and b are
characters of [U(1)]. Ψ is a function on n′ × n matrices over O_E/𝔪, and P is a polynomial whose
variables are indexed by an infinite place and a matrix position (row, column). The kernel is
`New.pairTheta` of the datum `New.modDatum`; the laws cover bilinearity, twisting, integral
translations, seesaw identities, negation, passing to a smaller ideal and relabelling.

## Main definitions and results

* `New.exists_conj_modKernel_eq_mul_modKernel_neg`, `New.exists_stdKernel_neg_left`: the complex
  conjugate of a kernel is a kernel for the negated first space, up to a factor of modulus one.
* `New.modKernel_mul_stdLevel_left`, `New.modKernel_mul_stdLevel_right`: right translation by the
  lattice stabiliser `New.stdLevel` acts on Ψ through its reduction `New.Modulus.reductionGL`, up to
  a scalar; `New.modDatum_factor`, `New.modKernel_factor`: passing to a smaller ideal.
* `New.modKernel_block_right`, `New.modKernel_sum_right`, `New.modKernel_sum_left`,
  `New.Rows.modKernelStdSpace_block`: seesaw identities, the kernel of a direct sum at block
  diagonal elements is a product; `New.stdKernel_sum_right`, `New.stdKernel_sum_left`: the same with
  standard characters; `New.stdKernel` S T 𝔪 is `New.modKernel` S T (stdChar s) (stdChar s') 𝔪, with
  s, s′ the signs of S, T.

Notions from other files:
* `New.pairWeil`: The representation ω_{a,b}(g, h) = a(det h) b(det g)⁻¹ ω(`onHom` (g, h)); the
  scalar is `New.pairChar a b (g, h)`.
* `New.Modulus`: a nonzero ideal of O_E prime to its complex conjugate, that is, never divisible by
  both w and w̄; `𝔪.ResidueRing` is O_E/𝔪 and `𝔪.places` the set of primes dividing 𝔪.
* `New.Space.boxProd`: the product f₁ ⊠ f₂ of data on two blocks of coordinates.
* `New.negSource` (`Lib.Weil.DualPair.FiniteAction`): the change of coordinates x ↦ (1, u⁻¹) x from
  Hom(S⁻,T) to Hom(S,T); `negSource.map` pulls data on Hom(S,T) back to data on Hom(S⁻,T).

## Relation to the literature

Known; see `Lib.Weil.DualPair.GaloisLaw` for sources.

See also `Lib.Weil.DualPair.ThetaLiftConvergence`.
-/

noncomputable section

section KernelLaws

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.ComplexConjugate _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Weil _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.Modulus _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.Pi _root_.Ideal.Quotient

variable {E : Type} [Field E] [CMType E]
  {n n' n₁ n₂ : Type _} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁]
  [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  (𝔪 : Modulus E) (V : Space E n₁ s₁)

/-! ### Bilinearity, twisting, integral translations and seesaw identities -/

/-- Let `modKernel S T a b 𝔪 Ψ P` be the theta kernel (g, h) ↦ θ(ω_{a,b}(g, h) f) on the adelic
unitary groups of `S` and `T`, where the datum f is built from a function `Ψ` on n′ × n matrices
modulo `𝔪` and the Fock vector of the polynomial `P`. For `k` in the stabiliser of Ô^n in the finite
unitary group, the kernel at (g·(1, k), h) equals the kernel at (g, h) with `Ψ` replaced by
x ↦ b(det k)⁻¹ Ψ(x k̄). Here k̄ is the reduction of `k` modulo `𝔪`. -/
lemma modKernel_mul_stdLevel_left (k : stdLevel E n) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : G E s) (h : G E s') :
    modKernel S T a b 𝔪 Ψ P (g * (1, k.val)) h =
      modKernel S T a b 𝔪 ((b.val (detFin s k.val) : ℂ)⁻¹ •
        fun x : Matrix n' n 𝔪.ResidueRing ↦ Ψ (x * (𝔪.reductionGL k).val)) P g h := by
  -- The pair `((1, k), 1)` acts on the datum of `Ψ` as stated.
  have h_act (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns s s')))) :
      pairWeil S T a b ((1, k.val), 1) (modDatum S T 𝔪 Ψ v) = modDatum S T 𝔪
        ((b.val (detFin s k.val) : ℂ)⁻¹ • fun x ↦ Ψ (x * (𝔪.reductionGL k).val)) v := by
    simpa [Prod.mk_one_one, modDatum, Pi.smul_comp] using pairWeil_modDatum_stdLevel S T a b 𝔪 k 1 Ψ
      v
  rw [modKernel, modKernel, ← h_act, ← pairTheta_mul]
  simp

/-! ### Negation -/

/-! ### Passing to a smaller ideal -/

variable {S T a b 𝔪}

/-- If the ideal 𝔪′ is contained in 𝔪, the datum modulo 𝔪′ given by the pullback of Ψ under
reduction to O_E/𝔪 and by the real Fock vector v equals the datum modulo 𝔪 given by Ψ and v. -/
lemma modDatum_factor {𝔪' : Modulus E} (h : 𝔪'.ideal ≤ 𝔪.ideal) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns s s')))) :
    modDatum S T 𝔪' (fun x : Matrix n' n 𝔪'.ResidueRing ↦ Ψ (x.map (factor h))) v =
      modDatum S T 𝔪 Ψ v := by
  -- The box function at the new places `R` names a projection that fixes the vacuum, so by
  -- `schrodingerOp_union` the right side is named at `𝔪'.places` by `𝔪.liftFn _` times this box
  -- function.
  let R : Set (FinPlace E) := 𝔪'.places \ 𝔪.places
  have h_sub : 𝔪.places ⊆ 𝔪'.places := fun w hw ↦ h.trans hw
  have h_union : 𝔪.places ∪ R = 𝔪'.places := Set.union_sdiff_cancel h_sub
  have h_conj : (𝔪.places ∪ R).IsConjDisjoint := by simpa [h_union] using 𝔪'.isConjDisjoint_places
  have h_diff : R.IsConjDisjoint :=
    𝔪'.isConjDisjoint_places.mono Set.sdiff_subset (Set.preimage_mono Set.sdiff_subset)
  have h_lift : 𝔪.liftFn (Ψ ∘ vecToMatrix) * boxIndicator (n' × n) R =
      𝔪'.liftFn ((fun X : Matrix n' n 𝔪'.ResidueRing ↦ Ψ (X.map (factor h))) ∘ vecToMatrix) := by
    funext x
    have h_int : (∀ i : n' × n, idem 𝔪'.places * x i ∈ Ô E) ↔
        (∀ i : n' × n, idem 𝔪.places * x i ∈ Ô E) ∧ x ∈ integralBox (n' × n) R := by
      simp [← h_union, idem_mul_mem_Ô, mem_integralBox, or_imp, forall_and]
    simp only [Pi.mul_apply, liftFn_apply, boxIndicator_apply]
    by_cases hx : ∀ i : n' × n, idem 𝔪'.places * x i ∈ Ô E
    · obtain ⟨hx_old, hx_new⟩ := h_int.1 hx
      -- The parts of `x` at the two sets of places agree modulo `𝔪`.
      have h_red (i : n' × n) : 𝔪.reduction ⟨idem 𝔪.places * x i, hx_old i⟩ =
          factor h (𝔪'.reduction ⟨idem 𝔪'.places * x i, hx i⟩) := by
        simpa using 𝔪.reduction_congr fun w hw ↦ by simp [hw, h_sub hw]
      simp [dite_eq_left hx, dite_eq_left hx_old, ite_eq_left hx_new, h_red, vecToMatrix,
        Matrix.map]
    · -- Either `x` is not integral at `𝔪.places`, or it lies outside the box at `R`.
      obtain hx_old | hx_new := not_and_or.1 (mt h_int.2 hx)
      · rw [dite_eq_right hx, dite_eq_right hx_old, zero_mul]
      · rw [dite_eq_right hx, ite_eq_right hx_new, mul_zero]
  rw [modDatum, modDatum, ← h_lift, ← h_union,
    schrodingerOp_union _ h_conj disjoint_sdiff_self_right,
    schrodingerOp_boxIndicator h_diff, projOn_vacElem]

/-- Change of modulus: if the ideal 𝔪′ is contained in 𝔪, a function Ψ on matrices modulo 𝔪, read
modulo 𝔪′ through the reduction O_E/𝔪′ → O_E/𝔪, has the same theta kernel as Ψ, for all characters
a, b of [U(1)], polynomials P and points g, h. -/
lemma modKernel_factor {𝔪' : Modulus E} (h_le : 𝔪'.ideal ≤ 𝔪.ideal)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (g : G E s)
    (h : G E s') :
    modKernel S T a b 𝔪' (fun x : Matrix n' n 𝔪'.ResidueRing ↦ Ψ (x.map (factor h_le))) P g h =
      modKernel S T a b 𝔪 Ψ P g h := by
  rw [modKernel, modKernel, modDatum_factor h_le]

/-! ### Relabelling, and the seesaw identity for a standard space split into blocks -/

end New

end KernelLaws

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.TameModulus
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Characters on determinants, local values and characters tame for a modulus

This file evaluates characters of U(1)(𝔸), the norm-one ideles of the CM field E, on determinants of
elements of K₀ = `New.stdLevel E n`. Here `New.stdLevel E n` is the stabiliser of the standard
lattice in the finite adelic unitary group `New.Gf E n`. A character of weight `e` and residue
characters `ψ` (`New.AutChar.HasWeight`) takes at `det k`, for `k` in K₀, the product of the `ψ w`
at the determinants of the reductions of `k`. Local values are read through `New.atPlaces P`, the
map to the components at the places of a finite set `P`, and through `New.Exchange.localChar P ξ k`,
the character `ξ |·| ^ (k / 2)` of the product of the completions at `P`. For a modulus 𝔪
(`New.Modulus`, an ideal of O_E prime to its conjugate), the reduction K₀ → GL_n(O_E/𝔪) is onto, and
a character tame for 𝔪 is given on determinants of K₀ by a character of O_E/𝔪.

## Main definitions and results

* `New.Exchange.SplitTameChar.character_detFin_eq_of_mem_stdLevel`,
  `New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel`: on determinants of `stdLevel E n`, a tame
  character is its local character at the ramified places, and `New.WeilData.upsilonU1` is trivial.
* `New.Rows.exists_reductionGL_eq`, `New.Rows.liftMod`: reduction `New.Modulus.reductionGL` :
  K₀ → GL_n(O_E/𝔪) is onto, with lifts supported at the places dividing 𝔪 and their conjugates.
* `New.Modulus.charOfTamePart`: the character of O_E/𝔪 with given components at the residue fields.
* `New.Exchange.IsTameFor`, `New.Exchange.IsTameFor.apply_det`: ν is tame for 𝔪 with character χ;
  then ν(det k) = χ(det(k mod 𝔪)) for k in K₀.

Notions from other files:
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1; K₀ = G_f ∩
  GL_n(Ô) is the stabiliser of the standard lattice.
* `New.G.det`: The determinant, from the adelic unitary group of signs s (pairs of an archimedean
  and a finite part) to the adeles x of E with x x̄ = 1.
* `New.Exchange.SplitTameChar.semilocalChar`: The character t ↦ ν(t/t̄) of ∏_{w∈S} E_w, t read as an
  idele supported on S, extended by 0 to non-invertible elements.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-! ## Characters of given weight on determinants of integral unitary points -/

/-!
## Values of the local characters at determinants

* `New.Exchange.spaceChar_rankTwist`: in even rank the two twists by the splitting character cancel.
-/

/-! ## Reduction of K₀ modulo 𝔪 and characters tame for a modulus -/

namespace New

open _root_.GRHReadable.Ideal _root_.Ideal _root_.MulChar _root_.NumberField _root_.GRHReadable.New.stdLevel _root_.GRHReadable.New.Rows _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.New.Modulus _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.AutChar _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.GRHReadable.Subgroup _root_.Subgroup

attribute [local instance low] Fintype.ofFinite

section

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {𝔪 : Modulus E} {a : 𝓞 E} (g : GL n 𝔪.ResidueRing) {H : Subgroup (GL n 𝔪.ResidueRing)}

/-! ### Reduction modulo 𝔪 -/

/-- Let `𝔪` be a modulus of the CM field `E` and `H` a subgroup of `GL_n(O_E/𝔪)`. Let
`𝔪.levelOfSubgroup H` be the preimage of `H` under reduction mod `𝔪` inside `K₀ = stdLevel`, the
stabiliser G_f ∩ GL_n(Ô) of the standard lattice. Then the index of `𝔪.levelOfSubgroup H` in `K₀`
equals the index of `H` in `GL_n(O_E/𝔪)`. -/
lemma Modulus.stdLevelIndex_levelOfSubgroup : stdLevelIndex (𝔪.levelOfSubgroup H) = H.index := by
  simp [relIndex, subgroupOf, comap_map_eq, index_comap_of_surjective]

/-! ### Tame characters -/

end

end New

/-!
## The tame character on unit ideles and the idele of the uniformisers

Two facts on ideles for a tame character 𝔠 (`New.Exchange.SplitTameChar`) ramified at a finite set S
of split places.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.HolomorphicData
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.FockDualPair end GRHReadable.New.FockDualPair
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Holomorphic data, functions of a level, and theta kernels modulo 𝔪 as level multipliers

This file sets up vocabulary for holomorphic automorphic functions on a unitary group over the CM
field E. It covers holomorphic data in the Fock space, adelic holomorphy, rapidly decreasing
functions of a given level, and additive characters of matrices modulo 𝔪. It also proves that
multiplication by a theta kernel `New.modKernel` preserves level N. Here the kernel's finite datum
is a function on matrices modulo 𝔪, and 𝔪 is generated by N. This needs the character `b` to have a
tame part that is trivial off the places of 𝔪.

## Main definitions and results

* `New.Rows.holomorphicData`: Fock vectors all of whose matrix coefficients on the first group are
  holomorphic of weight u. `New.Rows.prod_mem_holomorphicData` and
  `New.Rows.mem_holomorphicData_of_highestVector` give such vectors.
* `New.Rows.IsAdelicHol`: adelic functions holomorphic in the archimedean variable.
  `New.Rows.isAdelicHol_pairTheta` passes from a holomorphic vector to its theta kernel.
* `New.Rows.rapidOfLevel`: rapidly decreasing automorphic functions (members of `V.rapidFunctions`)
  of a given level. The set is closed under conjugation, and `New.Rows.mul_sum_mem_rapidOfLevel`
  treats products with linear combinations.
* `New.Rows.mul_modKernel_mem_rapidFunctions`, `New.Rows.mul_modKernel_mem_rapidOfLevel`:
  multiplying by the kernel in the first variable keeps rapid decay, and keeps the level `N` if `N`
  generates the modulus.

Notions from other files:
* `New.PairFock`: The Fock space for the signs s′_i s_j of the pair, at all infinite places.
* `New.Space`: A hermitian space over E; its automorphic functions live on the adelic group `New.G`,
  and `New.Space.IsRapid` is decay faster than every power of the height.
* `New.pairTheta`: The theta kernel θ(ω_{a,b}(g,h)f) of two hermitian spaces; `New.modKernel` is
  this kernel for the datum made of a function on matrices modulo 𝔪 and the Fock vector of a
  polynomial.
* `New.AutChar.HasWeight b e ψ`: The character b has weight e at the infinite places and tame part
  ψ, given by a character of each residue field.

## Relation to the literature

Known result: Harmonic highest vectors for (U(p,q), U(n)) give holomorphic vectors. Proves a special
case: highest vectors, such as products of leading minors, that are killed by each mixed
second derivative ∂²/∂x_{ca}∂x_{cb} with a, b of opposite signs have matrix coefficients that extend
holomorphically with an explicit weight. This hypothesis is stronger than pluriharmonic in the sense
of Kashiwara–Vergne, where only the sums over c must vanish. Source: M. Kashiwara, M. Vergne, On the
Segal–Shale–Weil representations and harmonic polynomials, Invent. Math. 44 (1978) 1–48, III 6.3,
7.2; M. G. Davidson, The harmonic representation of U(p,q) and its connection with the generalized
unit disk, Pacific J. Math. 129 (1987) 33–55.

See also `Lib.Weil.DualPair.ThetaLiftConvergence`.
-/

noncomputable section

/-!
## Holomorphic data, adelic holomorphy, functions of a level, characters

Conventions: `New.IsHolOfWeight s o u` is holomorphy of weight u for the Borel subgroup of the order
o. `New.IsPosFirstOrder s o` says that o is injective and puts the indices of sign +1 first.
`New.realPairWeil γ e` is the real Weil representation of the pair for characters of weights γ and
e.
-/

namespace New.Rows

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.Norms.L2Operator _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Fock _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Space _root_.Submodule _root_.Int _root_.Finset.Int _root_.GRHReadable.New.FockDualPair

variable {E n n' : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] (s : n → ℤˣ) [Fintype n'] [DecidableEq n']
  (s' : n' → ℤˣ) (o : n → ℤ) (u : InfinitePlace E → n → ℤ) (V : Space E n s)
  (γ e : InfinitePlace E → ℤ) (a : 𝓞 E) (F : G E s → ℂ)

variable {s}

variable {s' o u V γ e a F}

/-- For automorphic characters `a`, `b` of weights γ, e (tame parts φ, ψ), a Fock vector `v` in
`holomorphicData s s' o u γ e` (so x ↦ ℓ(Ω(x,1)v) is holomorphic of weight `u` for the order
`o : n → ℤ`, for every bounded linear functional ℓ), f ∈ 𝒮(Hom(S,T)) (type `𝒮 (S.hom T)`), whose
joint datum v ⊗ f is `integrated (S.hom T) v f`, and a fixed k in the second group: the function
g ↦ `pairTheta S T a b (v ⊗ f) (g, k)` satisfies `IsAdelicHol o u`. That is, for every adelic g, the
function h ↦ θ(g·(h,1), k) on the archimedean group is holomorphic of weight `u` for the order
`o`. -/
lemma isAdelicHol_pairTheta [WeilData E] {S : Space E n s} {T : Space E n' s'} {a b : AutChar E}
    {φ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {v : PairFock E s s'} {f : 𝒮 (S.hom T)}
    {k : G E s'} [AutChar.HasWeight a γ φ] (hv : v ∈ holomorphicData s s' o u γ e)
    [AutChar.HasWeight b e ψ] :
    IsAdelicHol o u fun g : G E s ↦ pairTheta S T a b (integrated (S.hom T) v f) (g, k) := by
  intro g
  -- A real point acts on the real datum `v` alone (`pairWeil_integrated`), so the kernel at
  -- `g * (x, 1)` is a fixed functional applied to `realPairWeil γ e (x, 1) v`.
  have h_eq (x : GInf E s) :
      pairTheta S T a b (integrated (S.hom T) v f) (g * (x, 1), k) =
        θ _ (pairWeil S T a b (g, k) (integrated (S.hom T) (realPairWeil γ e (x, 1) v) f)) := by
    simp [← pairWeil_integrated S T a b, rep_apply_apply, Prod.mk_one_one, pairTheta]
  simp only [h_eq]
  exact hv (θ _ ∘L pairWeil S T a b (g, k) ∘L (integrated _).flip f)

end New.Rows

/-!
## Theta kernels modulo 𝔪 as level multipliers

`modKernel S T a b 𝔪 Ψ Q` is the theta kernel of the spaces `S`, `T` and the characters `a`, `b` for
the function `Ψ` on matrices modulo `𝔪` and the Fock vector of the polynomial `Q`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Seesaw
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOfSubgroup _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Theta lifts for families of characters over a real edge and the seesaw of periods

This file constructs theta lifts between two unitary groups for a whole family of characters at
once. For hermitian spaces `S`, `T` and characters `a`, `b` of the norm-one adeles,
`New.pairWeil S T a b` is the Weil representation of the pair. `New.modDatum` is a datum given by a
Fock vector at infinity and a function modulo `𝔪`, and a "type" is a kernel on the real points that
cuts out a space of forms.

## Main definitions and results

* `New.Exchange.modLift`, `New.Exchange.modTransposedLift`: the lift of forms from `S` to `T` and
  the transposed lift back.
* `New.Exchange.IsConjKernelPair`, `New.Exchange.IsEdgeFamily`: a pair of conjugate cuspidal types;
  a family of characters with common weights for which two such pairs and a polynomial form a real
  edge (`New.IsEdge`). `New.Exchange.isEdgeFamily_of_paramsCorrespond` produces edges from
  corresponding parameters.
* `New.Exchange.pairLift`, `New.Exchange.pairTransposedLift`, `New.Exchange.IsPairEdge`: lift,
  transposed lift and edge when the two characters of the pair are given separately. `IsPairEdge`
  has one type on each group and lets the two characters have different tame parts.
* `New.Exchange.IsEdgeFamily.exists_lift_eq_realConv`,
  `New.Exchange.IsEdgeFamily.petersson_lift_eq_mul_inner_modTransposedLift`: replacing the
  polynomial of the edge by another one changes the lift by right convolution with a continuous
  compactly supported function on the real points; the Petersson product of a form with this lift is
  a constant times that of its transposed lift. The function and the constant do not depend on the
  finite data.
* `New.Space.periodPairing`: the bilinear period `∫ M z * f z * y (j z * r)` of a form `f` on `S`
  and a form `y` on `T`, for a moderate weight with function `M` and map `j` and a real point `r`.
* `New.Exchange.seesaw_periods`: suppose the theta kernels of two pairs agree up to moderate weights
  on a spanning set of polynomials (`New.Exchange.IsSeesawMatched`). Then proportionality to a fixed
  vector passes from the periods of lifts (`New.Exchange.modLift`) to the periods of transposed
  lifts (`New.Exchange.modTransposedLift`).

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places (s the signs) and 1 at the finite places.
* `New.IsEdge`: a relation between kernels e, e' on the two real groups and a Fock vector Φ. The
  kernel e is a cusp kernel and the doubling zeta integral of Φ against ē is not zero. For a form of
  type e, the lift with Φ is a form of type e' if it has a level, and for a polynomial v the lift
  with v is the convolution of the lift with Φ by some α ∈ C_c. The same holds with the groups
  exchanged and the kernels ē', ē.
* `New.IsArrow`: the datum φ is an arrow e → e' for the theta kernel K if forms of type e on S are
  rapid and their lifts by φ are forms of type e' on T.
* `New.Space.Form`: `S.Form e` is the space of bounded automorphic functions on the group of `S`
  that right convolution with `e` fixes (when `e` is integrable).
* `New.modKernel`: the theta kernel of the datum `New.modDatum` made of the Fock vector of a
  polynomial and a function on matrices modulo `𝔪`. Along an edge the lift and the transposed lift
  integrate a form against this kernel, in the first and in the second variable.

## Relation to the literature

Known result: Seesaw identity for periods of theta lifts. Here the statement holds for two unitary
pairs whose kernels agree up to moderate factors for a spanning set of Fock polynomials. Both pairs
carry edge families (`IsEdgeFamily`), and the data are taken modulo an ideal. If finite sums of
periods of the lift are proportional to a fixed family of numbers at all real translates, then so
are those of the transposed lift. Source: S. Kudla, Seesaw dual reductive pairs, in Automorphic
forms of several variables (Katata 1983), Progr. Math. 46, Birkhäuser 1984, 244–268.

See also `Lib.Weil.Lift`.
-/

noncomputable section

namespace New.Exchange

open _root_.NumberField _root_.CompactlySupported _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']
  (l : InfinitePlace E → n → ℤ) (s : n → ℤˣ) {s' : n' → ℤˣ}

variable {l} {l' : InfinitePlace E → n' → ℤ} {s} (S : Space E n s) (T : Space E n' s')
  (a : ∀ (n : Type) [Fintype n], AutChar E)
  {𝔪 : Modulus E} (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)

variable {S T P Ψ} {I : Type*} (a : I → ∀ (n : Type) [Fintype n], AutChar E)
  (k : Bool → GInf E s → ℂ) (k' : Bool → GInf E s' → ℂ)

/-! ### Pairs with two separately given characters -/

section Pair

/-- The theta lift of forms of type `e` on `S` to forms of type `e'` on `T`, for characters
`a`, `b` (entering as a(det h) b(det g)⁻¹ for g on `S`, h on `T`) and the datum of the polynomial
`P` and the function `Ψ` modulo `𝔪`.
It is a chosen linear map (`formLift`) that equals the lift integral along an edge
(`New.Exchange.IsPairEdge.isArrow_lift`). -/
abbrev pairLift (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (e : GInf E s → ℂ) (e' : GInf E s' → ℂ) : S.Form e →ₗ[ℂ] T.Form e' :=
  formLift (pairThetaKer S T a b) e e'
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

/-- The transposed lift of forms of type `e'` on `T` to forms of type `e` on `S`, for the kernel
and the datum of `New.Exchange.pairLift`. No complex conjugation enters. It equals the integral
along an edge between the conjugate types (`New.Exchange.IsPairEdge.isArrow_swap`). -/
abbrev pairTransposedLift (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (e' : GInf E s' → ℂ) (e : GInf E s → ℂ) : T.Form e' →ₗ[ℂ] S.Form e :=
  formLift (pairThetaKer S T a b).swap e' e
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

/-- Characters `a i`, `b i` over one real edge: each `a i` has weight `γ` and each `b i` has weight
`γ'`, with some tame parts that may depend on `i`, and the types `e`, `e'` with the Fock vector of
`P` form an edge (`New.IsEdge`) for the weights `γ`, `γ'`. -/
def IsPairEdge (a b : I → AutChar E) (e : GInf E s → ℂ) (e' : GInf E s' → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) : Prop :=
  ∃ γ γ' : InfinitePlace E → ℤ,
    (∀ i : I, ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ, (a i).HasWeight γ ψ) ∧
    (∀ i : I, ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ, (b i).HasWeight γ' ψ) ∧
    IsEdge (realPairWeil γ γ') e e' (polyVector (realSigns E (homSigns s s')) P)

end Pair

/-! ### Lifts along an edge family -/

end New.Exchange

/-! ## Periods of two forms and the seesaw between lift and transposed lift -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.OneSquare
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# One square: up then down against down then up

The exchange identity `New.Exchange.exchange_identity` for the space `U₁ ⊕ U₂`, read as a statement
on theta lifts of forms from `U₁` to `U₂`: its kernels are products of kernels for `U₁` and `U₂`.

* `New.Exchange.pairTransposedLift_comp_pairLift_mul`,
  `New.Exchange.pairLift_comp_pairTransposedLift_mul`: the path up to `A` and down, and the path
  down to `A'` and up, transform by the tame character.
* `New.Exchange.IsSquare`: the conditions on the four pairs of a square.
* `New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul`: for four pairs with their own
  splitting characters, the two paths agree on matched functions up to the factor `κ / c`, where `κ`
  may be zero.
* `New.Exchange.one_square_identity_of_isEdgeFamily`: the case of two families of characters indexed
  by finite types, in the form of the relation `New.Exchange.SquareLaw`.

Notions from other files:
* `New.modDatum S T 𝔪 Ψ v`: the theta datum on `Hom(S, T)` with real part the Fock vector `v`, given
  by the function `Ψ` on matrices modulo `𝔪` at the places dividing `𝔪` and by the vacuum elsewhere.
  The point datum at `x` is the case `Ψ = Pi.single x 1`, the indicator function of `x`;
* `New.Fock.fockMoment N v` is `∫ (1 + ‖z‖) ^ N * |v z| dz`, the moment of order `N` of the Fock
  vector `v`;
* a type of forms on a space is a function on its real unitary group, which prescribes the
  behavior of a form at the infinite places;
* `New.AutChar E`: the continuous characters of `[U(1)]`, the norm-one ideles of `E` modulo those
  from `E`;
* `New.Exchange.pairLift`, `New.Exchange.pairTransposedLift`: the lift and the transposed lift;
* `New.Exchange.IsPairEdge a b e e' P`, an edge `e → e'`: each of the families of characters `a`,
  `b` has a fixed weight, and for these weights the types `e`, `e'` and the Fock vector of `P` are
  such that the theta integral lifts forms of type `e` to forms of type `e'`;
  `New.Exchange.IsEdgeFamily` asks this of one family of characters indexed by finite types;

## Relation to the literature

A transposed lift followed by a lift is a multiple, possibly zero, of a lift followed by a
transposed lift. For forms on two unitary groups, the theta liftings through a group `A` and through
a group `A'` of no larger rank agree on matched ramified data, up to the L-value constant of the
exchange theorem and a factor free of the twist that may be zero. This moves lifts past each other
in chains. The seesaw principle and a rank-one exchange of periods are known in the literature.
Related work: Kudla, Seesaw dual reductive pairs, 1984; Chan, Period identities of CM forms on
quaternion algebras, 2020; He, Compositions of theta correspondences, 2005.
-/

noncomputable section

namespace New.Exchange

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Space _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Rows _root_.NumberField

variable {E n n' n₁ n₂ : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}

/-! ### Point data and characters -/

/-! ### The kernels multiply -/

section Kernels

variable (A' : Space E n s) (A : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂)
  {𝔪 : Modulus E} (ν₀ γ b : AutChar E) {f₁ : G E s₁ → ℂ} {f₂ : G E s₂ → ℂ}

/-- The theta kernel of `(U₁ ⊕ U₂, A)` for the point datum at `x` with real part `w`, at
`(g₁ ⊕ g₂, h)`, times `f₁ g₁ * f₂ g₂ * ν₀ (det g₂)`. The characters `γ`, `b` of `[U(1)]` twist the
Weil representation in the kernel by `γ (det h) * (b (det (g₁ ⊕ g₂)))⁻¹`. -/
def upIntegrand (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ) (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing)
    (w : PairFock E (s₁ ⊕ᵥ s₂) s') (q : (G E s₁ × G E s₂) × G E s') : ℂ :=
  f₁ q.1.1 * f₂ q.1.2 * (ν₀.val q.1.2.det *
    pairTheta (U₁.sum U₂) A γ b (modDatum (U₁.sum U₂) A 𝔪 (Pi.single x 1) w) (G.sum q.1, q.2))

/-- The theta kernel of `(A', U₁ ⊕ U₂)` for the point datum at `y` with real part `w`, at
`(h, g₁ ⊕ g₂)`, times `f₁ g₁ * f₂ g₂ * ν₀ (det g₂)`. The characters `γ`, `b` of `[U(1)]` twist the
Weil representation in the kernel by `(γ (det h))⁻¹ * b (det (g₁ ⊕ g₂))`. -/
def downIntegrand (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ) (y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing)
    (w : PairFock E s (s₁ ⊕ᵥ s₂)) (q : (G E s₁ × G E s₂) × G E s) : ℂ :=
  f₁ q.1.1 * f₂ q.1.2 * (ν₀.val q.1.2.det *
    pairTheta A' (U₁.sum U₂) b γ (modDatum A' (U₁.sum U₂) 𝔪 (Pi.single y 1) w) (q.2, G.sum q.1))

end Kernels

section Edges

variable (A' : Space E n s) (A : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂)
  {I : Type*} {e : GInf E s' → ℂ} {e' : GInf E s → ℂ} {e₁ : GInf E s₁ → ℂ}
  {e₂ : GInf E s₂ → ℂ} {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : I → AutChar E}
  {P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
  {P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ}
  {P₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
  {P₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ}

variable (e e' e₁ e₂ a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' P₁ P₂ P₁' P₂') in
/-- A family of squares with the same real data. The corners are spaces `U₁`, `U₂`, `A`, `A'` with
signs `s₁`, `s₂`, `s'`, `s`, and `W = U₁ ⊕ U₂`. The pairs `(U₁, A)`, `(U₂, A)`, `(A', U₁)`,
`(A', U₂)` carry the characters `(a₁, b₁)`, `(a₂, b₂)`, `(b₁', a₁')`, `(b₂', a₂')`, which depend on
the member `i` of the family, and the polynomials `P₁`, `P₂`, `P₁'`, `P₂'`. For a character `α` of
`[U(1)]`, `α.baseChange` is the Hecke character `x ↦ α (x / x̄)`, and the splitting character of a
space of rank `m` that carries `α` is `α.spaceChar m = α.baseChange * υ⁻¹ ^ m`. -/
structure IsSquare (t : ℕ) (μ : InfinitePlace E → ℤ) (𝔪 : I → Modulus E) (ν : I → AutChar E)
    (χ : ∀ i : I, MulChar (𝔪 i).ResidueRing ℂ) : Prop where
  /-- `W` has as many negative signs as `A` and `A'` together. -/
  negCount_eq : negCount (s₁ ⊕ᵥ s₂) = negCount s' + negCount s
  /-- The ranks of `A` and `A'` differ by `2 t`. -/
  card_eq : card n' = card n + 2 * t
  /-- Half the rank of `W` exceeds the number of its negative signs. -/
  negCount_lt_half : 2 * negCount (s₁ ⊕ᵥ s₂) + 2 ≤ card (n₁ ⊕ n₂)
  /-- The weights are at least this excess. -/
  card_le_weight (τ : InfinitePlace E) : card (n₁ ⊕ n₂) ≤ 2 * μ τ + 2 * negCount (s₁ ⊕ᵥ s₂)
  /-- The character `ν i` of `[U(1)]` is tame of weight `μ` for `(𝔪 i, χ i)`. -/
  tame (i : I) : IsTameFor (𝔪 i) (ν i) μ (χ i)
  /-- The pair `(U₁, A)` is an edge `e₁ → e`. -/
  edge₁ : IsPairEdge a₁ b₁ e₁ e P₁
  /-- The pair `(U₂, A)` is an edge `ē₂ → ē`. -/
  edge₂ : IsPairEdge a₂ b₂ (star e₂) (star e) P₂
  /-- The pair `(A', U₁)` is an edge `ē' → ē₁`. -/
  edge₁' : IsPairEdge b₁' a₁' (star e') (star e₁) P₁'
  /-- The pair `(A', U₂)` is an edge `e' → e₂`. -/
  edge₂' : IsPairEdge b₂' a₂' e' e₂ P₂'
  /-- On the side of `A`, the splitting characters of `U₁`, `U₂` multiply to `ν̃⁻¹`, the inverse
  base change of `ν`. -/
  spaceChar_mul_up (i : I) : (a₁ i).spaceChar (card n₁) * (a₂ i).spaceChar (card n₂) =
    (ν i).baseChange⁻¹
  /-- So do those on the side of `A'`. -/
  spaceChar_mul_down (i : I) :
    (a₁' i).spaceChar (card n₁) * (a₂' i).spaceChar (card n₂) = (ν i).baseChange⁻¹
  /-- At `U₁`, the splitting characters of `A`, `A'` multiply to `ν̃⁻¹`. -/
  spaceChar_mul_first (i : I) : (b₁ i).spaceChar (card n') * (b₁' i).spaceChar (card n) =
    (ν i).baseChange⁻¹
  /-- So do those at `U₂`. -/
  spaceChar_mul_second (i : I) :
    (b₂ i).spaceChar (card n') * (b₂' i).spaceChar (card n) = (ν i).baseChange⁻¹

end Edges

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.OneExchange
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.IsLevel end GRHReadable.New.IsLevel
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# One exchange, and class sums at the level of a row stabilizer

The exchange identity compares class sums of theta kernels on a definite space `E^n` with integrals
over `[U(V')]`. For `W = E^b ⊕ W'` and an invariant datum it confines the twist to the kernel of
`(V', E^b)`, two spaces of equal rank. (`E^b` is the standard definite space with basis indexed by
`b`.) If `F` is invariant under a row stabilizer, the datum is a product for `z` in the stabilizer,
and the class sum at full level unfolds to the class sum of this product at the level of the
stabilizer.

## Main definitions and results

* `New.Rows.rowStabilizer`: the invertible A with the columns of 1 off e and w · φ(A) = w.
* `New.Rows.columnDatum`: the factor that depends only on the columns e.
* `New.Rows.columnDatum_mul_ite_eq_ite_mem_rowStabilizer`: for F left invariant under
  `New.Rows.rowStabilizer`, the function χ(det z) F(z⁻¹ y), cut down to z in the stabilizer, is a
  product.
* `New.Rows.integrable_and_mul_stdClassSum_eq_integral_mul`: from the exchange identity for matched
  data on `E^b ⊕ W'`, with the constant `c`: for an invariant datum `Ψ'`, `c` times the class sum
  of the kernel of `χ (det x'') Ψ' (x''⁻¹ x')` is the integral of the kernel of `(V', E^b)` with
  datum `χ ∘ det` times the kernel of `(V', W')` with datum `Ψ'`.
  `New.Rows.mul_stdClassSum_eq_integral_mul_modKernel` sums this over the classes of `U(E^b)`.
* `New.Rows.stdClassSum_rowStabilizer_eq`: a class sum at full level equals a class sum at the level
  of a row stabilizer, with a datum supported on matrices of a special shape.

Notions from other files:
* `New.AutChar`: an automorphic circle-valued character of U(1)(𝔸). `HasWeight` e ψ gives its
  exponents e at the infinite places and its tame parts ψ at the finite places.
* `New.modKernelStdSpace` W α β 𝔪 Ψ P g h: the theta kernel of the pair of W and the standard
  definite space, with the twisting characters α and β, the datum Ψ modulo 𝔪 and the polynomial P,
  at the adelic point g and at the point with real part 1 and finite part h.
* `New.stdLevel`: the level K₀, the stabilizer of the standard lattice.
* `New.Fock.polyVector` ε P: the Fock vector P(ζ(x)) exp(-|x|²/2), where ζ conjugates the
  coordinates of positive sign. For a pair with signs s and t, `homSigns` s t gives the products of
  the signs as those of the coordinates, and `realSigns` repeats them at every infinite place.
* `New.Modulus`: a modulus, a nonzero ideal 𝔪 of O_E prime to its complex conjugate, that is, never
  divisible by both w and w̄; `New.Modulus.ResidueRing` is the residue ring O_E/𝔪.
* `New.Exchange.IsTameFor`: `IsTameFor 𝔪 ν e χ` says that 𝔪 ≠ (1), that ν has weight e and that its
  tame part is ramified exactly at the places dividing 𝔪 and gives the character χ modulo 𝔪.
* `New.Rows.liftMod`: a chosen lift of g ∈ GL_n(O_E/𝔪) to K₀, with component 1 outside the places
  dividing 𝔪 and their conjugates.
* `New.Space` E n s: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸)
  with xᴴJx equal to diag(s) at the infinite places and 1 at the finite places.
* `New.G` E s: the adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places; `New.Gf` E n is G_f.

## Relation to the literature

See `New.OneLift.ComparisonOperator.FirstFactors`, `New.OneLift.ComparisonOperator.GluingMaps`
and `New.Determinant.Exchange.ExplicitMatching` for related work.
-/

noncomputable section

/-!
## The function χ(det z) F(z⁻¹ y) on a row stabilizer as a product

`New.inclMatrix R e` is the N × r matrix whose column j is the unit vector e j.
-/

section RowStabilizer

open _root_.GRHReadable.Matrix _root_.Matrix _root_.MulAction

namespace New.Rows

variable {R S r a c N : Type} [CommRing R] [CommRing S] [Fintype r] [DecidableEq r] [Fintype N]
  [DecidableEq N]

open scoped _root_.Classical in
/-- Let H = `rowStabilizer φ w e` be the group of the invertible A that have the columns of 1 off
the image of e and satisfy w · φ(A) = w, let F be left invariant under H, and let z be an N × N
matrix. Then `columnDatum` of the columns e of z, times F(y) if z has the columns of 1 off e and 0
otherwise, equals χ(det z) F(z⁻¹ y) if z lies in H, and 0 otherwise. -/
lemma columnDatum_mul_ite_eq_ite_mem_rowStabilizer (χ : MulChar R ℂ) (φ : R →+* S)
    (w : Matrix c N S) (e : r ↪ N) {F : Matrix N a R → ℂ}
    (hF : ∀ A ∈ rowStabilizer φ w e, ∀ y : Matrix N a R, F (A.val * y) = F y) (y : Matrix N a R)
    (z : Matrix N N R) :
    columnDatum χ φ w e (z.submatrix id e) * (if FixesColsOff e z then F y else 0) =
      if ∃ Z ∈ rowStabilizer φ w e, Z.val = z then χ z.det * F (z⁻¹ * y) else 0 := by
  -- On a matrix with the columns of `1` off `e`, the datum `columnDatum` can be read on the whole
  -- matrix.
  have h_datum (hz : FixesColsOff e z) :
      columnDatum χ φ w e (z.submatrix id e) = if w * z.map φ = w then χ z.det else 0 := by
    obtain ⟨u, rfl⟩ : ∃ u : Matrix N r R, z = 1 + u * (inclMatrix R e)ᵀ :=
      ⟨(z - 1) * inclMatrix R e, by
        linear_combination (norm := noncomm_ring [Matrix.mul_assoc]) hz⟩
    -- For `z = 1 + u * (inclMatrix R e)ᵀ`: the columns `e` and their minor on the rows `e`.
    have h_cols : (1 + u * (inclMatrix R e)ᵀ).submatrix id e = inclMatrix R e + u := by
      simp [← mul_inclMatrix, Matrix.add_mul, Matrix.mul_assoc, inclMatrix_transpose_mul_self]
    have h_det : ((inclMatrix R e + u).submatrix e id).det = (1 + u * (inclMatrix R e)ᵀ).det := by
      rw [← inclMatrix_transpose_mul, Matrix.mul_add, inclMatrix_transpose_mul_self,
        det_one_add_mul_comm]
    -- Both conditions on `w` say `w * u.map φ = 0`, as `(inclMatrix S e)ᵀ` cancels on the right.
    have h_w_cols : w * (inclMatrix R e + u).map φ = w * inclMatrix S e ↔ w * u.map φ = 0 := by
      simp [Matrix.map_add, map_inclMatrix, Matrix.mul_add]
    have h_w_all : w * (1 + u * (inclMatrix R e)ᵀ).map φ = w ↔ w * u.map φ = 0 := by
      simp [Matrix.map_add, map_inclMatrix, Matrix.mul_add, transpose_map, ← w.mul_assoc,
        (mul_left_injective_of_inv _ _ (inclMatrix_transpose_mul_self e)).eq_iff'
          (Matrix.zero_mul _)]
    simp only [columnDatum, h_cols, h_det, h_w_cols, h_w_all]
  have h_mem (Z : GL N R) :
      Z ∈ rowStabilizer φ w e ↔ FixesColsOff e Z.1 ∧ w * Z.1.map φ = w := .rfl
  split_ifs with h_fixes hz hz
  · obtain ⟨Z, hZ, rfl⟩ := hz
    have hF_inv : F (Z.val⁻¹ * y) = F y := by simpa [coe_units_inv] using hF Z⁻¹ (inv_mem hZ) y
    rw [h_datum h_fixes, ite_eq_left ((h_mem Z).1 hZ).right, hF_inv]
  · -- If `z` satisfies both conditions without being in the group, it is not invertible.
    have h_det (h_rows : w * z.map φ = w) : χ z.det = 0 := χ.map_nonunit fun h_unit ↦ by
      obtain ⟨Z, rfl⟩ := (isUnit_iff_isUnit_det z).2 h_unit
      exact hz ⟨Z, (h_mem Z).2 ⟨h_fixes, h_rows⟩, rfl⟩
    simp +contextual [h_datum h_fixes, h_det]
  · obtain ⟨Z, hZ, rfl⟩ := hz
    exact absurd ((h_mem Z).1 hZ).left h_fixes
  · exact mul_zero _

end New.Rows

end RowStabilizer

/-!
## Rapid decay of kernels, one exchange, and class sums at row stabilizers

`New.modKernel S T a b 𝔪 Ψ P` is the theta kernel of the pair `(S, T)` for a function `Ψ` on
matrices modulo `𝔪` and a polynomial `P`; `New.stdClassSum K` is the class sum of level `K` on the
standard definite space `stdSpace`.
-/

namespace New.Rows

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Ideal.Quotient _root_.GRHReadable.New.Exchange _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.GRHReadable.New.IsLevel _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Space

variable {E n b : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype b]
  [DecidableEq b]

/-- Let `V'` and `W'` be hermitian spaces, and let `F` on the adelic unitary group of `V'` be
automorphic, rapidly decreasing (`rapidFunctions`) and right invariant under the full level
`stdLevel`. Let `β'`, the character that twists the action of `U(V')` in the theta kernel of
`(V', W')`, have weight `wt` and trivial tame part (`HasWeight wt 1`); `a` is the other twist. In
the integral of `F` against the kernel over the quotient by rational points (`quotMeasure`), all
right translates `ψ (· γ)` of a datum `ψ` modulo `𝔪` by `γ` in `GL (𝒪 / 𝔪)` give the same value. So
their sum, read modulo a multiple `𝔪'` of `𝔪`, gives the number of the `γ` times the integral for
`ψ`. -/
lemma integral_mul_modKernel_sum_translates {s : n → ℤˣ} {t : b → ℤˣ} {𝔪 : Modulus E}
    (V' : Space E b t) (W' : Space E n s)
    {a β' : AutChar E} {wt : InfinitePlace E → ℤ} (hβ' : β'.HasWeight wt 1) {F : G E t → ℂ}
    (hF : F ∈ V'.rapidFunctions) (hF_level : HasLevel F (stdLevel E b)) {𝔪' : Modulus E}
    (h_le : 𝔪'.ideal ≤ 𝔪.ideal) (ψ : Matrix n b 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n × b) ℂ) (g : G E s) :
    ∫ x : G E t, F x * modKernel V' W' a β' 𝔪' (fun y : Matrix n b 𝔪'.ResidueRing ↦
        ∑ γ : GL b 𝔪.ResidueRing, ψ (y.map (factor h_le) * γ.1)) P x g ∂V'.quotMeasure =
      Fintype.card (GL b 𝔪.ResidueRing) *
        ∫ x : G E t, F x * modKernel V' W' a β' 𝔪 ψ P x g ∂V'.quotMeasure := by
  obtain ⟨hF_aut, hF_rapid⟩ := hF
  let I (ψ₀ : Matrix n b 𝔪.ResidueRing → ℂ) (x : G E t) : ℂ := F x * modKernel V' W' a β' 𝔪 ψ₀ P x g
  have I_cont : Continuous (I ψ) := hF_aut.continuous.mul (by fun_prop [modKernel])
  have I_rat : V'.Γ.FixesLeft (I ψ) := fun δ hδ x ↦
    congrArg₂ (· * ·) (hF_aut.rat_mul δ hδ x) ((pairThetaKer V' W' a β').theta_rat_mul δ hδ x)
  have I_rapid : V'.IsRapid (I ψ) := by
    simpa [I, Pi.mul_def, mul_comm, modKernel, pairTheta] using
      hF_rapid.mul ((pairThetaKer V' W' a β').isModerate _ g)
  -- The integrand for `ψ (· γ)` is that for `ψ`, translated by a lift of `γ`.
  have I_translate (γ : GL b 𝔪.ResidueRing) :
      I (fun y ↦ ψ (y * γ.1)) = fun x ↦ I ψ (x * (1, (liftMod γ).1)) := by
    have h_char : (β'.val (detFin t (liftMod γ).1) : ℂ) = 1 := by
      rw [hβ'.apply_det_eq_charOfTamePart (𝔪 := 𝔪) (by simp)]
      exact finprod_eq_one_of_forall_eq_one fun w ↦
        MulChar.one_apply (((isUnit_iff_isUnit_det _).1 (Units.isUnit _)).map _)
    ext x
    simp [I, modKernel_mul_stdLevel_left, h_char, hF_level _ (liftMod γ).2]
  have h_same (γ : GL b 𝔪.ResidueRing) :
      ∫ x, I (fun y ↦ ψ (y * γ.1)) x ∂V'.quotMeasure = ∫ x, I ψ x ∂V'.quotMeasure ∧
      Integrable (I fun y ↦ ψ (y * γ.1)) V'.quotMeasure := by
    simpa [I_translate, I_rapid.integrable I_cont] using
      V'.integral_comp_mul_right (1, (liftMod γ).1) I_rat I_cont
  calc _ = ∫ x, ∑ γ : GL b 𝔪.ResidueRing, I (fun y ↦ ψ (y * γ.1)) x ∂V'.quotMeasure := by
        simp [I, ← modKernel_factor h_le, ← Finset.sum_fn, ← modKernelBilin_apply, mul_sum]
    _ = _ := by simp [integral_finsetSum, h_same, I]

open scoped _root_.Classical in
omit [WeilData E] in
/-- The tower property of class sums. Let `f₀` be left invariant under the rational points `Γf` and
right invariant (`rightStabilizer`) under `levelOfSubgroup H`, the elements of the full level
`stdLevel` that reduce modulo `𝔪` into the subgroup `H`, and let `f`, of full level, be the sum of
the right translates of `f₀` by lifts of coset representatives of `H`. Then the class sum of `f₀` at
that level is the class sum of `f` at full level. -/
lemma stdClassSum_tower {𝔪 : Modulus E} (H : Subgroup (GL b 𝔪.ResidueRing)) {f f₀ : Gf E b → ℂ}
    (right_inv : stdLevel E b ≤ rightStabilizer f) (left_inv₀ : (stdSpace E b).Γf.FixesLeft f₀)
    (right_inv₀ : 𝔪.levelOfSubgroup H ≤ rightStabilizer f₀)
    (sum_eq : ∀ h : Gf E b, f h = ∑ q : GL b 𝔪.ResidueRing ⧸ H, f₀ (h * (liftMod q.out).1)) :
    stdClassSum (𝔪.levelOfSubgroup H) f₀ = stdClassSum (stdLevel E b) f := by
  refine .symm ?_
  calc _ = classIntegral (stdSpace E b).Γf (stdLevel E b) f :=
        (classIntegral_eq_classSum right_inv).symm
    _ = ∑ q : GL b 𝔪.ResidueRing ⧸ H, classIntegral (stdSpace E b).Γf (stdLevel E b) f₀ :=
      classIntegral_sum univ (fun _ ↦ .id ℂ) _
        (fun _ ↦ ⟨left_inv₀, isOpen_mono right_inv₀ isOpen⟩) sum_eq
    -- The number of cosets cancels the index of the level.
    _ = _ := by simp [classIntegral_eq_inv_smul_classSum left_inv₀ right_inv₀ le, Rat.smul_def,
        𝔪.stdLevelIndex_levelOfSubgroup, index_eq_card]

/-- Let `W` be a hermitian space with signs `s`, definite or not. The kernel of `(W, E^b)` is that
of a function `Ψ` on matrices modulo the ideal `𝔪` and a polynomial `P`; the automorphic characters
`α` and `β` twist the actions of `U(E^b)` and `U(W)`. Let `α` have exponents `γ` at the infinite
places, and let `δ` be a rational point of `U(E^b)`. The kernel at the adelic point `g` and the
finite point `δ h` is `∏ τ, (det δ) ^ (q - γ τ)`, with `q` the number of signs `-1`, times the
kernel at `(g, h)` of the polynomial obtained from `P` by `x_τ ↦ (δ⁻¹)ᵀ x_τ` in the columns of sign
`1` and `x_τ ↦ δ x_τ` in those of sign `-1`. -/
lemma modKernelStdSpace_stdEmbFin_mul {s : n → ℤˣ} {𝔪 : Modulus E} {α β : AutChar E}
    {γ : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hα : α.HasWeight γ ψ) (W : Space E n s)
    (Ψ : Matrix b n 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × b × n) ℂ)
    (δ : U (stdSpace E b).J) (g : G E s) (h : Gf E b) :
    modKernelStdSpace W α β 𝔪 Ψ P g (stdEmbFin δ * h) =
      (∏ τ : InfinitePlace E, Φ τ (δ : Matrix b b E).det ^ ((negCount s : ℤ) - γ τ)) *
        modKernelStdSpace W α β 𝔪 Ψ
          (signedRowSubst s (fun τ : InfinitePlace E ↦ (↑δ⁻¹ : Matrix b b E).map (Φ τ))
            (fun τ : InfinitePlace E ↦ (δ : Matrix b b E).map (Φ τ)) P) g h := by
  -- The kernel is invariant under the rational point `δ⁻¹`. It cancels the finite translation and
  -- leaves the real part `u` of `δ⁻¹`, which acts on the Fock vector alone.
  let T : Space E b 1 := stdSpace E b
  let u : GInf E (1 : b → ℤˣ) := (T.ratEmbed δ⁻¹).1
  let c : ℂ := ∏ τ : InfinitePlace E, Φ τ (δ : Matrix b b E).det ^ ((negCount s : ℤ) - γ τ)
  let Q : MvPolynomial (InfinitePlace E × b × n) ℂ :=
    signedRowSubst s (fun τ : InfinitePlace E ↦ (↑δ⁻¹ : Matrix b b E).map (Φ τ))
      (fun τ : InfinitePlace E ↦ (δ : Matrix b b E).map (Φ τ)) P
  have h_point : T.ratEmbed δ⁻¹ * (1, stdEmbFin δ * h) = (u, h) :=
    Prod.ext (by simp [u, T]) (by simp [T, embFin])
  have h_split : ((g, u, h) : G E s × G E _) = (g, 1, h) * (1, u, 1) := by simp [Prod.mul_def]
  have h_inv (f : 𝒮 (W.hom T)) :
      pairTheta W T α β f (g, 1, stdEmbFin δ * h) = pairTheta W T α β f (g, u, h) := by
    simpa [← h_point, pairTheta] using
      ((pairThetaKer W T α β).rat_mul (one_mem _) ⟨δ⁻¹, rfl⟩ g (1, stdEmbFin δ * h) f).symm
  calc modKernelStdSpace W α β 𝔪 Ψ P g (stdEmbFin δ * h)
      = pairTheta W T α β (modDatum W T 𝔪 Ψ (polyVector _ P)) (g, u, h) := h_inv _
    _ = pairTheta W T α β
          (modDatum W T 𝔪 Ψ (realPairWeil γ 0 (1, u) (polyVector _ P))) (g, 1, h) := by
        rw [h_split, pairTheta_mul, modDatum, modDatum, pairWeil_integrated_right α β (ha := hα) u]
    -- `u` substitutes in `P` and multiplies it by `c`, and the kernel is linear in the Fock vector.
    _ = c * modKernelStdSpace W α β 𝔪 Ψ Q g h := by
      rw [realPairWeil_ratEmbed_inv_polyVector]
      simp [modKernelStdSpace, modKernel, modDatum, pairTheta, T, c, Q]

/-- Consider the theta kernel `modKernelStdSpace` of a hermitian space `W` and the standard definite
space `E^b`, for a function `Ψ` on matrices modulo the ideal `𝔪`, a polynomial `P` and automorphic
characters `α`, `β` that twist the actions of `U(E^b)` and `U(W)`, at an adelic point `g` of `U(W)`.
Let `α` be tame for `𝔪` (`IsTameFor`): `𝔪 ≠ (1)`, `α` has exponents `γ` at the infinite places, and
its residue characters are nontrivial exactly at the primes dividing `𝔪`, with product `χ` on
`𝒪 / 𝔪`. Let the Fock vector of `P` be fixed by the real group of `E^b`. Then the kernel, as a
function of the finite point of `U(E^b)`, is left invariant under the rational points. -/
lemma fixesLeft_modKernelStdSpace {s : n → ℤˣ} {𝔪 : Modulus E} {α β : AutChar E}
    {γ : InfinitePlace E → ℤ} {χ : MulChar 𝔪.ResidueRing ℂ}
    {P : MvPolynomial (InfinitePlace E × b × n) ℂ} {g : G E s}
    {W : Space E n s} (hα : IsTameFor 𝔪 α γ χ)
    (hP : ∀ u : GInf E (1 : b → ℤˣ), realPairWeil (s := s) (s' := 1) γ 0 (1, u)
      (polyVector (realSigns E (homSigns s 1)) P) = polyVector (realSigns E (homSigns s 1)) P)
    (Ψ : Matrix b n 𝔪.ResidueRing → ℂ) :
    (stdSpace E b).Γf.FixesLeft (modKernelStdSpace W α β 𝔪 Ψ P g) := by
  rintro _ ⟨δ, rfl⟩ h
  obtain ⟨-, ψ, h_weight, -⟩ := hα
  -- Moving `h` by `δ` replaces `P` by `c • Q`, and `c • Q = P` by `hP` at the real part of `δ⁻¹`.
  let c : ℂ := ∏ τ : InfinitePlace E, Φ τ (δ : Matrix b b E).det ^ ((negCount s : ℤ) - γ τ)
  let Q : MvPolynomial (InfinitePlace E × b × n) ℂ :=
    signedRowSubst s (fun τ : InfinitePlace E ↦ (↑δ⁻¹ : Matrix b b E).map (Φ τ))
      (fun τ : InfinitePlace E ↦ (δ : Matrix b b E).map (Φ τ)) P
  have h_fixed : c • Q = P := polyVector_injective (ε := realSigns E (homSigns s 1)) <| by
    rw [map_smul, ← realPairWeil_ratEmbed_inv_polyVector, hP]
  calc modKernelStdSpace W α β 𝔪 Ψ P g (stdEmbFin δ * h)
      = c * modKernelStdSpace W α β 𝔪 Ψ Q g h :=
        modKernelStdSpace_stdEmbFin_mul h_weight W Ψ P δ g h
    _ = modKernelStdSpace W α β 𝔪 Ψ (c • Q) g h := by simp [← modKernelBilin_apply]
    _ = modKernelStdSpace W α β 𝔪 Ψ P g h := by rw [h_fixed]

end New.Rows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.FalseLifts.BottomOfTower
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.stdLevel end GRHReadable.New.stdLevel
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The bottom of the tower: from the block datum to all data

Let `O` be a descent pair with spaces `W` and `V`, and let `y` be a form on `V` whose descents to
`W` by the data `v_P ⊗ Ψ_bl ⊗ vac` vanish, where `v_P` is the Fock vector of a polynomial `P` and
`Ψ_bl` is the block datum. Suppose that the characters `χ_w` at the places of `Q` are not trivial
and that the hyperplane sums at the chosen places annihilate `y`. This file proves that the descents
vanish for all data that are the vacuum at the finite places other than the chosen places, the
places of `Q` and their conjugates (`DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate`). By
the descents of `y` we mean those of the matrix coefficient of `y` for a fixed linear form `u`.

It suffices to treat the indicator of a small class around each point `x`. If `x` has an integral
block ratio (`HasIntegralBlockRatio`) at every place of `O`, the mean of the translates of this
indicator under the level group is a multiple of a translate of `Ψ_bl` under `U(W)`. Otherwise an
annihilating row at a place where `x` has no integral block ratio gives integral elements `h_v`
(`rowShear`) that fix the components of `x` at the places of `O` and whose sum annihilates `y`.
Classes are taken modulo `i!` (`factorialIdele`) for large `i`, and the mean is taken over the
finitely many translates under the whole level group.

The pair `O` carries two families of split finite places, the chosen places and the places of `Q`,
indexed by `O.ChosenIndex` and `O.TwistIndex`. The family `O.placeAt` lists all these places, and
`O.places` is their set. The pair also carries the space `W = O.W` of rank `r`, an embedding
`O.incl : r ↪ n` and the residue characters `χ_w = O.tamePart w`. The space `V` is `stdSpace E n`,
and `O.FormV` are the forms on `V` of the level of `O`. The level group `O.levelGroup` consists of
the elements of the maximal level whose reductions fix `(1, 0)ᵀ` at the chosen places and are block
lower triangular at the places of `Q`. For an `n × r` matrix `x` we write `x'` for the square block
of the rows `O.incl` and `x''` for the block of the other rows.

The field `E` is CM and carries Weil data (`WeilData E`): a purely imaginary element, a finite idele
and a splitting character, from which the Weil representation is defined.

Notions from other files:
* `New.Space.lift` for the swapped kernel goes from `U(V)` to `U(W)`; the descent of `y` is the
  conjugate of this lift of the conjugate of `y`.
* `New.Space.schrodingerOp`: for a set `S` of split places, `schrodingerOp V S Ψ f` is the vector of
  the Weil representation with the function `Ψ` of finite adelic vectors above `S` and `f`
  elsewhere; `New.Space.integrated` sets the component at infinity, and `New.Space.vacElem` is the
  vacuum.
* `New.cosetIndicator`: `cosetIndicator S t z` is the indicator function of the `x` such that
  `t⁻¹ (x - z)` is integral at every place of `S`.
* `New.DescentPair.blockDatum` is the vector `Ψ_bl ⊗ vac`. The function `Ψ_bl` of a finite adelic
  `n × r` matrix `x` is `∏_{w ∈ Q} χ_w(det x' mod w)` if `x` is integral at all places of `O` and
  `≡ (1, 0)ᵀ` (`New.inclMatrix`) at the chosen places, and `0` otherwise.
* `New.DescentPair.formAction` is the action `s̄ y` on forms of the product of the groups `GL r`
  over the residue fields of the chosen places.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.Valued _root_.GRHReadable.New.Space _root_.GRHReadable.New.stdLevel _root_.GRHReadable.New.Gf _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Rows _root_.Filter

namespace DescentPair

variable {E r n : Type} [Field E] [CMType E]

variable [DecidableEq n]

variable [Fintype n]

variable (E r n) in
/-- The action `x ↦ h x` of the finite adelic points of `U(V)` on finite adelic `n × r` matrices. -/
def leftMul : Representation (𝔸f E) (Gf E n) (n × r → 𝔸f E) where
  toFun h :=
    { toFun x := matrixToVec ((h : Matrix n n (𝔸f E)) * vecToMatrix x)
      map_add' x y := congrArg matrixToVec (Matrix.mul_add _ (vecToMatrix x) (vecToMatrix y))
      map_smul' c x := congrArg matrixToVec (Matrix.mul_smul _ c (vecToMatrix x)) }
  map_one' := LinearMap.ext fun x ↦ congrArg matrixToVec (vecToMatrix x).one_mul
  map_mul' h k := LinearMap.ext fun x ↦ congrArg matrixToVec
    (Matrix.mul_assoc (h : Matrix n n (𝔸f E)) (k : Matrix n n (𝔸f E)) (vecToMatrix x))

variable [Fintype r] [DecidableEq r] {O : DescentPair E r n}

/-- The function `Ψ_bl(· A)`: the block datum of `O` as a function of an adelic `n × r` matrix,
translated on the right by `A`. -/
def translatedBlockFn (O : DescentPair E r n) (A : Gf E r) (x : n × r → 𝔸f E) : ℂ :=
  residueDatum O.placeAt O.residueBlockDatum (matrixToVec (vecToMatrix x * (A : Matrix r r (𝔸f E))))

/-- The complex conjugate of the matrix coefficient `algFormCoeff 1 u y` of a form `y` on `V`, for a
linear functional `u` on the weight space, is automorphic on `U(V)`. -/
lemma isAutomorphic_star_algFormCoeff (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ) (y : O.FormV) :
    (stdSpace E n).IsAutomorphic (star (algFormCoeff 1 u y.val)) :=
  (isAutomorphic_algFormCoeff y.val).conj

variable [WeilData E] (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
  (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs)

/-- The conjugate of the value at `g` of the descent of the matrix coefficient `u` of a form `y` by
the datum `v_P ⊗ Ψ ⊗ vac`, where `v_P` is the Fock vector of the polynomial `P`. It is linear in
`Ψ` and conjugate linear in `y`; below it is written `B(Ψ, y)`. -/
def descentPairing : ((n × r → 𝔸f E) → ℂ) →ₗ[ℂ] O.FormV →ₗ⋆[ℂ] ℂ :=
  let datum : ((n × r → 𝔸f E) → ℂ) →ₗ[ℂ] 𝒮 (O.W.hom (stdSpace E n)) :=
    ((O.W.hom (stdSpace E n)).integrated (polyVector (realSigns E (homSigns O.signs 1)) P) ∘L
      .apply ℂ (𝒮 (O.W.hom (stdSpace E n))) (vacElem (O.W.hom (stdSpace E n)))).toLinearMap ∘ₗ
      schrodingerOp (O.W.hom (stdSpace E n)) O.places
  let coeff : O.FormV →ₗ⋆[ℂ] (stdSpace E n).rapidFunctions.toSubmodule :=
    .codRestrict (stdSpace E n).rapidFunctions.toSubmodule
      ((starLinearEquiv ℂ).toLinearMap ∘ₛₗ (algFormCoeff 1 u).domRestrict _)
      fun y : O.FormV ↦ (isAutomorphic_star_algFormCoeff u y).mem_rapidFunctions fun _ _ ↦ rfl
  (((pairThetaKer O.W (stdSpace E n) O.charW 1).swap.liftBilin ∘ₗ datum).compr₂ (.proj g)).compl₂
    coeff

/-- The descent to `W` of the matrix coefficient `u` of the form `y` by the datum
`v_P ⊗ Ψ_bl ⊗ vac` vanishes, where `Ψ_bl ⊗ vac` is the block datum `O.blockDatum`. -/
def BlockDescentVanishes (y : O.FormV) : Prop :=
  lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
    (integrated (O.W.hom (stdSpace E n)) (polyVector (realSigns E (homSigns O.signs 1)) P)
      O.blockDatum.val) (star (algFormCoeff 1 u y.val)) = 0

end DescentPair

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Link
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Links of isometries, the link isometry Υ_γ, and invariance under `besselU`

Let `γ` be an isometry of the form `T.splitGram`, which is made of `ϱ` hyperbolic planes and a
middle space with Gram matrix `T`. Let `A` be the span of the first `ϱ` basis vectors, and let
`New.frameImage γ` be the image of the frame `(e₁, …, e_ϱ, z)`. The link of `γ` is the set of pairs
of middle coordinates of `t` and `γ⁻¹ t`, for `t` orthogonal to `A` and `γ A`.

A filling `S` over a CM field `E` provides a prime `N = S.N`. Its middle space is `X₀ ⊥ E z_N`,
where `X₀` has an orthonormal basis indexed by `𝔰.κ` and `z = z_N` has the norm `-N`. The positive
space `X₀ ⊥ E z⁺` has the same coordinates, and `z⁺` has the norm `N`. After an exchange of the
`z_N`-coordinates of the two members of each pair (`linkSource`, `linkTarget`), the link is the
graph of an isometry `Υ_γ` (`linkIsometry`) of the positive space. The quantity `termDisc γ`
vanishes if and only if the spans of the frame and of its image under `γ` share a nonzero vector.

## Main definitions and results

* `New.Filling.link_inv_mul_mul_of_mem_besselU`,
  `New.Filling.frameDisc_frameGram_inv_mul_mul_of_mem_besselU`: the link and `New.frameDisc` are
  unchanged under `γ ↦ u⁻¹ γ u'` with `u`, `u'` in `besselU`.
* `New.NormOnePairOccursFrom.besselU_mul`, `New.NormOnePairOccursFrom.inv`: the norm-one pair
  condition is preserved by left multiplication by `besselU` and by inversion. With the invariance
  of the minors and of `termDisc`, this makes the cells stable (`New.Filling.isStable_hasCellRank`).
* `New.Filling.frameDisc_weylElem_mul`, `New.Filling.link_weylElem_mul_eq_iff`: values on the big
  cell, at `weylElem 𝔰.ϱ p * σ` with `σ` an isometry of the middle space. There the link determines
  `σ`.
* `New.Filling.linkIsometry`, `New.Filling.mem_link_iff_linkIsometry`: the isometry `Υ_γ`, and the
  link as its graph.
* `New.Filling.linkIsometry_frameImage_mulVec`, `New.Filling.mul_dotProduct_comp_indexX₀_eq_sub`:
  the link on combinations of the second frame, and the norm identity that follows.
* `New.Filling.termDisc_eq_zero_iff`: the criterion for the vanishing of `termDisc γ`.

Notions from other files:
* `New.Shape.Form.splitGram`: the Gram matrix of `ϱ` hyperbolic planes and a middle space with Gram
  matrix `T`. The basis is `e₁, …, e_ϱ`, the middle vectors, `e*₁, …, e*_ϱ` (indices `New.eStar`).
* `New.Shape.Form.besselU`: the isometries that are block upper unitriangular for this basis.
* `New.Shape.Form.frameGram`: the `(ϱ + 1) × (ϱ + 1)` matrix of the products `h(f_j, γ f_l)` of the
  frame `f` with its image under `γ`, where `h` is the form `T.splitGram`.
* `New.Filling`: arithmetic data over a CM field `E`, among them the prime `S.N`. The matrix
  `S.ratMiddle E` is the Gram matrix of `X₀ ⊥ E z_N`, `S.ratGram` is its `splitGram`, `S.G E` is the
  group of isometries of `S.ratGram`, and `S.frameProducts γ` is the frame Gram matrix of `γ`.
* `New.frameDisc`: for a matrix of size `ϱ + 1` with leading minors `D_l`, the quantity
  `|D_{ϱ+1}|² - N² |D_ϱ|²`. Its value at `S.N` and the frame Gram matrix of `γ` is
  `New.Filling.termDisc γ`.
* `New.NormOnePairOccursFrom j γ`, the condition that a norm-one pair occurs from `j`: there is a
  `c` with `c c̄ = 1` such that, for every frame index `a ≥ j` (counted from `0`), the flags of `f`
  and `γ f` share a vector with leading coefficients `c` and `1` at `a`.
-/

noncomputable section

/-!
## Invariance of links and cells under the unipotent group

A vector `t` is orthogonal to `A` and `γ A` iff the coordinates at the `e*_a` of `t` and `γ⁻¹ t`
vanish. This describes the link in coordinates and gives its invariance under `besselU`.
-/

/-!
## The link as an isometry

The middle form is that of `X₀ ⊥ E z_N`, where `z_N` has the norm `-N`.

A vector `y` orthogonal to `A` and `γ A` gives two classes in `A^⊥ / A = X₀ ⊥ E z_N`, those of `y`
and of `γ⁻¹ y`.
-/

section LinkIsometry

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Fin _root_.Matrix.Fin _root_.Sum _root_.GRHReadable.Function _root_.Function

namespace New

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-! ### The rank of the link and the link isometry -/

/-- The map `y ↦ y₀ + λ z⁺` on `(A + γ A)^⊥`, where `y₀` is the `X₀`-part of `y` and `λ` is the
`z_N`-coordinate of `γ⁻¹ y`. -/
def perpToPositive (γ : S.G E) : isotropicPerp γ →ₗ[E] (𝔰.MiddleIndex → E) :=
  (linkSource E 𝔰 ∘ₗ (linkMatrix γ).mulVecLin).domRestrict (isotropicPerp γ)

/-! ### The link on the second frame, and the vanishing of `termDisc` -/

end Filling

end New

end LinkIsometry

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.CutoffIntegral
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Bessel kernel and the integral of a class cutoff over the real unipotent group

This file proves that the kernel `New.Filling.besselKernel`, the tensor
`besselFn(y) ⊗ besselFn(γ⁻¹ y)^*` of Bessel functions at the infinite places, is continuous.
It bounds the amplitude `New.Filling.amplitude` by the integral of the norms
`New.Filling.amplitudeMajorant`. It then computes the integral of a class cutoff
`S.classCutoff c` over the real unipotent group as `S.unipotentCovolume`. The group is unfolded
one coordinate at a time (`New.Filling.rowCoords`). The integral is then a product of covolumes of
explicit lattices.

## Main definitions and results

* `New.Filling.enorm_amplitude_le`: the norm of the amplitude
  `∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` is at most the integral of the norm of its integrand.
* `New.Filling.lintegral_classCutoff_eq_unipotentCovolume`: let `E` contain a primitive 5040th
  root of unity and let `S` be admissible. For every class `c` and archimedean point `y`, the
  integral of the cutoff `u ↦ S.classCutoff c (u y)` over the real unipotent group 𝖴_∞, for the
  product of the Haar measures `New.Shape.besselHaar`, is the number `S.unipotentCovolume`.

Notions from other files:
* `New.Filling.besselFn`: for a tuple `i` of coordinates (`New.Filling.BesselCoord`), the product
  over the places `v` of the `i v`-th coordinate of `W side (y v)`.
* `New.Filling.M`, `New.Filling.classUnipotent`: the level M = p₀ p₁, the product of the two primes
  `S.levelPrime`; the rational points u of 𝖴 with h_c⁻¹ u h_c in the principal congruence
  subgroup K(M).
* `New.Shape.Form.besselU`, `New.Shape.Form.besselS`: the group 𝖴 of block upper unitriangular
  isometries, and the Bessel subgroup, which 𝖴 generates together with the unitary group of the
  standard form on κ.
* `New.Filling.IsAdmissible`: the standing hypotheses. The level `sourceLevel` is the preimage of
  K(M), `reduction` is onto, and size inequalities hold between b, M and ϖ, κ_v, N, the second
  moments, the number of Bessel coordinates, an index and the constant `scaledSiegelConst`.
* `New.Filling.unipotentCovolume`: an explicit positive number built from M, N, |κ|, ϱ, the
  discriminant of E and the scales of the frame at the infinite places.
-/

/-!
## Continuity of the Bessel kernel and the bound of an amplitude

First facts on the kernel `New.Filling.besselKernel`, the tensor `besselFn(y) ⊗ besselFn(γ⁻¹ y)^*`
of Bessel functions at the infinite places. The amplitude `New.Filling.amplitude`, its integral
against the cutoffs `New.Filling.classCutoff`, is bounded by the integral of the norms
`New.Filling.amplitudeMajorant` (`New.Filling.enorm_amplitude_le`).
-/

/-!
## Integral of a class cutoff over the real unipotent group

`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` computes the covolume of the arithmetic
unipotent group `S.classUnipotent c` of a class `c` in the real unipotent group (a copy of
`New.Shape.Form.besselU` at each infinite place, with the Haar measure `New.Shape.besselHaar`): the
cutoff `S.classCutoff c`, whose translates under `S.classUnipotent c` sum to `1`, has integral
`S.unipotentCovolume`.

The group is unfolded one coordinate at a time by `New.Filling.existsUnique_mul_mem_box`. The basis
is e_a, the middle block, e*_a (`New.Shape.BesselIndex`); the coordinates of a unipotent element are
the free entries of each row e_a (positions `New.RealPlace.IsFreeEntry`) and the imaginary part of
its entry at e*_a. Each coordinate is additive once the earlier ones vanish; the integral is then a
product of covolumes of explicit lattices.
-/

section UnipotentCovolume

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.RealPlace _root_.Sum _root_.ENNReal _root_.GRHReadable.Function _root_.Function _root_.Fintype

attribute [local simp] BesselIndex.level frameScaleSq

attribute [local grind] IsFreeEntry

section Coordinates

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- The coordinates of a point `u` of the real unipotent group 𝖴_∞, grouped by rows: for each row
e_a, its free entries (`freeRowCoords`) and the imaginary parts of its entry at e*_a
(`imRowCoords`), at all infinite places. -/
def rowCoords (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :
    (∀ a : Fin 𝔰.ϱ, {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ) ×
      (Fin 𝔰.ϱ → InfinitePlace E → ℝ) :=
  (freeRowCoords u, imRowCoords u)

end Coordinates

end New.Filling

end UnipotentCovolume
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.FixedLines
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Groups that fix given vectors at chosen places have a small mass integral

Let `S` be an admissible filling with base `b = S.b`, and `T` a finite set of finite places of `E`
stable under conjugation. The product `LocProd T` of the completions at `T` is read as one ring,
with integers `R` (`New.Floors.IntegralPlace`), and `F` is a filling datum on it, of modulus
`g = F.levelUnit`. An `F.IntermediateGroup` is a group `Z` with `K(g) ≤ Z ≤ K`, for the integral
unitary group `K` and its congruence subgroup `K(g)` (both `New.unitaryLevel`). `F.groupMeasure` is
a Haar measure on the unitary group, and `F.massIntegral Z` is the mass integral, the number ∫ |∫_Z
χ_g(y x y⁻¹) dy|² dx, where χ_g is `New.Floors.IntegralPlace.extendedBesselChar g`.

* `New.Filling.volume_integers_diff_intUnits_le`: at the chosen places and their conjugates
  (`New.Filling.chosenPlacesAndConj`), few integers are not units.
* `New.Filling.IsFillingData.exists_intermediateGroup_one_place`: for one place `w`, some group `Z`
  contains the elements that fix the given vectors, and `F.massIntegral Z / F.groupMeasure Z` is
  smaller than `F.massIntegral K / F.groupMeasure K` by at least the factor `b ^ (6 * 𝔰.k)` (for no
  place, the factor is `1`). Here `𝔰.k` is the rank of the block `X₀` of the shape `𝔰`. The proof
  takes the stabiliser of the vector at `w`, which has large index in `K`.
* `New.Filling.IsFillingData.exists_intermediateGroup_places`: for several places, take the product;
  the factors multiply. The places of `T` are cut into the fibres `New.Filling.placeFiber` of a map
  `blk`; `New.Filling.evalFiber` and `New.Filling.toFibers` restrict elements of `LocProd T` and
  unitary matrices to the fibres.

Notions from other files:
* `New.Filling`: `S.levelPrime 0` and `S.levelPrime 1` are the level primes `p₀` and `p₁`,
  `S.chosenPlaces i` is the finite set of chosen places of norm `pᵢ`, and `S.ideleM` is the level
  `M = p₀ p₁` as a finite idele.
* `New.Filling.IsFillingData`: `F` is a large lattice datum on `LocProd T` whose modulus is the
  component of `M` at `T` and whose character is `S.charOnPlaces T`.
* `New.Filling.latticeStabilizer`: the integral elements of the finite adelic unitary group;
  `S.reduction` reduces them modulo the chosen places, `S.toPlaces T` takes components at `T`.
* `New.Filling.vectorFixer`: for a chosen place `w` and `d = (ε, v)`, the elements of `S.ResidueGL`
  (the product of the general linear groups over the residue fields) that fix the vector of the span
  of the frame with coordinates `v ≠ 0`, modulo `w` if `ε` is false and modulo its conjugate if `ε`
  is true; `S.fixer Sg d` is the intersection of these groups over `w ∈ Sg`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.GRHReadable.New.Floors _root_.ENNReal _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Pi _root_.Finset.Pi _root_.MeasureTheory.Pi _root_.GRHReadable.New.Floors.IntegralPlace

/-! ### Restriction to the fibres of a map on places -/

section Groups

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E]

/-- The map from the unitary group over the completions at `T` to the product of the unitary groups
over the fibres of `blk`, given by the projections `evalFiber T blk i` on matrix entries. -/
noncomputable def toFibers (S : Filling E 𝔰) (T : Finset (FinPlace E)) [fT : T.StarStable]
    {ι : Type} [DecidableEq ι] (blk : FinPlace E → ι)
    [∀ i : ι, (placeFiber T blk i).StarStable] :
    U (S.latticeMiddle (LocProd T)).splitGram →*
      ∀ i : ι, U (S.latticeMiddle (LocProd (placeFiber T blk i))).splitGram :=
  MonoidHom.pi fun i : ι ↦
    U.map (evalFiber T blk i) (fun _ ↦ rfl) (S.map_splitGram_latticeMiddle (evalFiber T blk i))

end Groups

/-! ### Several places -/

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.SiegelTopBound
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
namespace GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData end GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Siegel's formula as an upper bound, and domination of class sums by the density at the last entry

Finite-place estimate of the filling theorem: global sums are bounded by integrals over the product
of the completions at a finite set `T` of places, stable under conjugation.

* `New.Filling.adelicFrequency`, `New.Filling.localFrequency`: passage between skew-adjoint
  frequencies at `T` and self-adjoint finite adeles, through multiplication by `-ϖ⁻¹` and `-ϖ`,
  where `ϖ = S.deltaE` generates the different.
* `New.Filling.normDensity_indicator_eq_mul`: the density of a test function that is `Ψ` at `T` and
  the indicator of the lattice off `T` splits into an integral of Gauss sums of the lattice and the
  density of `Ψ` at `T`.
* `New.Filling.IsFillingData.enorm_normDensity_le_mul_lintegral_normFiberMeasure`: this density is
  at most `1 + b⁻⁶` times the volume of the lattice times the integral of `Ψ` over the sphere of `β`
  at `T`.
* `New.Filling.IsFillingData.siegel_sum_le_lintegral_sphere`: Siegel's formula bounds the sum of a
  step function over rational points with last entry `t` by a constant times its integral over the
  sphere of `t`.
* `New.Filling.IsFillingData.exists_step_sum_fiberPairing`: for any matrix `R`, the positive part of
  the real part of the sum of the fiber pairings against `R` is, on the top quadric, the restriction
  of a compactly supported invariant step function.
* `New.Filling.IsFillingData.sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity`: the squared
  norms of class sums with one last entry `t` are bounded by `(1 + b⁻⁶) * S.scaledSiegelConst` times
  archimedean densities and densities at `T`, divided by the normalized mass.

The `IsFillingData` results assume `S` admissible, `S.ideleM⁻¹` integral off `T` and `F` filling
data. Conventions: `Φ v` is the embedding of the CM type at `v`. The last entry of `γ` is the
product of the last frame vector with its image under `γ`.

Notions from other files:
* `New.Floors.IntegralPlace`: A structure on `LocProd T`, the product of the completions at `T`: an
  open compact self-dual subring `R` of volume one, a character `ψ`, a trace-one element `τ`, a skew
  unit and the modulus `modulus`.
* `New.Filling.IsAdmissible`: The standing hypotheses: `sourceLevel` is the preimage of K(M),
  `reduction` is onto, and size inequalities hold between b and ϖ, κ_v, N, `besselDegree`, the
  second moments, the number of Bessel coordinates, an index and the mass.
* `New.Filling.latticeStabilizer`: The group `K` of integral points of the finite adelic unitary
  group; `New.Floors.PlaceData.congruenceSubgroup` is the group `K(M)` at `T`, the kernel of
  reduction modulo `M`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Filling


open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.GRHReadable.NNReal _root_.NNReal _root_.Fintype _root_.Filter _root_.Topology _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.OpenAddSubgroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Complex _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData _root_.ComplexOrder

section

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [T.StarStable]

variable (S T) in
/-- The finite idele `π = S.piN`, with `π π̄ = N`, read at the places of `T`. -/
noncomputable abbrev piNAt : (LocProd T)ˣ := S.piN.map (evalPlaces T)

end

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Data
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The data of a term and of a pair of terms

The lattice `L_γ` of a term, the common lattice `L₁₂` of two terms, the gauge `𝗀*` with the factor
due to the level, the size of a term, and the terms and pairs that are counted.

We write `X₀` for the definite hermitian space with coordinates `𝔰.κ`, and `z` for the vector that
spans the rest of the middle part.

Here a term is a rational element `γ`, taken with two classes `c` and `c'`, `A` is the span of
`e₁, …, e_ϱ`, `Λ` is the lattice of the class `c`, `M = S.M` is the level and `f` is the number of
infinite places. A term in the cell `j` has `rk A / (A ∩ γ A) = min ϱ j`.

Notions from other files:
* `S.classCoordX₀ c`: the matrix of a basis of `X₀` in the coordinates of `Λ`; it is orthonormal
  for the Gram matrix `S.latticeMiddle` of the middle part of `Λ`.
* `S.translateByClassReps c c' γ`: the adelic element `h_c⁻¹ γ h_c'`, where `h_c` represents `c`.
* `S.HasCellRank j γ`: `γ` lies in the cell `j ≤ ϱ + 1`; there is at most one such `j`.
* `New.link γ`: the pairs of middle coordinates (in `X₀ ⊕ E z`) of `t` and `γ⁻¹ t`, for `t`
  orthogonal to `A` and `γ A`. `New.commonLink γ γ'`: the vectors `x` of `X₀` such that some pair
  `(x, y)` lies in both links, with `x` and `y` orthogonal to `z`.
* `S.maxGauge j c c' γ`: the larger of the gauge `𝗀♯` and `Nm 𝗀`, for a term in the cell `j`.
-/

noncomputable section

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Pointwise

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} (S : Filling E 𝔰)
  (j : Fin (𝔰.ϱ + 2)) (c c' : S.Classes) (γ γ' : S.G E)

/-- The near representatives of `T` over the block `(c, s, c')`, that is, with `h_c⁻¹ γ h_c'`
integral and of reduction `s`; there are none unless `s` agrees. -/
def nearRepresentativesOver (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    Set (S.G E) :=
  {γ : S.G E | γ ∈ T ∩ S.termsOver c s c' ∧ S.Agrees s ∧ S.IsNearRepresentativeAtCellRank c c' γ}

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.SchurTest
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Schur's test: Cauchy–Schwarz and integration in stages

The amplitude majorant of a term is bounded by Cauchy–Schwarz with a weight that is inverted when
the two frames are exchanged. The resulting integrals are bounded by a mean over the unipotent
elements that fix the frame. The frame is the list of basis vectors e₁, …, e_ϱ, z of the hermitian
space: one isotropic vector from each hyperbolic plane and the vector z of negative norm.

## Main definitions and results

* `New.Filling.boxCutoff`: the cutoff restricted to the set `New.Filling.boxedPoints`.
* `New.Filling.besselCutNormSq`: the squared norm of the cut Bessel function.
* `New.Filling.amplitudeMajorant_sq_le`: Cauchy–Schwarz with the weight `New.Filling.schurWeight`, a
  boxed cutoff times powers of `New.volumeRatio`, bounds the square of
  `New.Filling.amplitudeMajorant` by a product of two integrals `New.Filling.schurIntegral`.
* `New.Filling.lintegral_boxCutoff_le_of_average`: integration in stages.

Notions from other files:
* `New.Filling.classCutoff`: the cutoff of a class at the infinite places.
* `besselU0`: the unipotent elements that fix the frame; `classUnipotent₀ c` is the group of
  rational such elements in the class `c`.
-/

noncomputable section

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup

namespace New.Filling

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

/-- The weight of Schur's test for the class `c` and the rational element `γ`: the product over the
places `v` of `ν_v ^ (-(k + i))`, where `ν_v` is the ratio of the volumes of the projections of
the frame of `γ` and of the standard frame to the negative space of `y v`, times the boxed cutoff of
`c` at `γ⁻¹ y`. The natural number `i`, the shift, only changes this exponent. -/
def schurWeight (S : Filling E 𝔰) (c : S.Classes) (γ : S.G E) (i : ℕ)
    (y : NumberField.InfinitePlace E → 𝔰.G₁) : ENNReal :=
  S.boxCutoff c ((S.ratToInf γ)⁻¹ * y) *
    ∏ v : NumberField.InfinitePlace E,
      ENNReal.ofReal ((volumeRatio (S.ratToInf γ v) (y v))⁻¹ ^ (𝔰.k + i))

/-- One of the two factors that the Cauchy–Schwarz inequality gives in Schur's test: the integral
of the boxed cutoff of `c`, the squared norm of the cut Bessel function and the weight for `c'`
and `γ` with shift `i`. -/
def schurIntegral (S : Filling E 𝔰) (c c' : S.Classes) (γ : S.G E) (i : ℕ) : ENNReal :=
  ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁,
    S.boxCutoff c y * S.besselCutNormSq y * S.schurWeight c' γ i y

end New.Filling

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Size
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The orbit bound: a bound for a block of amplitudes; the second moment of a set of terms

Let `S : New.Filling E 𝔰` be filling data. The block `New.Filling.amplitudeSum S side T c s c'` is
the sum of the amplitudes of the rational elements of `T` that lie over the classes `c`, `c'` with
reduction `s` in `New.Filling.ResidueGL S`. The argument `side : New.FullOrCut` selects the full or
the cut Bessel functions. Write `ν` for `New.Filling.unipotentCovolume S`, the covolume of the
unipotent group of a class, `d₁` for `New.Filling.identitySecondMoment S` and `b` for the size
parameter `S.b ≥ 1`. The file defines the second moment of a family of blocks and proves that its
square root is subadditive. Its main result bounds the norm of a single block by ν times the sum of
the orbit bounds of the near orbits.

## Main definitions and results

* `New.Filling.secondMoment A Ω`: for a family of blocks `A c s c'`, the sum of the squared norms of
  the blocks with `s ∈ Ω`, divided by `ν²`.
* `New.Filling.secondMoment_sub_cut_le`: the second moment of the difference between the blocks of
  `U` and those for the cut functions is at most `b⁻⁴⁰` times `identitySecondMoment`.
* `New.Filling.enorm_integral_besselKernel_le`: the bound for one term on the open cell, from the
  bound `New.BesselSystem.enorm_integral_pairKernel_cut_le` for a family of real points.
* `New.Filling.enorm_amplitudeSum_le_orbitBound_top`: the bound for a block when
  `New.Filling.termDisc` vanishes nowhere on `T`; it rests on a change of weight
  (`New.Filling.hasSum_amplitudeSum_of_cutoff`) and the bound for one term.
* `New.Filling.enorm_amplitudeSum_le_orbitBound`: one bound for a stable set of terms of one cell
  rank `j` (`New.Filling.HasCellRank`), none of cell rank `0` over the block. Terms with large
  `New.Filling.termDiscNorm` use the open cell, the others are summed by
  `New.Filling.tsum_amplitudeMajorant_orbit_le`.
* `New.Filling.enorm_amplitudeSum_le_tsum_termSize`: a cut block of a stable subset of
  `New.Filling.remainingTerms` is at most `ν` times the sum of the sizes of its near
  representatives.

Notions from other files:
* `New.Filling.termsOver`: The rational γ such that h_c⁻¹ γ h_c' is integral and has reduction s,
  where h_c is the representative of the class c.
* `New.Filling.ResidueGL`: The finite group of reductions, a product of general linear groups over
  the residue fields at the chosen places.
* `New.Filling.termDisc`: The element 𝗀(γ) = |D_{ϱ+1}|² − N²|D_ϱ|² of E, formed from the last two
  leading minors of the matrix of products between the frame and its image under γ; N = S.N.
* `New.Filling.IsNear`: Some archimedean point y has both y and γ⁻¹ y among the boxed points;
  `New.Filling.IsNearRepresentative` says also that γ is the chosen element of its orbit.
* `New.Filling.IsAdmissible`: The standing hypotheses on the filling data, mostly size inequalities
  between its parameters.

## Relation to the literature

See `New.Spanning.RemainingTerms.Sum` for related work.
-/

/-!
## Second moment of a set of terms and transfer to cut Bessel functions

The second moment `New.Filling.secondMoment` sums the squared norms of the blocks, divided by `ν²`.
-/

section SecondMoment

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {V : Type*}
  {S : Filling E 𝔰} [NormedAddCommGroup V]

open scoped _root_.Classical in
/-- The second moment 𝖤(A, Ω) of a family of blocks `A c s c'` in a normed group: ν⁻² times the sum
over classes c, c' and s ∈ Ω of the squared norm of `A c s c'`, with ν = `S.unipotentCovolume`. -/
noncomputable def secondMoment (A : S.Classes → S.ResidueGL → S.Classes → V) (Ω : Set S.ResidueGL) :
    ℝ :=
  ∑ c : S.Classes, ∑ c' : S.Classes, ∑ s : S.ResidueGL with s ∈ Ω,
    ‖A c s c'‖ ^ 2 / S.unipotentCovolume ^ 2

end New.Filling

end SecondMoment

/-!
## Bound for a block of amplitudes of a stable set

The norm of a block is bounded under `New.Filling.IsAdmissible`, for the cut Bessel functions
(`New.FullOrCut.cut`) and a set `T` stable under the unipotent group on both sides
(`New.Filling.IsStable`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.MainTerm.EnergyEstimate
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Main-term bound for the second moment over open reductions fixing given vectors

This file proves the main-term estimate of the filling theorem. The subgroup
`New.Filling.fixer Sg D` consists of the reductions s that fix the given vectors `D w` modulo w or
its conjugate, at the chosen places `w ∈ Sg` above the first prime. It shows that every term over an
open reduction lies in the big cell. It then proves Siegel's step and uses it to bound the sum over
the open reductions that fix the vectors at `Sg`.

## Main definitions and results

* `New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le`: Siegel's step, which bounds the
  squared norms of finitely many class sums by densities at finite places weighted by the local
  bounds.
* `New.Filling.sum_norm_sum_cosetAmplitude_sq_le`: the estimate for finitely many distinct classes
  whose reductions fix the vectors at `Sg`. The bound is (1 + b⁻⁴) b^(−6 𝔰.k |Sg|) times the main
  second moment times `unipotentCovolume`².
* `New.Filling.linkSecondMoment_isOpenElement_le`: the squared norms of the class sums of the cut
  function add up to at most the same bound. The sum runs over all links, pairs of classes and
  reductions s that are open and fix the vectors at `Sg`; only terms with `termDisc γ ≠ 0` enter.

Notions from other files:
* `New.Filling.IsAdmissible`: The standing hypotheses: `sourceLevel` is the preimage of K(M),
  `reduction` is onto, and size inequalities hold between b, M and ϖ, κ_v, N, the constant
  `scaledSiegelConst`, the second moments, the number of Bessel coordinates and an index.
* `New.Filling.mainSecondMoment`: The real number `sourceDim`² / (`besselDegree` · mass), with the
  mass `New.mass` of the genus of the standard lattice of rank dim V.
* `New.Filling.termsOver` c s c': The terms over (c, s, c'): rational γ such that h_c⁻¹ γ h_c' lies
  in the stabiliser K of the lattice and has reduction s.

## Relation to the literature

In the unfolded second moment of the Poincaré series, the summed main terms are dominated by the
quadratic form of a positive kernel of local Bessel (orbital) integrals at a finite set of primes,
with a constant close to one. With the sieve this bounds the main term above. Kloosterman sums as
local orbital integrals, normal forms for Bessel double cosets and Siegel's formula are known in the
literature. Related work: Jacquet–Ye, Germs of Kloosterman integrals for GL(3), 1999; Y. Liu,
Relative trace formulae toward Bessel and Fourier–Jacobi periods, 2014; Siegel, Über die analytische
Theorie der quadratischen Formen, 1935.
-/

section MainTermEstimate

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Filter _root_.Fintype _root_.GRHReadable.RingHom _root_.RingHom _root_.Real.RingHom _root_.Complex

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- The normalising constant `r` of the main term, used with `k = 𝔰.k - 1`: the product over the
infinite places of √`openCellConst` and powers of the squared scales `frameScaleSq` of the frame
vectors, divided by the number of Bessel coordinates. -/
noncomputable abbrev normalizingConst (S : Filling E 𝔰) [S.IsAdmissible] (k : ℕ) : ℝ :=
  (∏ v : NumberField.InfinitePlace E,
    √𝔰.openCellConst * ∏ a : Fin 𝔰.n, S.frameScaleSq v a ^ (k + 2 * a.rev)) /
      Fintype.card S.BesselCoord

end New.Filling

end MainTermEstimate
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.Sum
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The remaining terms: a bound for their sum

Size, gain and count are combined: pairs of terms that do not lie in the same link class contribute
at most `b ^ (-k f) 𝒟_id`, and pairs in the same link class gain the norm of the places at which the
block meets.

* `New.Filling.sum_termSize_mul_le`: sets of near pairs, one for each two classes, with
  `τ ^ (l + 6) D η ^ (-k) ≤ B` contribute at most `τ B` in all. Here `l` is the corank of the common
  lattice, the gain `η` is such that `(d η)²` is at most the product of the two gauges for the
  discriminant `d` of that lattice, and `D` bounds the second moments of both cell ranks.
* `New.Filling.sum_termSize_mul_not_inSameLinkClass_le`: pairs with different links, or with equal
  links and `𝗀 = 0`, contribute at most `b ^ (-k f) 𝒟_id`.
* `New.Filling.sum_termSize_mul_inSameLinkClass_le`: pairs with equal links and `𝗀 ≠ 0` over blocks
  that meet at places of total norm at least `z` contribute at most `(b ^ (2 f) / z) ^ k 𝒟_main`.
* `New.Filling.secondMoment_remainingTerms_le`, `New.Filling.linkSecondMoment_le_of_le_meetNorm`:
  the resulting bounds for the second moment of the remaining terms.

Here `b = S.b` is the scale, `M = S.M` the congruence level, `k = 𝔰.k` and `n = 𝔰.n` are sizes of
the shape, `f` is the number of infinite places, `τ = S.tailScale = b ^ (k f / 4)` is the number
whose powers may be lost, `𝗀 = S.termDisc`, `𝒟_id = S.identitySecondMoment` and
`𝒟_main = S.mainSecondMoment`.

Notions from other files:
* `S.cellRank γ`: the cell rank of a rational element `γ`, the index of its cell.
* `S.termsOver c s c'`: the rational elements that are integral in the position given by the classes
  `c`, `c'` and have reduction `s`; the triple `(c, s, c')` is called a block.
* `S.IsNearPairOverAgreeingBlock c c' q`: both terms of `q` are near, are the chosen elements of
  their orbits, have a cell rank, and lie over one block `(c, s, c')` whose `s` agrees
  (`S.Agrees s`).
* `S.pairDiscriminant c c' γ γ'`: the discriminant of the common lattice `L₁₂` of two terms, a
  lattice in `commonLink γ γ'`; its corank is `k - finrank E (commonLink γ γ')`.
* `S.termSize c c' γ`: the bound `τ² (D_j / (n_p G ^ k)) ^ (1 / 2)` for the orbit of `γ`, with the
  second moment `D_j = S.cellRankSecondMoment j`, the gauge `G = S.levelGauge j c c' γ` and
  `n_p = S.pairCountScale`.

## Relation to the literature

The second moment of the Poincaré series expands over pairs of rational elements congruent mod `M`.
Discriminant gains, lattice counts and a weighted Schur test show that degenerate terms and pairs
with different links are negligible, and that the remaining terms shrink where frames meet mod `M`,
which isolates the main term. Discarding small cells and off-diagonal terms of Petersson-type and
relative trace formulas by congruences and counts is known in the literature. Related work:
Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023; Kowalski–Saha–Tsimerman, Local
spectral equidistribution for Siegel modular forms, 2012; Blomer, Density theorems for GL(n), 2023.
-/

open _root_.ENNReal _root_.Fin _root_.GRHReadable.Finset _root_.Finset _root_.Module

namespace New.Filling

open scoped _root_.Classical in
/-- The piece of a term `γ`: its link if `𝗀(γ) = S.termDisc γ ≠ 0`; the terms with `𝗀 = 0` form one
further piece. -/
noncomputable def piece {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    (γ : S.G E) : Piece E 𝔰 :=
  if S.termDisc γ = 0 then none else some (link γ)

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.Moments
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The second moments of the operators `P* s P`, and good forms

Let `S` be admissible filling data, with size parameter `b = S.b`. The finite group
`Ḡ = S.ResidueGL` has one factor for each of the two level primes `p_i = S.levelPrime i`, and
`R̄₀ = S.reducedImage besselS` is the image of the Bessel subgroup in it. The source is the space of
dimension `D_X = S.sourceDim` with coordinates indexed by the classes and the coordinates of the
Bessel function. For a map `P` from the source to a representation `ρ` of `Ḡ` put `P_s = P* ρ(s) P`;
all norms of operators are Hilbert–Schmidt norms. The file proves the two moment bounds for the
`P_s`, and deduces that `e₀ P` is almost an isometry for the projection `e₀` onto the target forms.
We write `𝒟_id = S.identitySecondMoment` and `𝒟_main = S.mainSecondMoment`.

## Main definitions and results

* `New.Filling.HasAmplitudeBlocks`: the blocks of `P_s` are the conjugates of the amplitude sums,
  divided by the covolume.
* `New.Filling.besselTranslate`: the unitary representation `r_ψ` of `R̄₀` on the source, extended
  by `0`.
* `New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le`: over `R̄₀`
  times one factor of `Ḡ`, `∑ ‖P_s - r_ψ(s)‖² ≤ b⁻¹² 𝒟_id`.
* `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_sq_le`: `‖P* P - 1‖² ≤ b⁻¹² D_X`.
* `New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le`: `∑ ‖P_s‖² ≤ (1 + 9 b⁻⁴) 𝒟_main`
  over `Ḡ`.
* `New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp`: `e₀ P` is almost an isometry in
  mean square, with the error `5 b⁻⁴`.

Notions from other files:
* `New.Filling.reduction`: the homomorphism from the stabilizer `K = S.latticeStabilizer` of the
  lattice to `Ḡ` that reduces matrix entries modulo the chosen places above `p₀` and `p₁`.
* `New.Filling.termsOver`: the terms over a block `(c, s, c')`, the rational `γ` such that
  `h_c⁻¹ γ h_c'` lies in `K` and has reduction `s`.
* `New.Filling.amplitudeSum`: the sum of the amplitudes of the terms of a set over a block.
* `New.Filling.identitySecondMoment`, `New.Filling.mainSecondMoment`: the numbers `#R̄₀ · D_X` and
  `D_X² / (deg · mass)`, with `deg = S.besselDegree` and the mass `New.mass` of the genus of the
  standard lattice of rank `r`.

## Relation to the literature

For the normalised Poincaré map `P`, the mean over level translates `s` of `‖P* s P‖²` is at most
nearly `D_X² / D₀`, with `D₀` the expected dimension of the target, and bad types carry little of
`P`. In rank one, Poisson summation on a product of two Kloosterman sides with a sharp diagonal term
is known in the literature. Related work: Herman, Beyond endoscopy for the Rankin–Selberg
L-function, 2011; Iwaniec–Li, The orthogonality of Hecke eigenvalues, 2007;
Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023.

See `New.Spanning.SecondMoment.SpanningTheorem` and `New.Spanning.RemainingTerms.Sum` for related
work.
-/

namespace New.Filling

/-!
## The operators `P_s` and `r_ψ(s)`, and the second moments

In statements about `P`, `ρ` is a representation of `Ḡ`, unitary where stated, on a space of finite
dimension.
-/

section Moments

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.Module _root_.Matrix.Module _root_.InnerProductSpace _root_.EuclideanSpace _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [ok : S.IsAdmissible]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open scoped _root_.Classical in
variable (S) in
/-- Let `Ḡ = S.ResidueGL` be the product of the general linear groups over the residue fields at the
chosen places of `S`. The source is the Euclidean space with coordinates `(c, i)`, where `c` is a
class (a double coset of the definite unitary group `U(X₀)` for the level) and `i` is a coordinate
of the Bessel function `W` at the infinite places. For a representation `ρ` of `Ḡ` on `V` and a
linear map `P` from the source to `V`, this says that the block `(c, c')` of `P_s = P* ρ(s) P` is
the complex conjugate of `A(c, s, c') / ν`. Here `ν = unipotentCovolume`, and
`A(c, s, c') = amplitudeSum .full .univ c s c'` is the sum of the amplitudes
`∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` over all terms, the rational `γ` such that
`h_c⁻¹ γ h_c'` is integral with reduction `s`; `h_c` represents the class `c` and
`β_c = classCutoff c`. This holds for the Poincaré map after scaling. -/
def HasAmplitudeBlocks (ρ : Representation ℂ S.ResidueGL V)
    (P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V) : Prop :=
  ∀ (s : S.ResidueGL) (x y : S.Classes × S.BesselCoord), ⟪ρ s (P (.single y 1)),
    P (.single x 1)⟫_ℂ =
    S.amplitudeSum .full .univ x.1 s y.1 (x.2, y.2) / S.unipotentCovolume

variable [FiniteDimensional ℂ V] {ρ : Representation ℂ S.ResidueGL V}
  {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}

open scoped _root_.Classical in
variable (S) in
/-- The operator `r_ψ(s)` on the source: its blocks are the complex conjugates of the sums of
amplitudes (`amplitudeSum`) of the terms in the Bessel subgroup, divided by `unipotentCovolume`. For
`s` in the image `R̄₀` of the Bessel subgroup it is the translation by `s`, twisted by the
character: each class `c` has a term of the Bessel subgroup over some block `(c, s, c')`
(`exists_besselS_mem_termsOver`), its matrix is given by `besselFn_mul_of_eq_embedH`, and
`besselTranslate_apply` gives the value of the operator. -/
noncomputable def besselTranslate (s : S.ResidueGL) :
    EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ]
      EuclideanSpace ℂ (S.Classes × S.BesselCoord) :=
  toEuclideanLin <| of fun x y ↦
    star (S.amplitudeSum .full (S.ratMiddle E).besselS x.1 s y.1 (x.2, y.2) / S.unipotentCovolume)

/-! ## Good forms: the remainder -/

end Moments

/-! ## Good forms: the trace of `r_ψ` against a central idempotent of one factor -/

section BesselTrace

open _root_.NumberField _root_.Pi _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.Finset _root_.Finset _root_.ENNReal _root_.Complex
open scoped _root_.Classical

open scoped _root_.BigOperators

variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape}
  (S : Filling E 𝔰) [ok : S.IsAdmissible]

/-- The character `ψ_U` on the image `Ū₀` of the integral unipotent elements in the finite group
`S.ResidueGL`, extended by `0`. Its value at `s` is `S.unipotentChar k` for a unipotent `k` that
reduces to `s`; the choice does not matter (`extendedBesselChar_toPlaces_eq_reducedChar`). -/
noncomputable def reducedChar (s : S.ResidueGL) : ℂ :=
  if h : ∃ k : S.latticeStabilizer, k.val ∈ (S.latticeMiddle (𝔸f E)).besselU ∧ S.reduction k = s
    then
    S.unipotentChar h.choose
  else
    0

/-- The mean `ψ_U^♮(s)` of `ψ_U = reducedChar`, extended by `0`, over the conjugates of `s` in the
finite group `S.ResidueGL`. -/
noncomputable def reducedCharMean (s : S.ResidueGL) : ℂ := 𝔼 g : S.ResidueGL,
  S.reducedChar (g * s * g⁻¹)

end BesselTrace

/-! ## Good forms: one prime and both primes -/

end New.Filling
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Kernels.JetConjugatesAndBounds
attribute [-instance] _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Galois conjugates of jets of theta functions and archimedean bounds for jets

An automorphism `σ` of `ℂ` over `K = ℚ(√-d)` acts on the jets of theta functions. This action is
realized as a `σ`-semilinear map `L` on `𝒮 V`, whose laws hold on `V.finitePart`. We then prove
archimedean bounds for the conjugates of the jets of admissible combinations of the operators
`New.Space.finHeisenbergOp` applied to the integral vacuum, moved by finite points of a pair of
groups.

## Main definitions and results

* `New.Parameters.exists_isJetConjugation`: existence of `L`;
  `New.Parameters.IsJetConjugation.exists_map_schrodingerOp`: its action on the vacuum `vacElem` and
  on the data `Ψ ⊗ vacElem` for Schwartz–Bruhat functions `Ψ`;
  `New.Parameters.IsJetConjugation.norm_map_intVacuum_le`: a bound, with constant `P.constantBound`,
  for the images of the translates of `ω g (intVacuum V)`; it rests on
  `New.Parameters.norm_omega_vac_le`.
* `New.Parameters.norm_jet_le_of_isVacuumCombination` and
  `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`: archimedean bounds for the
  conjugates by `σ ∈ Aut ℂ` of the jets, and for their Schur matrices;
  `New.Parameters.isVacuumCombination_of_isAdmissibleCombination` makes them apply to admissible
  combinations.

Notions from other files:
* `New.Parameters.E`: The field `P.E s = K(ζ)`, for a primitive root of unity `ζ` of order
  `P.q₁ s`; `P.Φ s` is the set of its infinite places, a group isomorphic to `Gal(E/K)`.
* `New.Parameters.jetScale`: A nonzero complex number, the period factor times the area scale over
  the period `Ω₀`, at which Taylor series of theta functions are scaled.
* `New.Parameters.bigOmega`: The real number Ω = exp(γ − Re L′/L(1, χ_K))·2π/rd_E, with γ Euler's
  constant and rd_E the root discriminant of E.
* `New.Parameters.intVacuum`: The vacuum of rank n multiplied by the n-th power of a fixed number
  that makes its values at finite vectors integral.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: For a space V of rank n, a Banach space of integrable functions on 𝔸^n on which the
  Heisenberg and Weil representations act. Applied to an adelic vector, `f : 𝒮 V` gives the value
  of its theta function.

## Relation to the literature

Related work: Bannai–Kobayashi, Algebraic theta functions and the p-adic interpolation of
Eisenstein–Kronecker numbers, 2010; Kings–Sprang, Eisenstein–Kronecker classes and integrality of
critical values, 2019; Katz, p-adic L-functions for CM fields, 1978.

The Galois action on theta functions with complex multiplication and on the finite Weil
representation is known; see `Lib.Weil.DualPair.KernelLaws` for sources.
-/

/-!
## Galois conjugation of jets as a semilinear map

`New.Space.IsJetConjugate σ π t t' f f'` says that `σ` applied to the Taylor series of `f` at scale
`t` is that of `f'` at scale `t'`, with places renamed by `π⁻¹`. `New.Space.finitePart` is spanned
by the finite Heisenberg translates of the vacuum `vacElem`. `V.ϱ` and `V.ω` are the Heisenberg and
Weil representations, and `finVec x` is the adelic vector with finite part `α x` and zero
archimedean part, for the idele `α` of the Weil data.
-/

/-!
## Archimedean bounds for jets

`New.Space.jetSeries V c f` is the Taylor series of the theta function of `f` at scale `c`.
`New.jet ℂ Q` applies the differential operator `Q(∂)` at `0`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.MvPolynomial _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Space _root_.GRHReadable.New.Fock _root_.NumberField _root_.NumberField.InfinitePlace _root_.GRHReadable.New.Seesaw

/-- Let `κ τ h` count the columns of height `h` at the place `τ`. If `κ` fits the ranks `card n` and
`card n'` (`New.FitsRanks`: no column has height strictly between them), then the row lengths
`diagramWeight` of the diagram formed by the columns of height below `card n'`, summed over all
places and the first `card n` rows, add up to the number of boxes of that diagram. -/
lemma FitsRanks.sum_diagramWeight_eq_boxes {n n' Φ : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] [Fintype Φ] {κ : Φ → ℕ → ℕ}
    (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ) :
    ∑ x : Φ × Fin (Fintype.card n), diagramWeight (rankAt fun _ : Φ ↦ n') κ (x.1, x.2) =
      boxes κ (Fintype.card n') := by
  simp only [sum_prod_type, diagramWeight_apply]
  refine sum_congr rfl fun τ _ ↦ ?_
  -- Exchange the sums: a column of height `k` meets the rows `i < k`, and there are `k` of them
  -- in `Fin (card n)` unless `κ τ k = 0`.
  calc ∑ i : Fin (card n), ∑ k ∈ Ioo (i : ℕ) (card n'), κ τ k
    _ = ∑ k ∈ range (card n'), ∑ _i ∈ {i : Fin (card n) | i < k}, κ τ k := sum_comm' (by grind)
    _ = ∑ k ∈ range (card n'), k * κ τ k := by
        refine sum_congr rfl fun k hk ↦ ?_
        have h_height : k ≤ card n ∨ κ τ k = 0 := by grind [FitsRanks]
        simpa [Fin.card_filter_val_lt] using h_height

end New
end GRHReadable
end


