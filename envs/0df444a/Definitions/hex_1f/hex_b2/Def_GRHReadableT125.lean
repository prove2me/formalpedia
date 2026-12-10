-- Prove2me | Definitions.hex_1f.hex_b2.Def_GRHReadableT125
-- name    : GRHReadableT125
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:38:54.784931+00:00
-- url     : https://prove2.me/theorems/1fb21c83-78ce-53c6-9c01-ae4403fa540e
-- title:
--   Definitions bundle GRHReadableT125 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 107 declarations of that development: 53 definitions, 10 inductive types or structures and 44 theorems. The definitions and types are `GRHReadable.New.GaloisRep.IsGrunwaldChar`, `GRHReadable.New.IsLargeLevel.symbolIntertwiningMap`, `GRHReadable.New.Selmer.BoundsSelmer`, `GRHReadable.New.Selmer.HasKummerType`, `GRHReadable.New.Selmer.IsNewAuxiliaryPrime`, `GRHReadable.New.Selmer.IsPrimeTriangle`, `GRHReadable.New.Selmer.IsSmallTwist`, `GRHReadable.New.Selmer.IsTiedPrimes`, `GRHReadable.New.Selmer.IsTorsionLevel`, `GRHReadable.New.Selmer.SelmerDatum`, `GRHReadable.New.Selmer.SelmerDatum.TwistedLengthLe`, `GRHReadable.New.Selmer.SelmerDatum.classRelations`, `GRHReadable.New.Selmer.SelmerDatum.divisibleLength`, `GRHReadable.New.Selmer.SelmerDatum.divisibleSelmer`, `GRHReadable.New.Selmer.SelmerDatum.dualSelmer`, `GRHReadable.New.Selmer.SelmerDatum.firstPrimeTerm`, `GRHReadable.New.Selmer.SelmerDatum.frobInTameImage`, `GRHReadable.New.Selmer.SelmerDatum.globalTerm`, `GRHReadable.New.Selmer.SelmerDatum.localRelations`, `GRHReadable.New.Selmer.SelmerDatum.localTerms`, `GRHReadable.New.Selmer.SelmerDatum.placesTerm`, `GRHReadable.New.Selmer.SelmerDatum.reductionKer`, `GRHReadable.New.Selmer.SelmerDatum.reductionKerInfConj`, `GRHReadable.New.Selmer.SelmerDatum.reductionModule`, `GRHReadable.New.Selmer.SelmerDatum.sahGroup`, `GRHReadable.New.Selmer.SelmerDatum.tiedSelmer`, `GRHReadable.New.Selmer.SelmerDatum.tiedSetting`, `GRHReadable.New.Selmer.SelmerDatum.twistedSelmer`, `GRHReadable.New.Selmer.SelmerDatum.β`, `GRHReadable.New.Selmer.StickelbergerSystem`, `GRHReadable.New.Selmer.StickelbergerSystem.β`, `GRHReadable.New.Selmer.TwistPolynomials`, `GRHReadable.New.Selmer.TwistPolynomials.twist`, `GRHReadable.New.Selmer.U1ClassGroup`, `GRHReadable.New.Selmer.divStarClass`, `GRHReadable.New.Selmer.divisibleSelmerLength`, `GRHReadable.New.Selmer.eulerFactor`, `GRHReadable.New.Selmer.evenClasses`, `GRHReadable.New.Selmer.familyPlace`, `GRHReadable.New.Selmer.familyPrimes` and 23 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.TraceFormula.KernelBound`, `Lib.Adelic.TraceFormula.LevelCut`, `Lib.CM.Integrality.LogTheta`, `Lib.ClassField.GaloisCohomology.TameSelmerCocycles`, `Lib.ClassField.GreenbergWiles.CocycleCounts`, `Lib.ClassField.Grunwald`, `Lib.Cyclotomic.OddSha`, `Lib.GaloisRep.Main.DivisibleSelmerModules`, `Lib.General.LinearAlgebra.BlockEmbeddings`, `Lib.Weil.Periods.DescentVanishing`, `New.Congruences.FirstOrder.EvenClasses`, `New.Congruences.FirstOrder.KummerMaps`, `New.Congruences.Selmer.AuxiliaryPrimes`, `New.Congruences.Selmer.Count`, `New.Congruences.Selmer.Descent`, `New.Congruences.Selmer.GeneralTheorem`, `New.Congruences.Selmer.Line`, `New.Congruences.Selmer.Mirror`, `New.Congruences.Selmer.OneSystem`, `New.Congruences.Selmer.SelmerData`, `New.Congruences.Selmer.StickelbergerLine`, `New.Congruences.Selmer.StickelbergerSystems`, `New.Congruences.Selmer.Untied`, `New.Spanning.Bessel.OpenCellBound`.
--
--   **Imports.** It imports the bundles `GRHReadableT091`, `GRHReadableT092`, `GRHReadableT093`, `GRHReadableT095`, `GRHReadableT097`, `GRHReadableT098`, `GRHReadableT104`, `GRHReadableT105` and `GRHReadableT106` of this split.
--
--   **Imported by** (directly, in this split): the bundle `GRHReadableT143`; the statements `GRHReadable.New.BesselSystem.exists_isOpenCellBound`, `GRHReadable.New.BesselSystem.isL2Contraction_gramSection`, `GRHReadable.New.Selmer.SelmerDatum.exists_boundsSelmer_ellVal_eval_le`, `GRHReadable.New.Selmer.SelmerDatum.exists_length_tiedSelmer_le`, `GRHReadable.New.Selmer.exists_isTiedPrimes_card_le_and_length_le`, `GRHReadable.New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le` and `GRHReadable.New.Selmer.exists_twistPolynomials`; the proofs of `GRHReadable.New.BesselSystem.exists_isOpenCellBound`, `GRHReadable.New.BesselSystem.isL2Contraction_gramSection`, `GRHReadable.New.Filling.enorm_integral_besselKernel_le`, `GRHReadable.New.IsLargeLevel.SplitPlaces.card_trivialised_of_isHigmanProjective`, `GRHReadable.New.Selmer.SelmerDatum.exists_length_tiedSelmer_le` and `GRHReadable.New.Selmer.exists_isTiedPrimes_card_le_and_length_le`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_d2.hex_a0.Def_GRHReadableT091
import Definitions.hex_32.hex_2a.Def_GRHReadableT092
import Definitions.hex_83.hex_ea.Def_GRHReadableT093
import Definitions.hex_7f.hex_1e.Def_GRHReadableT095
import Definitions.hex_f1.hex_ac.Def_GRHReadableT097
import Definitions.hex_3e.hex_5d.Def_GRHReadableT098
import Definitions.hex_4f.hex_36.Def_GRHReadableT104
import Definitions.hex_d2.hex_4c.Def_GRHReadableT105
import Definitions.hex_b9.hex_2a.Def_GRHReadableT106

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.KernelBound
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The sum of a majorant over the rational points

For a test function `φ` on the finite points, the sum of `|φ(y_fin)| ‖y_∞‖ ^ (-8 n² - 1)` over all
`y = g⁻¹ γ x`, `γ` rational, is bounded by a constant times `Ht(x) ^ (4 f n²)`, uniformly in `g`.
Here `‖y_∞‖` is the product of the operator norms at the infinite places, `Ht(x)` is `V.height x`,
`f` is the number of infinite places, and in such exponents `n` stands for the dimension `card n`.
The translates `g⁻¹ γ x B` of a small box `B` are disjoint, the majorant at the base point of each
is at most a bounded multiple of its values there, and it is integrable.

* `New.tsum_mul_measure_le_lintegral`: a sum over disjoint translates against an integral.
* `New.Space.exists_levelBox_disjoint`: the translates of the box `New.levelBox` are disjoint.
* `New.Space.exists_tsum_majorant_le`: the bound for the sum of `New.Space.majorant`.

Notions from other files:
* `G E s = GInf E s × Gf E n` is the adelic unitary group: one copy of the real unitary group
  `USign s` of the signs `s` at each infinite place, times the finite adelic group `Gf E n`.
* `stdLevel E n` is the subgroup of integral points of `Gf E n`; a level is an open subgroup of it.
* For `V : Space E n s`, a hermitian space on `Eⁿ` with a base lattice `V.baseLattice`, `U V.J` is
  the group of rational points and `V.ratEmbed` its embedding into `G E s`.
* `V.height x` is the inverse of the first minimum, cut off at `1`, of the lattice of `V` at `x`,
  that is, of the base lattice of the translate `V.move x`.
* `TestFunction (Gf E n)` is the Schwartz–Bruhat space of `Gf E n` (locally constant functions of
  compact support).

## Relation to the literature

Known result: Sum over the rational points of a majorant of a test function, bounded by a power of
the height. This is the standard estimate for the kernel of a trace formula.
-/

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Matrix.Norms.L2Operator _root_.ENNReal

noncomputable section

namespace New

/-- If the translates `y i * B` are disjoint and `f x ≤ c * f (x * z)` for `z ∈ B`, then the sum of
the values `f (y i)`, times the measure of `B`, is at most `c` times the integral of `f`. -/
lemma tsum_mul_measure_le_lintegral {G I : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [Countable I] {y : I → G} {B : Set G}
    (hB : MeasurableSet B) (h_disjoint : ∀ i j : I, ∀ z ∈ B, ∀ z' ∈ B, y i * z = y j * z' → i = j)
    {f : G → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (h_le : ∀ x : G, ∀ z ∈ B, f x ≤ c * f (x * z)) :
    (∑' i : I, f (y i)) * μ B ≤ c * ∫⁻ x : G, f x ∂μ := by
  let S (i : I) : Set G := (fun x ↦ (y i)⁻¹ * x) ⁻¹' B
  have hS (i : I) : MeasurableSet (S i) := measurable_const_mul _ hB
  have hS_disjoint : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦
    Set.disjoint_left.2 fun x hi hj ↦ hij (h_disjoint i j _ hi _ hj (by simp))
  have h_term (i : I) : f (y i) * μ B ≤ ∫⁻ x in S i, c * f x ∂μ := by
    rw [← measure_preimage_mul μ (y i)⁻¹ B, ← setLIntegral_const]
    exact setLIntegral_mono' (hS i) fun x hx ↦ by simpa using h_le (y i) _ hx
  calc (∑' i : I, f (y i)) * μ B ≤ ∑' i : I, ∫⁻ x in S i, c * f x ∂μ :=
        ENNReal.tsum_mul_right.ge.trans (ENNReal.tsum_le_tsum h_term)
    _ = ∫⁻ x in ⋃ i : I, S i, c * f x ∂μ := (lintegral_iUnion hS hS_disjoint _).symm
    _ ≤ ∫⁻ x, c * f x ∂μ := setLIntegral_le_lintegral _ _
    _ = c * ∫⁻ x, f x ∂μ := lintegral_const_mul' _ _ hc

/-- A test function `φ` on the finite adelic unitary group is invariant on both sides under some
level `J`, that is, under some open subgroup of the integral points. -/
lemma TestFunction.exists_isLevel_invariant {E n : Type} [Field E] [NumberField E] [IsCMField E]
    [Fintype n] [DecidableEq n] (φ : TestFunction (Gf E n)) : ∃ J : Subgroup (Gf E n), IsLevel J ∧
      (∀ u ∈ J, ∀ y : Gf E n, φ.1 (u⁻¹ * y) = φ.1 y) ∧
      ∀ u ∈ J, ∀ y : Gf E n, φ.1 (y * u) = φ.1 y := by
  have h_fixed : ∀ᶠ p in nhds (1 : Gf E n × Gf E n), TestFunction.translate p φ = φ :=
    IsSmoothRep.eventually_fixed φ
  have h_left : ∀ᶠ u in nhds (1 : Gf E n), TestFunction.translate (u, 1) φ = φ :=
    ((Continuous.prodMk_left 1).tendsto 1).eventually h_fixed
  have h_right : ∀ᶠ u in nhds (1 : Gf E n), TestFunction.translate (1, u) φ = φ :=
    ((Continuous.prodMk_right 1).tendsto 1).eventually h_fixed
  obtain ⟨M, hM, h_sub⟩ : ∃ M : ℕ, M ≠ 0 ∧ (principalLevel n (M : 𝓞 E) : Set (Gf E n)) ⊆
      {u : Gf E n | TestFunction.translate (u, 1) φ = φ ∧ TestFunction.translate (1, u) φ = φ} :=
    exists_principalLevel_subset (h_left.and h_right)
  refine ⟨principalLevel n M,
    ⟨principalLevel_le_stdLevel, isOpen_principalLevel (Nat.cast_ne_zero.2 hM)⟩,
    fun u hu y ↦ ?_, fun u hu y ↦ ?_⟩
  · obtain ⟨hu_left, -⟩ := h_sub hu
    conv_rhs => rw [← hu_left, TestFunction.translate_apply, mul_one]
  · obtain ⟨-, hu_right⟩ := h_sub hu
    conv_rhs => rw [← hu_right, TestFunction.translate_apply, inv_one, one_mul]

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n] {s : n → ℤˣ}

/-- An element of a real unitary group within distance `1` of the identity has norm at most `2`. -/
lemma norm_le_two_of_norm_sub_one_le {z : USign s} (hz : ‖z.val.val - 1‖ ≤ 1) : ‖z.val.val‖ ≤ 2 :=
  calc ‖z.val.val‖ ≤ ‖(1 : Matrix n n ℂ)‖ + ‖z.val.val - 1‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ 1 + 1 := add_le_add norm_one.le hz
    _ = 2 := one_add_one_eq_two

/-- The quotient of two elements of a real unitary group within distance `δ ≤ 1` of the identity is
within distance `4 δ` of it. -/
lemma norm_mul_inv_sub_one_le {z z' : USign s} {δ : ℝ} (hδ : δ ≤ 1) (hz : ‖z.val.val - 1‖ ≤ δ)
    (hz' : ‖z'.val.val - 1‖ ≤ δ) : ‖(z' * z⁻¹).val.val - 1‖ ≤ 4 * δ := by
  have h_factor : (z' * z⁻¹).val.val - 1 =
      ((z'.val.val - 1) - (z.val.val - 1)) * z⁻¹.val.val := by simp [sub_mul]
  have h_inv : ‖z⁻¹.val.val‖ ≤ 2 :=
    (U.norm_inv z).trans_le (norm_le_two_of_norm_sub_one_le (hz.trans hδ))
  calc ‖(z' * z⁻¹).val.val - 1‖ ≤ (δ + δ) * 2 := by
        rw [h_factor]
        exact norm_mul_le_of_le (norm_sub_le_of_le hz' hz) h_inv
    _ = 4 * δ := by ring

variable (E s) in
/-- The box of the points whose real components are within distance `δ` of the identity and whose
finite component lies in `J`. -/
def levelBox (δ : ℝ) (J : Subgroup (Gf E n)) : Set (G E s) :=
  (Set.univ.pi fun _ : InfinitePlace E ↦ {z : USign s | ‖z.val.val - 1‖ ≤ δ}) ×ˢ
    (J : Set (Gf E n))

omit [Nonempty n] in
/-- A point lies in the box `levelBox E s δ J` if and only if each real component is within
distance `δ` of the identity and the finite component lies in `J`. -/
lemma mem_levelBox {δ : ℝ} {J : Subgroup (Gf E n)} {z : G E s} :
    z ∈ levelBox E s δ J ↔ (∀ w : InfinitePlace E, ‖(z.1 w).val.val - 1‖ ≤ δ) ∧ z.2 ∈ J := by
  simp only [levelBox, Set.mem_prod, Set.mem_univ_pi, Set.mem_ofPred_eq, SetLike.mem_coe]

omit [Nonempty n] in
/-- The box `levelBox E s δ J` is measurable if the subgroup `J` is open. -/
lemma measurableSet_levelBox (δ : ℝ) {J : Subgroup (Gf E n)} (hJ : IsOpen (J : Set (Gf E n))) :
    MeasurableSet (levelBox E s δ J) :=
  (MeasurableSet.univ_pi fun _ ↦
    (isClosed_le (by fun_prop) continuous_const).measurableSet).prod hJ.measurableSet

variable (s) in
/-- For an open subgroup `J` of the finite points there is a positive constant `v` such that, for
every `D ≥ 1`, the volume of the box `levelBox E s D⁻¹ J` is at least `v (12 D) ^ (-2 n² f)`, with
`f` the number of infinite places. -/
lemma exists_le_mul_volume_levelBox {J : Subgroup (Gf E n)} (hJ : IsOpen (J : Set (Gf E n))) :
    ∃ v ≠ (0 : ℝ≥0∞), ∀ D ≥ (1 : ℝ), v ≤ ENNReal.ofReal
      ((12 * D) ^ (2 * card n ^ 2 * Core.numInfPlaces E)) * volume (levelBox E s D⁻¹ J) := by
  -- The set `‖z‖ ≤ 2` is covered by `(12 D) ^ (2 n²)` translates of the set `‖z - 1‖ ≤ D⁻¹`.
  let bigVol : ℝ≥0∞ := volume {z : USign s | ‖z.val.val‖ ≤ 2}
  have h_bigVol : bigVol ≠ 0 :=
    measure_sublevel_ne_zero volume (norm_one.trans_lt one_lt_two) (by fun_prop)
  refine ⟨bigVol ^ Core.numInfPlaces E * volume (J : Set (Gf E n)),
    mul_ne_zero (pow_ne_zero _ h_bigVol) (hJ.measure_ne_zero _ ⟨1, J.one_mem⟩), fun D hD ↦ ?_⟩
  set count : ℝ≥0∞ := .ofReal ((12 * D) ^ (2 * card n ^ 2))
  set smallVol : ℝ≥0∞ := volume {z : USign s | ‖z.val.val - 1‖ ≤ D⁻¹}
  have h_cover : bigVol ≤ count * smallVol := by
    simpa using DiscreteSeries.measure_ball_le_covering volume
      (MonoidHom.id (USign s)) 1 hD one_le_two (K := 12 * D) (by linarith)
  have h_box : volume (levelBox E s D⁻¹ J) =
      smallVol ^ Core.numInfPlaces E * volume (J : Set (Gf E n)) := by
    simp [levelBox, Measure.volume_eq_prod, volume_pi_pi, smallVol]
  calc bigVol ^ Core.numInfPlaces E * volume (J : Set (Gf E n))
      ≤ (count * smallVol) ^ Core.numInfPlaces E * volume (J : Set (Gf E n)) := by gcongr
    _ = ENNReal.ofReal ((12 * D) ^ (2 * card n ^ 2 * Core.numInfPlaces E)) *
          volume (levelBox E s D⁻¹ J) := by
      rw [h_box, pow_mul, ENNReal.ofReal_pow (by positivity), mul_pow, mul_assoc]

namespace Space

variable (V : Space E n s)

omit [Nonempty n] in
/-- If, for a natural number `b`, the element `x⁻¹ γ x` is integral at the finite places and within
distance `((b + 1) Ht(x)²)⁻¹` of the identity at the infinite places, then the rational point `γ`
fixes every vector of length at most `b Ht(x)` of the lattice of `V.move x`, the translate of `V`
by `x`. Here `Ht(x) = V.height x` is the inverse of the first minimum of that lattice, this minimum
being cut off at `1` from above, so that `Ht(x) ≥ 1`. -/
lemma mulVec_eq_self_of_norm_sub_one_le {x : G E s} {γ : U V.J} {b : ℕ}
    (h_int : (x⁻¹ * V.ratEmbed γ * x).2 ∈ stdLevel E n)
    (h_close : ∀ w : InfinitePlace E,
      ‖((x⁻¹ * V.ratEmbed γ * x).1 w).val.val - 1‖ ≤ ((b + 1) * V.height x ^ 2)⁻¹)
    {y : n → E} (hy : y ∈ (V.move x).latticeBall (b * V.height x)) :
    γ.val.val *ᵥ y = y := by
  -- Otherwise `γ y - y` would be a nonzero lattice vector shorter than the first minimum.
  obtain ⟨hy_mem, hy_norm⟩ := hy
  set t : G E s := x⁻¹ * V.ratEmbed γ * x
  have h_arch (w : InfinitePlace E) :
      ‖(t.adeleMatrix - 1).map fun a : 𝔸 E ↦ a.1 w‖ ≤ ((b + 1) * V.height x ^ 2)⁻¹ := by
    convert h_close w
    ext i j
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  -- The factor `1` here and below is the common denominator that `mem_and_norm_le_of_vecAtPoint`
  -- allows for the entries of the matrix.
  have h_fin (i j : n) : ((1 : ℕ) : 𝔸f E) * ((t.adeleMatrix - 1) i j).2 ∈ Ô E := by
    rw [Nat.cast_one, one_mul]
    refine sub_mem (mem_stdLevel.1 h_int i j) ?_
    rcases eq_or_ne i j with rfl | hij <;> simp [one_mem, zero_mem, *]
  have h_coords : (V.move x).vecAtPoint (γ.val.val *ᵥ y - y) =
      1 • (t.adeleMatrix - 1) *ᵥ (V.move x).vecAtPoint y := by
    rw [one_smul, sub_mulVec, one_mulVec, map_sub, vecAtPoint_move_mulVec]
  obtain ⟨h_mem_of_integral, h_norm⟩ :=
    (V.move x).mem_and_norm_le_of_vecAtPoint _ (V.move x) y (t.adeleMatrix - 1) 1 h_arch h_coords
  have h_mem : γ.val.val *ᵥ y - y ∈ (V.move x).baseLattice := h_mem_of_integral h_fin hy_mem
  by_contra h_ne
  refine (firstMinimum_le h_mem (sub_ne_zero.2 h_ne)).not_gt ?_
  have h_height : 0 < V.height x := V.height_pos x
  rw [Nat.cast_one, one_mul] at h_norm
  calc ‖(V.move x).archCoords (γ.val.val *ᵥ y - y)‖
      ≤ ((b + 1) * V.height x ^ 2)⁻¹ * (b * V.height x) := h_norm.trans (by gcongr)
    _ < (V.height x)⁻¹ := by field_simp; exact lt_add_one _
    _ = (V.move x).firstMinimum := by rw [Space.height, inv_inv]

omit [Nonempty n] in
/-- There is a constant `c ≥ 1` such that a rational point `γ` is trivial if `x⁻¹ γ x` is integral
at the finite places (lies in `stdLevel E n`) and within distance `(c Ht(x)²)⁻¹` of the identity at
the infinite places. Here `Ht(x) = V.height x ≥ 1` is the inverse of the first minimum, cut off at
`1` from above, of the lattice of `V` at `x`. -/
theorem exists_eq_one_of_norm_sub_one_le : ∃ c ≥ (1 : ℝ), ∀ (x : G E s) (γ : U V.J),
    (x⁻¹ * V.ratEmbed γ * x).2 ∈ stdLevel E n →
    (∀ w : InfinitePlace E,
      ‖((x⁻¹ * V.ratEmbed γ * x).1 w).val.val - 1‖ ≤ (c * V.height x ^ 2)⁻¹) → γ = 1 := by
  -- `γ` fixes a basis of `Eⁿ` consisting of short lattice vectors at `x`.
  obtain ⟨b, h_short⟩ := V.exists_short_basis_matrix
  refine ⟨b + 1, le_add_of_nonneg_left b.cast_nonneg, fun x γ h_int h_close ↦ ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : GL n E, ∀ j : n,
      Y.val.col j ∈ (V.move x).latticeBall (b * V.height x) := h_short x
  have h_mul : γ.val.val * Y.val = 1 * Y.val := ext_col fun j ↦ by
    rw [one_mul]
    exact V.mulVec_eq_self_of_norm_sub_one_le h_int h_close (hY j)
  exact Subtype.ext (Units.ext (Y.mul_left_inj.1 h_mul))

/-- Let `J` be a subgroup of the integral finite points. There is `c ≥ 1` such that, for all adelic
points `g`, `x` and for the box `B` of points within distance `δ = (c Ht(x)²)⁻¹` of the identity at
the infinite places and in `J` at the finite ones (`levelBox E s δ J`, with `Ht(x) = V.height x`),
the translates `g⁻¹ γ x B` by the rational points `γ` are disjoint. -/
theorem exists_levelBox_disjoint {J : Subgroup (Gf E n)} (hJ : J ≤ stdLevel E n) :
    ∃ c ≥ (1 : ℝ), ∀ (g x : G E s) (γ γ' : U V.J),
      ∀ z ∈ levelBox E s (c * V.height x ^ 2)⁻¹ J, ∀ z' ∈ levelBox E s (c * V.height x ^ 2)⁻¹ J,
      g⁻¹ * V.ratEmbed γ * x * z = g⁻¹ * V.ratEmbed γ' * x * z' → γ = γ' := by
  -- The quotient `γ'⁻¹ γ` is conjugate to `z' z⁻¹`, which is integral and close to the identity.
  obtain ⟨c, hc, h_one⟩ := V.exists_eq_one_of_norm_sub_one_le
  refine ⟨4 * c, by linarith, fun g x γ γ' z hz z' hz' h_eq ↦ ?_⟩
  obtain ⟨hz_inf, hz_fin⟩ := mem_levelBox.1 hz
  obtain ⟨hz'_inf, hz'_fin⟩ := mem_levelBox.1 hz'
  have h_quot : x⁻¹ * V.ratEmbed (γ'⁻¹ * γ) * x = z' * z⁻¹ :=
    calc x⁻¹ * V.ratEmbed (γ'⁻¹ * γ) * x
        = (g⁻¹ * V.ratEmbed γ' * x)⁻¹ * (g⁻¹ * V.ratEmbed γ * x * z) * z⁻¹ := by
          simp [mul_assoc]
      _ = z' * z⁻¹ := by rw [h_eq, inv_mul_cancel_left]
  have h_radius : (4 * c * V.height x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (V.one_le_height x)))
  have h_int : (z' * z⁻¹).2 ∈ stdLevel E n := hJ (J.mul_mem hz'_fin (J.inv_mem hz_fin))
  have h_close (w : InfinitePlace E) :
      ‖((z' * z⁻¹).1 w).val.val - 1‖ ≤ (c * V.height x ^ 2)⁻¹ :=
    (norm_mul_inv_sub_one_le h_radius (hz_inf w) (hz'_inf w)).trans_eq (by ring)
  rw [← h_quot] at h_int h_close
  exact (inv_mul_eq_one.1 (h_one x (γ'⁻¹ * γ) h_int h_close)).symm

/-- The majorant `|φ(y_fin)| ‖y_∞‖ ^ (-A)`, where `‖y_∞‖` is the product of the operator norms at
the infinite places. -/
def majorant (φ : Gf E n → ℂ) (A : ℕ) (y : G E s) : ℝ :=
  ‖φ y.2‖ * ((∏ w : InfinitePlace E, ‖(y.1 w).val.val‖) ^ A)⁻¹

-- Sealed so that definitional checks do not unfold the products over the infinite places.
seal Finset.univ in
/-- The majorant `|φ(y_fin)| ‖y_∞‖ ^ (-A)` of a test function `φ` is integrable for the volume on
the adelic group as soon as its exponent `A` exceeds `8 n²`. -/
lemma integrable_majorant (φ : TestFunction (Gf E n)) {A : ℕ} (hA : 8 * card n ^ 2 < A) :
    Integrable fun y : G E s ↦ majorant φ A y := by
  have h_place : Integrable fun z : USign s ↦ (‖z.val.val‖ ^ A)⁻¹ := by
    have h_decay : Integrable fun z : USign s ↦ (2 / ‖z.val.val‖) ^ A := by
      obtain ⟨h_integrable, -⟩ :=
        DiscreteSeries.integral_decay_le volume IsProperMap.monoidHom_id hA (1 : USign s)
      simpa using h_integrable
    exact (h_decay.const_mul (2 ^ A)⁻¹).congr (.of_forall fun z ↦ by simp [div_eq_mul_inv, mul_pow])
  have h_inf : Integrable fun z : GInf E s ↦ ∏ w : InfinitePlace E, (‖(z w).val.val‖ ^ A)⁻¹ :=
    .fintype_prod fun _ ↦ h_place
  obtain ⟨h_const, h_compact, -⟩ := φ.property
  have h_fin : Integrable φ.1 := h_const.continuous.integrable_of_hasCompactSupport h_compact
  have h_eq (y : G E s) :
      (∏ w : InfinitePlace E, (‖(y.1 w).val.val‖ ^ A)⁻¹) * ‖φ.1 y.2‖ = majorant φ.1 A y := by
    simp [majorant, Finset.prod_pow, mul_comm]
  exact (h_inf.mul_prod h_fin.norm).congr (.of_forall h_eq)

end Space

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.LevelCut
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Passage to the stabiliser of a line at an auxiliary place

Let `w` be a split place at which the level `K` is maximal, and let `K'` be the level that is the
stabiliser `J` of a line at `w` and agrees with `K` elsewhere. On the vectors of level `K'` of a
representation, an operator `A` that comes from the places off `w` commutes with the operators `T⁺`,
`T⁻` of `J`, and the mean `e` over `GL_n(𝒪_w)` projects onto the vectors of level `K`. If the
representation is unitary and the vectors of level `K'` form a finite-dimensional space, then the
traces of the `A ^ l * T⁺ ^ m`, `l, m ≥ 1`, at level `K'` determine the trace of `A` at level `K`
(`trace_eq_of_trace_cutLevel_eq`).

Notions from other files:
* `levelSpace ρ K`: the vectors of the representation `ρ` that are fixed by `K`; `levelAlgebra ρ K`:
  the elements of the group algebra that map this space to itself.
* `Gf E n`: the group of finite-adelic unitary elements, whose component at `w` is `g.atPlace w` in
  `GL n (LocField w)`; `localIntGL n w`: the group `GL_n(𝒪_w)`; `stdLevel E n`: the finite-adelic
  unitary elements that are integral at every place; `maxCompactAt n w`: those elements of
  `stdLevel E n` that are trivial away from `w` and its conjugate.
* `ofSplitPlace hw x`: the finite-adelic unitary element with component `x` at the split place `w`;
  `offPlace hw g`: the part of `g` away from `w` and its conjugate.
* `lineStabilizer w i`: the stabiliser in `GL_n(𝒪_w)` of the `i`-th coordinate line modulo `w`;
  `lineHecke w i` and `lineHeckeLower w i` act as its Hecke operators `T⁺` and `T⁻`.
* `LineRelation d c A T⁺ T⁻ e`: `T⁻` is adjoint to `T⁺`, `T⁺ T⁻ = d (1 + c e)`, `e` is idempotent,
  `A` commutes with `T⁺` and `T⁻`, and `d, c > 0`.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.Module _root_.LinearMap _root_.MonoidAlgebra _root_.InnerProductSpace

open _root_.GRHReadable.New.Variety (spanOn)

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E}

section Algebraic

variable (hw : w.IsSplit) {K : Subgroup (Gf E n)} {J : Subgroup (GL n (LocField w))}
  {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (Gf E n) M) [IsLevel K]

/-- An element acts as its component at `w` followed by its part off `w`. -/
lemma apply_eq_offRep_localRep (g : Gf E n) (y : M) :
    ρ g y = offRep hw ρ g (localRep hw ρ (g.atPlace w) y) := by
  simp [← End.mul_apply, ← map_mul, offPlace_apply]

/-- The action of an element off `w` commutes with the action of the group algebra at `w`. -/
lemma commute_offRep_localRep (g : Gf E n) (u : ℂ[GL n (LocField w)]) :
    Commute (offRep hw ρ g) ((localRep hw ρ).asAlgebraHom u) :=
  commute_asAlgebraHom (fun x ↦ (commute_offPlace_ofSplitPlace hw g x).map ρ) u

/-- The action of an element at `w` commutes with the action of the group algebra through the parts
off `w`. -/
lemma commute_localRep_offRep (x : GL n (LocField w)) (a : ℂ[Gf E n]) :
    Commute (localRep hw ρ x) ((offRep hw ρ).asAlgebraHom a) :=
  commute_asAlgebraHom (fun g ↦ (commute_offPlace_ofSplitPlace hw g x).symm.map ρ) a

/-- If `K` contains the maximal compact subgroup at the split place `w` and `J ≤ GL_n(𝒪_w)`, a
vector is fixed by the cut level `{k ∈ K | k_w ∈ J}` exactly when it is fixed by the part of `K`
off `w` and by `J` acting at `w`. -/
lemma mem_levelSpace_cutLevel_iff (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w) {y : M} :
    y ∈ levelSpace ρ (cutLevel K w J) ↔
      y ∈ levelSpace (offRep hw ρ) K ∧ y ∈ levelSpace (localRep hw ρ) J := by
  refine ⟨fun hy ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨k, hk⟩
    have hk_off : offPlace hw k ∈ K := K.mul_mem hk <| K.inv_mem <|
      ofSplitPlace_mem_of_maxCompactAt_le hw hK (mem_stdLevel_iff.1 (IsLevel.le hk) w)
    exact hy ⟨offPlace hw k, hk_off, by simp [atPlace_offPlace]⟩
  · rintro ⟨x, hx⟩
    exact hy ⟨ofSplitPlace hw x, ofSplitPlace_mem_of_maxCompactAt_le hw hK (hJ hx),
      by simpa [atPlace_ofSplitPlace] using hx⟩
  · rintro ⟨h_off, h_local⟩ ⟨k, hk, hk_local⟩
    rw [apply_eq_offRep_localRep hw, h_local ⟨k.atPlace w, hk_local⟩, MonoidHom.one_apply, one_smul]
    exact h_off ⟨k, hk⟩

/-- If `K` is maximal at `w`, a vector is fixed by `K` exactly when it is fixed by the part of `K`
off `w` and by `GL_n(𝒪_w)`. -/
lemma mem_levelSpace_iff_offRep_localRep (hK : maxCompactAt n w ≤ K) {y : M} :
    y ∈ levelSpace ρ K ↔
      y ∈ levelSpace (offRep hw ρ) K ∧ y ∈ levelSpace (localRep hw ρ) (localIntGL n w) := by
  have h_cut : cutLevel K w (localIntGL n w) = K :=
    inf_eq_left.2 fun k hk ↦ mem_stdLevel_iff.1 (IsLevel.le hk) w
  rw [← mem_levelSpace_cutLevel_iff hw ρ hK le_rfl, h_cut]

/-- The elements of the group algebra that map the space of vectors fixed by the part of `K` off
`w` to itself act on the vectors of the cut level through their parts off `w`. -/
def offAction (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w) :
    levelAlgebra (offRep hw ρ) K →ₐ[ℂ] End ℂ (levelSpace ρ (cutLevel K w J)) :=
  (levelAction ρ (cutLevel K w J)).comp <|
    ((mapDomainAlgHom ℂ ℂ (offPlace hw)).comp (levelAlgebra (offRep hw ρ) K).val).codRestrict _
      fun a y hy ↦ by
        obtain ⟨h_off, h_local⟩ := (mem_levelSpace_cutLevel_iff hw ρ hK hJ).1 hy
        change ρ.asAlgebraHom (mapDomain (offPlace hw) a) y ∈ levelSpace ρ (cutLevel K w J)
        rw [asAlgebraHom_mapDomain, mem_levelSpace_cutLevel_iff hw ρ hK hJ]
        exact ⟨a.2 y h_off, map_mem_levelSpace_of_commute h_local
          fun x ↦ commute_localRep_offRep hw ρ x a⟩

/-- The elements of the group algebra at `w` that map the space of vectors fixed by `J` to itself
act on the vectors of the cut level. -/
def localAction (hK : maxCompactAt n w ≤ K) (hJ : J ≤ localIntGL n w) :
    levelAlgebra (localRep hw ρ) J →ₐ[ℂ] End ℂ (levelSpace ρ (cutLevel K w J)) :=
  (levelAction ρ (cutLevel K w J)).comp <|
    ((mapDomainAlgHom ℂ ℂ (ofSplitPlace hw)).comp (levelAlgebra (localRep hw ρ) J).val).codRestrict
      _ fun u y hy ↦ by
        obtain ⟨h_off, h_local⟩ := (mem_levelSpace_cutLevel_iff hw ρ hK hJ).1 hy
        change ρ.asAlgebraHom (mapDomain (ofSplitPlace hw) u) y ∈ levelSpace ρ (cutLevel K w J)
        rw [asAlgebraHom_mapDomain, mem_levelSpace_cutLevel_iff hw ρ hK hJ]
        exact ⟨map_mem_levelSpace_of_commute h_off fun k ↦ commute_offRep_localRep hw ρ k u,
          u.2 y h_local⟩

/-- The operator `T⁺` at `w` on the vectors whose level is the stabiliser of the `i`-th coordinate
line at `w` and `K` elsewhere. -/
def raiseAt (hK : maxCompactAt n w ≤ K) (i : n) :
    End ℂ (levelSpace ρ (cutLevel K w (lineStabilizer w i))) :=
  localAction hw ρ hK (lineStabilizer_le_localIntGL w i) ⟨lineHecke w i, fun y hy ↦ by
    simpa only [asAlgebraHom_lineHecke] using lineRaise_mem hy⟩

/-- The operator `T⁻` at `w` on the vectors whose level is the stabiliser of the `i`-th coordinate
line at `w` and `K` elsewhere. -/
def lowerAt (hK : maxCompactAt n w ≤ K) (i : n) :
    End ℂ (levelSpace ρ (cutLevel K w (lineStabilizer w i))) :=
  localAction hw ρ hK (lineStabilizer_le_localIntGL w i) ⟨lineHeckeLower w i, fun y hy ↦ by
    simpa only [asAlgebraHom_lineHeckeLower] using lineLower_mem hy⟩

/-- The mean over `GL_n(𝒪_w)`, from the level that is cut at `w` to the level `K`. -/
def meanAt (hK : maxCompactAt n w ≤ K) (i : n) :
    levelSpace ρ (cutLevel K w (lineStabilizer w i)) →ₗ[ℂ] levelSpace ρ K :=
  (sphericalMean (localRep hw ρ)).restrict fun y hy ↦ by
    obtain ⟨h_off, h_local⟩ := (mem_levelSpace_cutLevel_iff hw ρ hK
      (lineStabilizer_le_localIntGL w i)).1 hy
    rw [mem_levelSpace_iff_offRep_localRep hw ρ hK]
    refine ⟨map_mem_levelSpace_of_commute h_off fun k ↦ ?_, sphericalMean_mem h_local⟩
    simpa only [asAlgebraHom_sphericalMeanElement] using commute_offRep_localRep hw ρ k
      (sphericalMeanElement n w)

end Algebraic

end New


end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.CM.Integrality.LogTheta
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The logarithm of the theta function of a CM lattice and the integral group law

For a CM lattice, `g = -log θ` is the power series of the negative logarithm of its theta function,
read in `ℂ_p`. The file proves integrality statements for `g` and its rescalings; `expSubst f` is
the exponential series evaluated at a series `f` without constant term.

The integrality statements about the ring `𝒪[[y]]` assume that `d` is a prime congruent to `7`
modulo `8` (`PrimeSevenModEight d`). The main imported notions are the following.

* `C.θ`: the translate of the sigma function `C.σ` of the lattice `Λ` by the two-torsion point `t`,
  twisted and normalised to `θ(0) = 1`.
* `C.translatedX` and `C.translatedY`: the coordinates `x(z) = ℘(z + t) - ℘(t)` and
  `y(z) = (℘'(z + t) - a₁ x(z)) / 2` on the cubic `y² + a₁ x y = x³ + x` of the lattice; `y` is a
  parameter at the origin.
* `taylorVia ιₚ f`: the Taylor series of `f` at `0`, read in `ℂ_p` through the place `ιₚ`.
* `C.integralSeriesRing`: the ring `𝒪[[y]]` of integral power series in the series of `y`.
* `normPairClosure d`: the closure in `ℂ_p²` of the set of pairs `(α, α ᾱ)`, for integers `α` of
  `K = ℚ(√-d)`.

## Main definitions and results

* `New.CMLattice.derivative_derivative_negLogTheta`: `g'' = g''(0) + x`.
* `New.CMLattice.rescale_translatedY_mem_of_mem_normPairClosure`,
  `New.CMLattice.expSubst_sub_rescale_mem`: for a limit `(δ, s)` of pairs `(α, α ᾱ)` with `α` an
  integer of `K`, the series `y(δ z)` and `exp (s g(z) - g(δ z))` lie in `𝒪[[y]]`.
* `New.CMLattice.norm_sqrt_mul_coeff_two_negLogTheta_le_one`: `√-d g''(0)` is integral.
* `New.CMLattice.multiSeriesRing`: for linear forms `μ_i`, the ring `𝒪[[y(μ_i z)]]` of integral
  power series in the series `y(μ_i z)`.
* `New.CMLattice.translatedY_add_mem_multiSeriesRing`: the group law is integral.

## Relation to the literature

Known result: the second logarithmic derivative of a theta function is a Weierstrass function up to
a constant. Moreover `θ(α z) / θ(z) ^ (α ᾱ)` is a unit on the formal group.

Known result: the formal group law of a Weierstrass curve has integral coefficients. Source:
Silverman, The Arithmetic of Elliptic Curves, IV.1 and IV.2.
-/

/-!
## The logarithm of the theta function

The addition formula for `θ`, differentiated twice, gives `g'' = g''(0) + x`.
-/

/-! ## The constant coefficient in one variable -/

/-!
## Integral expansions in several variables and the group law

Euler's addition formula gives `y(z₀ + z₁)` as a polynomial in `a₁`, `x(z_i)`, `y(z_i)` and the
inverse of the unit `1 - x(z₀) x(z₁)`.
-/

section EulerAdditionFormula

open _root_.MvPowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries.Finset _root_.Fin

namespace New

section AdditionFormula
variable {A : Type} [CommRing A] (a x₀ y₀ x₁ y₁ u : A)

/-- Euler's formula for the `y`-coordinate of the sum of two points `(x₀, y₀)` and `(x₁, y₁)` on
the cubic `y² + a x y = x³ + x` with origin `(0, 0)`; here `u` stands for `1 / (1 - x₀ x₁)`.
The factor `1 + x₀ x₁ u` then equals `u`; in this form the value at `x₀ = y₀ = 0` is `y₁` for every
`u`. -/
def eulerAddition : A :=
  (1 + x₀ * x₁ * u) ^ 2 * ((1 + x₀ * x₁) * (y₀ + y₁) - a * (y₀ * y₁)) +
    u ^ 3 * ((3 + x₀ * x₁) * (x₀ + x₁) + a ^ 2 * (x₀ * x₁)) * (x₀ * y₁ + x₁ * y₀ + a * (x₀ * x₁))

end AdditionFormula

end New

end EulerAdditionFormula
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.TameSelmerCocycles
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer groups unramified outside a set and cocycles of tamely ramified actions

The file concerns locally constant cocycles of `Gal(Ω/E)`, where `Ω` is the fixed algebraic closure
of `ℚ` and the number field `E` is embedded in it (`EmbeddedNumberField E`), with values in `B ^ n`
for a matrix action `ρ`. It describes membership in the Selmer modules `New.selmerModule ρ S L B`
and how they depend on `S` and `L`. It then studies such cocycles at a place where `ρ` is tamely
ramified, for `B` killed by `ℓ ^ M` with `ℓ ^ M` prime to the place.

## Main definitions and results

* `New.Selmer.mem_selmerModule_iff`: membership spelled out as the cocycle identity, vanishing on
  inertia outside `S`, the relations `L` and local constancy.
* `New.Selmer.mem_selmerModule_of_eq_zero_on_inertiaAbove`: a member for `(S, L)` is a member for
  `(T, K)` when `K ⊆ L` and it vanishes on inertia at the places of `S` outside `T`. The case
  `S ⊆ T` is `New.Selmer.mem_selmerModule_of_subset`.
* `New.Selmer.cocycle_eq_zero_on_inertia_of_tameGenerator`: a cocycle that vanishes at the tame
  generator vanishes on inertia.
* `New.Selmer.length_localCocycles_le`: a bound for the length of the local cocycles
  `New.Selmer.localCocycles`.
* `New.Selmer.exists_conj_side_detects`: at a place prime to `ℓ` or at its complex conjugate, where
  `ρ` is unramified, vanishing at two elements detects vanishing on the decomposition group.

Notions from other files:
* `New.IsPlaceOver A P`: the place `A` of `Ω` lies above the place `P` of the number field.
* `New.IsPlaceOver.tameGenerator`: a chosen generator of tame inertia at `A`.
* `New.IsFrob A q φ`: `φ` fixes `A` and acts as `x ↦ x ^ q` on its residue field; `P.q` is the order
  of the residue field of `P`.
* `New.idOrConjInv b g`: `g` if `b` is true, `(conjGal g)⁻¹` otherwise, where `conjGal g` is the
  conjugate of `g` by a chosen complex conjugation.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts`,
`Lib.ClassField.GaloisCohomology.KummerCyclicClasses`,
`Lib.ClassField.LocalDuality.CrystallineDuality` and `Lib.ClassField.Places.LocalFields` for
sources.
-/

namespace New.Selmer

/-!
## Membership and monotonicity of Selmer modules

`New.selmerModule ρ S L B` is the module of locally constant cocycles `Gal(Ω/E) → B ^ n` for the
map `ρ` to matrices. They vanish on the inertia groups outside `S` (`New.inertiaAbove`) and obey
the linear relations `L`: the function `c` is in `New.obeying L B` if it annihilates each formal
combination of group elements with matrix coefficients in `L`.
-/

section SelmerMembership

open _root_.Matrix.Module

variable {E : Type}
  {Λ n B : Type*} [Field E] [EmbeddedNumberField E] [CommRing Λ] [Fintype n] [DecidableEq n]
  [AddCommGroup B] [Module Λ B]
  {ρ : Gal(Ω/E) → Matrix n n Λ} {S T : Set (FinPlace E)} {L K : Set (Gal(Ω/E) →₀ Matrix n n Λ)}
  {c : Gal(Ω/E) → n → B}

/-- Let `c` lie in the Selmer module for the places `S` and the relations `L`. If `K ⊆ L` and `c`
vanishes on the inertia groups above every place of `S` outside `T`, then `c` lies in the Selmer
module for `T` and `K`. -/
lemma mem_selmerModule_of_eq_zero_on_inertiaAbove (hc : c ∈ selmerModule ρ S L B) (hKL : K ⊆ L)
    (h_unr : ∀ v : FinPlace E, v ∈ S \ T → ∀ g : Gal(Ω/E), g ∈ inertiaAbove {v} → c g = 0) :
    c ∈ selmerModule ρ T K B := by
  obtain ⟨h_cocycle, h_unr_compl, h_obey, h_locConst⟩ := mem_selmerModule_iff.1 hc
  -- A place outside `T` is outside `S` or in `S \ T`; either way `c` vanishes on its inertia.
  have h_unr_target : ∀ g ∈ inertiaAbove Tᶜ, c g = 0 := by
    rintro g ⟨v, hvT, A, hA, hg⟩
    by_cases hvS : v ∈ S
    · exact h_unr v ⟨hvS, hvT⟩ g ⟨v, rfl, A, hA, hg⟩
    · exact h_unr_compl g ⟨v, hvS, A, hA, hg⟩
  exact mem_selmerModule_iff.2 ⟨h_cocycle, h_unr_target,
    mem_obeying.2 fun f hf ↦ mem_obeying.1 h_obey f (hKL hf), h_locConst⟩

/-- The Selmer module grows when more places may ramify and fewer relations are imposed: a member
for the places `S` and the relations `L` is a member for `T ⊇ S` and `K ⊆ L`. -/
lemma mem_selmerModule_of_subset (hc : c ∈ selmerModule ρ S L B) (hKL : K ⊆ L) (hST : S ⊆ T) :
    c ∈ selmerModule ρ T K B :=
  mem_selmerModule_of_eq_zero_on_inertiaAbove hc hKL fun _ ⟨hvS, hvT⟩ ↦ absurd (hST hvS) hvT

end SelmerMembership

/-!
## Cocycles of tamely ramified actions

Locally constant cocycles `c` of `Gal(Ω/E)` for a matrix representation `ρ`, with values in `n → B`,
`B` killed by `ℓ ^ M`, at a place `A` of `Ω` where `ρ` is tamely ramified. The idea is to apply the
structure of tame inertia (`New.IsPlaceOver.tame_inertia`) to the affine action
`New.Selmer.affineAction`, `v ↦ c g + ρ g • v`.
-/

section TameCocycles

open _root_.Equiv.Perm _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.MulAction _root_.LinearMap

variable {ℓ : ℕ} {E : Type} {O n : Type*} [Field E] [EmbeddedNumberField E] [CommRing O]
  [Fintype n] [DecidableEq n] {ρ : Gal(Ω/E) →* Matrix n n O} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}
  {A : ClosurePlace} {B : Type*} [AddCommGroup B] [Module O B] {M : ℕ} {P : FinPlace E}
  {c : Gal(Ω/E) → n → B} {m : ℕ}

variable (ρ L A B) in
/-- The module of restrictions to the decomposition group at `A` of the locally constant cocycles
for `ρ` with values in `B ^ n` that obey the relations `L`. -/
noncomputable def localCocycles : Submodule O (decompGroup Gal(Ω/E) A → n → B) :=
  (selmerModule ρ .univ L B).map (funLeft O (n → B) (decompGroup Gal(Ω/E) A).subtype)

end TameCocycles

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.CocycleCounts
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Counts of trivialised Galois cocycles for projective modules and central scalars

We count trivialised cocycles (`New.DiscreteModule.trivialisedCocycles`) of the absolute Galois
group `G` of a number field `K` (`IsProGalois G K Ω`: `G` acts on `Ω` as its Galois group over `K`)
in a finite module `V`. A trivialised cocycle vanishes on `I` and carries a trivialisation at each
place of `Ω` (the algebraic closure of `ℚ`) above `N` and infinity. Here
`New.IsLargeLevel.SplitPlaces` is the data of finitely many places not dividing `N`, indexed by `ι`,
with Frobenius elements `s.φ i` in `U`. The set `I` is the union of the inertia groups above the
other places not dividing `N`.

## Main definitions and results

* `New.IsLargeLevel.SplitPlaces.card_trivialised_of_isHigmanProjective`: for `V` killed by `l`,
  fixed by `U` and projective over `G ⧸ U` in Higman's sense, given `z`, `n` with `ρ(z) − n`
  injective on `V` and with `z • r − n • r` fixed by `U` for every unit `r` fixed by all `s.φ i`
  with `l • r` a `U`-fixed `N`-unit, at most `#V ^ (#ι + 1)` trivialised cocycles, with equality
  under further hypotheses.
* `New.IsLargeLevel.SplitPlaces.hasFewCocycles_of_central`: let `K` be totally complex and `r ≠ 0`.
  Suppose some `z`, central modulo `U` and with `l`-adic cyclotomic character `1`, satisfies
  `V.FiniteKilledFixedInj (l ^ r) U z 1`. Suppose also that the Frobenii of the split places detect
  roots. Then `V` has at most `#V ^ (#ι + 1)` trivialised cocycles.

Notions from other files:
* `New.DiscreteModule.IsHigmanProjective`: Higman's criterion relative to Q of finite index: some
  additive τ : A → A has ∑ gτg⁻¹ = 1, summed over chosen representatives g of G/Q.
* `New.DiscreteModule.FiniteKilledFixedInj`: The G-module A is finite and killed by n, Q acts
  trivially on it, and ρ(z) − m is injective on it.
* `New.IsLargeLevel.fixedSUnits`: The N-units of the fixed field of U: the N-units of Ω that are
  fixed by U.

## Relation to the literature

An upper bound of the kind the Greenberg–Wiles formula gives when the dual Selmer group vanishes;
the hypothesis on the Frobenii `s.φ i` takes the place of that vanishing. Only this bound is proved
(with a case of equality for projective modules), under the hypothesis that `ρ(z) − n` is injective
on `V`; for modules that are not projective, `n = 1` and `z` is central modulo `U`. No local duality
is used: the dual Selmer group is replaced by linear relations among the values of a cocycle on tame
inertia at the split places.

Source: H. Darmon, F. Diamond, R. Taylor, Fermat's Last Theorem (1995; revised 2007), Thm 2.18–2.19;
A. Wiles, Ann. of Math. 141 (1995), Prop. 1.6; J. S. Milne, Arithmetic Duality Theorems, I 4.10,
5.1; L. Washington, Galois cohomology (1997), Thm 2.
-/

/-!
## The count for a projective module

`New.IsLargeLevel.SplitPlaces.card_trivialised_of_isHigmanProjective` bounds the order of the group
of trivialised cocycles by `#V ^ (#ι + 1)`, with a case of equality, under further hypotheses on `V`
and `z` (`hV_fin`, `h_fix`).

The proof compares the group with the `G ⧸ U`-equivariant maps from (`N`-units) `× ℤ` to `V`. It
uses the reciprocity law `New.IsLargeLevel.SplitPlaces.power_residue_reciprocity` and the unit
theorem `New.IsLargeLevel.dirichlet_fixedSUnits`.
-/

section ProjectiveCount

open _root_.NumberField _root_.GRHReadable.Nat _root_.Nat _root_.NeZero _root_.Fintype _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.GRHReadable.Finset _root_.Finset _root_.Submodule _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.Submodule.AddMonoidHom

attribute [local instance low] Fintype.ofFinite

section SymbolMaps

namespace New.IsLargeLevel

/-- The equivariant maps given by power residue symbols. For `a : ι → V` and `c` fixed by `G` (in
the kernel of the coboundary map `coboundaryMap V.ρ`), the map from (`N`-units) `× ℤ` to `V` given
by `(y, k) ↦ ∑ (i, δ), b (δ y) i • δ⁻¹ (a i) + k • c` is `G ⧸ U`-equivariant, where `W` is the
action of `G ⧸ U` on `V`. -/
noncomputable def symbolIntertwiningMap {G K R : Type} [Group G] [TopologicalSpace G]
    [Field K] [EmbeddedNumberField K] [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
    {l N : ℕ} [Fact l.Prime] {V : DiscreteModule R G} {U : OpenNormalSubgroup G}
    [Module (ZMod l) V] [NeZero N] {ι : Type} [Fintype ι]
    (W : Representation ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) V) (hW : ∀ g : G, ⇑(V.ρ g) = W g)
    (b : fixedSUnits N U →+ ι → ZMod l) :
    (ι → V) × (coboundaryMap V.ρ).toAddMonoidHom.ker →+
      ((fixedSUnitsRep N U).prod
        (Representation.trivial ℤ (G ⧸ U.toOpenSubgroup.toSubgroup) ℤ)).IntertwiningMap W :=
  let β : fixedSUnits N U →+ ι × (G ⧸ U.toOpenSubgroup.toSubgroup) → ZMod l :=
    mk' (fun y (i, δ) ↦ b (fixedSUnitsRep N U δ y) i) (by simp [funext_iff])
  mk' (fun (a, c) ↦
      ⟨.coprod (∑ θ : ι × G ⧸ (U.toOpenSubgroup : Subgroup G),
        .smulRight (.proj θ ∘ₗ β.toIntLinearMap) (W θ.2⁻¹ (a θ.1))) (.smulRight .id c),
        fun δ ↦ by
          -- equivariance: on units shift the index by `δ`; on `ℤ` use that `c` is fixed
          have hc_fixed (g : G) : (c : V) = W g c :=
            (eq_of_sub_eq_zero (congrFun c.prop g)).symm.trans (congrFun (hW g) c)
          ext y
          · simpa [β, ZMod.map_smul] using sum_equiv (.prodCongr 1 (.mulRight δ)) _ _ (by simp)
          · simpa using δ.ind' hc_fixed⟩)
    fun _ _ ↦ by ext <;> simp [sum_add_distrib]

end New.IsLargeLevel

end SymbolMaps

end ProjectiveCount

/-! ## The count for modules with a central scalar -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Grunwald
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Grunwald's theorem in prime degree and CM steps with prescribed local behaviour

The file studies continuous characters `χ : Γ → ℚ/ℤ` of absolute Galois groups `Γ = Gal(Ω/E)` (`Ω`
the algebraic closure; `New.EmbeddedNumberField E`: a number field with an embedding into `Ω`) of CM
fields `E` that are killed by a prime `p`, and the cyclic extensions of degree `p` they cut out.
Grunwald's theorem in prime degree produces such characters with prescribed local behaviour. If `E`
is stably unramified (here: `New.HasPrimitiveRoot5040 E`, a primitive 5040th root of unity lies in
`E`) and the symmetrised character is nonzero and kills inertia above `p`, the field cut out by the
symmetrised character is a step of degree `p` over `E`. Weil data lift to stably unramified CM
extensions `L` whose CM type restricts to that of `E` and whose relative different is prime to the
places fixed by conjugation. Together these results give a step of prime degree with Weil data and a
prescribed completion at a split place.

## Main definitions and results

* `New.grunwald`: a character of the finite ideles of a totally complex field, killed by `p`, agrees
  with a Galois character killed by `p` at finitely many given places, and on the units at every
  place whose norm is not prime.
* `New.QZChar.symmetrise`, `New.QZChar.abelianLift_symmetrise`: for a CM field, the character
  `g ↦ χ g + χ (gᶜ)`; on the Artin symbol of an idele `a` it is `χ a + χ (star a)`.
* `New.QZChar.stepField`: the fixed field of the kernel of `New.QZChar.symmetrise χ`. Instances show
  that it is CM, that a CM type of `E` extends to it (`New.CMTypeOver`) and that it inherits
  `New.HasPrimitiveRoot5040`.
* `New.isStep_stepField`: it is a step of degree `p` over `E` if `New.HasPrimitiveRoot5040 E` holds,
  `χ` is killed by a prime `p`, and `New.QZChar.symmetrise χ` is not zero and kills inertia above
  `p`.
* `New.nonempty_weilData_of_not_dvd_differentIdeal`: if `L` also satisfies
  `New.HasPrimitiveRoot5040`, then `L` has Weil data; in the construction `j` stays, `υ` is composed
  with the norm, and a new idele absorbs the relative different, which is assumed prime to the
  places fixed by conjugation.
* `New.GaloisRep.exists_isStepOfLocalChar`, `New.GaloisRep.exists_step_of_local_char`: given a split
  place `w` below `A` and a nontrivial tame character `χ` of `E_wˣ` killed by a prime `p`, a step
  `E' / E` of degree `p`, again with Weil data, cut out by the symmetrisation of a Galois character
  `ν` that is trivial at `w` and has symmetrisation `χ` there; the only place of `E'` above `w` is
  split and lies under `A`.

Notions from other files:
* `New.locIdele`: The homomorphism sending x ∈ K_v^× to the finite idele with component x at v and 1
  elsewhere; `New.ideleAt v` takes the component at v.
* `New.CMTypeOver`: a CM type of L that restricts to the given CM type of E; the embedding chosen at
  a place extends the one chosen at the place below.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known result: Grunwald–Wang theorem in prime exponent. It is proved over a totally complex field,
and the character also agrees with the given one on units at all primes of degree above one. It
yields a CM extension of prime degree with prescribed tame completion at a split place. Source:
Artin–Tate, Class Field Theory (1968), ch. X; S. Wang, Grunwald–Wang theorem, an effective version,
arXiv 1401.0389 (2014).

See also `Lib.Weil.MixedModel.ZeroTerm`.
-/

/-!
## Lifting Weil data to CM extensions unramified at non-split places

Weil data (`New.WeilData E`) on a CM field `E` consist of an element `j = -j̄` with positive
imaginary part under the CM type `Φ` and with `(1 - j⁻¹) / 2` integral, a finite idele `α` such that
`j α ᾱ` generates the inverse different, and a splitting character `υ` (`New.SplittingChar`) that is
`-1` at the uniformisers of the places fixed by conjugation.
-/

/-! ## A CM step of prime degree with prescribed completion at a split place -/

section GrunwaldStep

open _root_.GRHReadable.New _root_.NumberField _root_.Valued _root_.GRHReadable.New.QZChar

/-- The local behaviour of the Galois character `ν` of `E` that Grunwald's theorem gives in the
proof of `New.GaloisRep.exists_isStepOfLocalChar`, for a character `χ` of `E_wˣ` (`LocField w`)
and a number `p`: `ν` is killed by `p`; under the local Artin map at `w` it is trivial and
`symmetrise ν` is `χ`; and it kills the local units at every finite place that is fixed by
complex conjugation or lies above `p`. -/
structure New.GaloisRep.IsGrunwaldChar {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] (w : FinPlace E) (χ : (LocField w)ˣ →* Multiplicative QZ) (p : ℕ)
    (ν : QZChar Gal(Ω/E)) : Prop where
  /-- The character `ν` is killed by `p`. -/
  nsmul_eq_zero : p • ν = 0
  /-- Under the local Artin map at `w`, the character `ν` is trivial. -/
  abelianLift_artinAt (x : (LocField w)ˣ) : abelianLift ν (artinAt Gal(Ω/E) w x) = 1
  /-- Under the local Artin map at `w`, the character `symmetrise ν` is `χ`. -/
  abelianLift_symmetrise_artinAt (x : (LocField w)ˣ) :
    abelianLift (symmetrise ν) (artinAt Gal(Ω/E) w x) = χ x
  /-- At a place `u` fixed by conjugation or above `p`, the character `ν` kills the local units. -/
  abelianLift_artinMap_locIdele (u : FinPlace E) (x : (LocField u)ˣ)
    (hu : star u = u ∨ (p : 𝓞 E) ∈ u.asIdeal) (hx : v x.val = 1) :
    abelianLift ν (artinMap Gal(Ω/E) (locIdele u x)) = 1

end GrunwaldStep
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cyclotomic.OddSha
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.OddPart end GRHReadable.New.OddPart
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Detecting unramified cocycles and a uniform bound for a model of the odd part of Ш

Let E be a number field inside ℚ(μ_N) and let l be a prime. Polynomially many elements of the
absolute Galois group of E detect the locally constant cocycles of a Tate twist that take values in
O / lⁿ and are unramified outside l. For a CM field E inside ℚ(μ_N), this gives one integer X of
explicit size whose valuation bounds the length of a module of odd cocycles at every prime l.

## Overview of this theory

For a CM field `E` inside `ℚ(μ_N)`, and `O` the integers of a finite extension of `ℚ_ℓ` with enough
roots of unity for the characters mod `N`, `New.Selmer.shaOdd` is a module of cocycles of `Gal(Ω/E)`
with values in `O/ℓⁿ(-e)`, modelled on the odd part of `Ш¹(E, O/ℓⁿ(-e))`; no comparison with `Ш¹` is
proved. For `e = 0` it consists of the everywhere unramified homomorphisms. Here `ℓ` is a prime and
`e, n ≥ 0`.

* `New.exists_length_shaOdd_le`: for each `t ≥ 0` there is an integer `X`, depending on `E`, `N` and
  `t`, with `0 < X ≤ 2^(4T²⁷) h_E`. Here `T = N + t + 3` and `h_E` is the class number of `E`. The
  length of `New.Selmer.shaOdd` over `O` is at most `v_O(X)` for all `ℓ`, `O`, `n` and all `e < t`.

No equality of characteristic ideals (the main conjecture of Mazur and Wiles) is proved.

Proof outline: 1. `Voronoi`: `New.OddPart.exists_isStickelbergerBound` gives, for `e ≥ 1`, an
integer `0 < X ≤ 2^((N+e+3)⁶)` satisfying `New.OddPart.IsStickelbergerBound N e X`. This is a
bounded divisibility of twisted Stickelberger sums.

2. `Stickelberger`: `New.OddPart.exists_isJacobiFamily` fixes a prime `p`, a place `B` above `p` and
   any `c ∈ ℕ`. It builds a map `J` from `ℚ/ℤ` to units, a variant of Jacobi sums. For `p ≡ 1 mod M`
   and `Mx = 0`, `J(x)` is a unit at places not above `p`. It has absolute value one in every
   complex embedding. Its order at `B` is `New.OddPart.floorDiff c x`. It also satisfies Galois and
   product relations.
3. `Kolyvagin.DerivativeCocycles`: `New.OddPart.exists_isKolyvaginSystem` builds
   `cyc^(e+1)ψ`-cocycles `κ_S : G_ℚ → O/ℓⁿ`. Here `cyc` is the `ℓ`-adic cyclotomic character and `ψ`
   a Dirichlet character mod `N`. The sets `S` range over subsets of a finite set `P` of primes
   `≡ 1 mod cNℓⁿ`, and `p ≡ 1 mod Nℓⁿ∏P`. For `q ∈ P ∖ S` and a place `A` above `q`, the value of
   `κ_S` at a Frobenius at `A` is a value of `κ_{S∪{q}}` on inertia at `A`.
4. `Kolyvagin.ReciprocityComponentBounds`: take `e ≥ 1` and `cycᵉψ` odd. Then `4X²` kills
   `New.OddPart.component`, a set of cocycles `G_ℚ → O/ℓ^ν` attached to `cycᵉψ`
   (`New.OddPart.nsmul_component_eq_zero`, an analogue of Stickelberger's theorem). If moreover
   `ℓ > N + e + 3`, there are `v_ℓ(X) + 1` elements of `G_ℚ` with the following property: a cocycle
   in the component vanishing at all of them is zero
   (`New.OddPart.exists_detecting_points_component`).
5. `OddSha`: for `e > 0`, the group is split by characters `ψ`, and step 4 gives an integer killing
   `New.Selmer.shaOdd`. A bounded number of suitable elements of `G_E` suffice to test whether a
   cocycle is zero. For small `ℓ` this uses ray classes, and for large `ℓ` it uses step 4. Together
   these bound the length. For `e = 0`, the class number `h_E` serves.

## Main definitions and results

* `New.OddPart.exists_detecting_points_cocycles`: the detecting set and the bound on its size.
* `New.OddPart.nsmul_shaOdd_eq_zero_of_isStickelbergerBound`: an integer that kills
  `New.Selmer.shaOdd` for e ≠ 0, at every prime l.
* `New.OddPart.length_shaOdd_le_of_le_sq`, `New.OddPart.length_shaOdd_le_of_sq_lt`: the bounds on
  the length for small and for large primes l.

Notions from other files:
* `Ω`: the fixed algebraic closure of ℚ; `Gal(Ω/E)` is its group of automorphisms
  over `E`, the absolute Galois group of `E`.
* `New.Selmer.tateTwist`: the rank-one representation O(−e), the character cyc^{−e} with values in
  O, as 1 × 1 matrices.
* `New.conjGal`: the endomorphism g ↦ c g c of Gal(Ω / E), where c is `New.cmConj`, the complex
  conjugation fixed in Gal(Ω / ℚ); a cocycle z is odd if z (c g c) = -z g.

## Relation to the literature

For large `l` a bound of this kind follows from the Iwasawa main conjecture of Mazur and Wiles; only
an upper bound for the length at finite level, by an integer of explicit size, is proved here. One
non-zero integer serves at all primes, 2 included; small primes are handled by a crude count of
generators of the ray class group. Source: B. Mazur, A. Wiles, Class fields of abelian extensions of
Q, Invent. Math. 76 (1984); C. Greither, Ann. Inst. Fourier 42 (1992), Thm 3.2.
-/

/-! ## Few Galois elements detecting unramified cocycles -/

/-!
## A uniform explicit bound on a model of the odd part of Ш for CM subfields of ℚ(μ_N)

For e = 0 the class number serves. For e > 0 a cocycle is split into components over ℚ by characters
mod N. The odd components are killed by an integer of Stickelberger type, and few points detect the
cocycle.

Conventions: `New.Selmer.shaOdd` is the module of locally constant cocycles that are unramified
outside l, vanish on `New.Selmer.shaLocalSet` above l and, for e ≠ 0, are odd.
`New.cyclotomicPowDirichlet l e ψ` is the character cyc ^ e · ψ of Gal(Ω / ℚ).
`New.OddPart.component` is the module of cocycles for its inverse with the matching local
conditions.
-/

section OddShaBound

open _root_.Module _root_.IsDiscreteValuationRing _root_.GRHReadable.New _root_.GRHReadable.New.OddPart _root_.GRHReadable.New.Selmer _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.DirichletCharacter _root_.NeZero _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.MulAut _root_.NumberField _root_.Pointwise _root_.GRHReadable.Function _root_.Function

/-- The case `e = 0`. Let `E` be a CM number field, `l` a prime, `O` a ring with
`PadicIntegerRing O l` (the integer ring of a finite extension of `ℚ_l`) and `n : ℕ`. The module
`shaOdd l E O 0 n` consists of the continuous homomorphisms `Gal(Ω/E) → O / lⁿ` that are unramified
at every place. Its length over `O` is at most `addVal O (classNumber E)`, the valuation in `O` of
the class number of `E`. -/
lemma New.length_shaOdd_zero_le_addVal_classNumber (E : Type) [Field E] [NumberField E]
    [IsCMField E]
    [Algebra E Ω] (l : ℕ) [ThePrime l] (O : Type) [CommRing O] [PadicIntegerRing O l] (n : ℕ) :
    length O (shaOdd l E O 0 n) ≤ addVal O (classNumber E) := by
  -- `exists_detecting_points_hom` with `S = ∅` gives points `p i` and integers `m i` whose product
  -- divides the class number, such that every unramified homomorphism `z` has `m i • z (p i) = 0`
  -- and is zero if it vanishes at all `p i`.
  obtain ⟨ι, _, p, m, -, h_dvd, h_detect⟩ :=
    exists_detecting_points_hom Gal(Ω/E) (∅ : Set (FinPlace E)) 0 (by simp [iInf_of_isEmpty])
  have h_pts (z : Gal(Ω/E) → Unit → QuotSpan (l ^ n : O)) (hz : z ∈ shaOdd l E O 0 n) :
      (∀ i, m i • z (p i) = 0) ∧ ((∀ i, z (p i) = 0) → z = 0) := by
    obtain ⟨h_above, -, h_selmer⟩ := mem_shaOdd.mp hz
    obtain ⟨h_cocycle, h_unram, -, h_loc⟩ := mem_selmerModule_iff.mp h_selmer
    refine h_detect
      { isLocallyConstant := h_loc
        map_mul := by simpa [tateTwist] using h_cocycle
        nsmul_eq_zero := fun g ↦ zero_smul ℕ (z g)
        unramified := fun v _ g hg ↦ ?_ }
    -- `z` kills inertia above `l` by the local condition, and elsewhere as it is unramified.
    by_cases hl : v ∈ placesDividing E l
    · exact h_above g ⟨_, v.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.mpr hl, hg⟩
    · exact h_unram g ⟨v, hl, _, v.isPlaceOver_placeOver, hg⟩
  calc length O (shaOdd l E O 0 n) ≤ addVal O (∏ i, m i : ℕ) :=
      length_le_of_detecting_points (LinearEquiv.funUnique Unit O _)
        (fun z hz ↦ (h_pts z hz).left) fun z hz ↦ (h_pts z hz).right
    _ ≤ addVal O (classNumber E) :=
      addVal_le_iff_dvd.mpr (Nat.cast_dvd_cast (by simpa [iInf_of_isEmpty] using h_dvd))

/-- The size of the integer in `New.exists_length_shaOdd_le`. Let `y = N + t + 3` and let
`X e ≤ 2 ^ (N + e + 3) ^ 6` for `e ≠ 0`. Then the product over `0 < e < t` of `4 φ(N) · 4 (X e)²`,
raised to the power `y ^ 20`, is at most `2 ^ (4 y ^ 27)`: each factor is at most `2 ^ (4 y ^ 6)`,
and there are at most `y` factors. -/
lemma prod_Ioo_pow_le_two_pow_of_le_two_pow {N t y : ℕ} {X : ℕ → ℕ} (hy : N + t + 3 = y)
    (hX_le : ∀ e : ℕ, e ≠ 0 → X e ≤ 2 ^ (N + e + 3) ^ 6) :
    (∏ e ∈ Ioo 0 t, 4 * φ N * (4 * X e * X e)) ^ y ^ 20 ≤ 2 ^ (4 * y ^ 27) := by
  have hY (e : ℕ) (he : e ∈ Ioo 0 t) : 4 * φ N * (4 * X e * X e) ≤ 2 ^ (4 * y ^ 6) := by
    obtain ⟨he_pos, he_lt⟩ : 0 < e ∧ e < t := mem_Ioo.mp he
    have hXe : X e ≤ 2 ^ y ^ 6 := (hX_le e he_pos.ne').trans
      (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (by lia) 6))
    have h16 : 4 * φ N * 4 ≤ 2 ^ (2 * y ^ 6) := by grind [Nat.lt_two_pow_self, Nat.totient_le]
    calc 4 * φ N * (4 * X e * X e) = 4 * φ N * 4 * X e * X e := by ring
      _ ≤ 2 ^ (2 * y ^ 6) * 2 ^ y ^ 6 * 2 ^ y ^ 6 := by gcongr
      _ = 2 ^ (4 * y ^ 6) := by ring
  calc
    (∏ e ∈ Ioo 0 t, 4 * φ N * (4 * X e * X e)) ^ y ^ 20 ≤ ((2 ^ (4 * y ^ 6)) ^ y) ^ y ^ 20 := by
      grw [prod_le_pow_card (Ioo 0 t) _ (2 ^ (4 * y ^ 6)) hY,
        pow_le_pow_right₀ Nat.one_le_two_pow ((Nat.card_Ioo 0 t).trans_le (by lia : t - 0 - 1 ≤ y))]
    _ = 2 ^ (4 * y ^ 27) := by ring

/-- An annihilator and detecting points bound the length. Let `E` be a CM field and `l` a prime. If
a natural number `m` kills `New.Selmer.shaOdd` with values in `O / lⁿ(-e)`, and only `0` vanishes
at all of the at most `k` points `p i`, then the length is at most the valuation of `m ^ k`:
evaluation at the points embeds the module in copies of the `m`-torsion of `O / lⁿ`. -/
lemma New.OddPart.length_shaOdd_le_addVal_pow {E : Type} [Field E] [NumberField E] [IsCMField E]
    [Algebra E Ω] {l : ℕ} [ThePrime l] {O : Type} [CommRing O] [PadicIntegerRing O l]
    {e n m k : ℕ} (h_kill : ∀ z ∈ shaOdd l E O e n, m • z = 0) {ι : Type} [Fintype ι]
    (p : ι → Gal(Ω/E)) (h_card : Fintype.card ι ≤ k)
    (h_detect : ∀ z ∈ shaOdd l E O e n, (∀ i : ι, z (p i) = 0) → z = 0) :
    length O (shaOdd l E O e n) ≤ addVal O (m ^ k : ℕ) := by
  calc
    length O (shaOdd l E O e n) ≤ addVal O (∏ _i : ι, m : ℕ) :=
      length_le_of_detecting_points (LinearEquiv.funUnique Unit O (QuotSpan (l ^ n : O)))
        (fun z hz i ↦ congrFun (h_kill z hz) (p i)) h_detect
    _ ≤ addVal O (m ^ k : ℕ) :=
      addVal_le_iff_dvd.mpr (cast_dvd_cast (by simpa using pow_dvd_pow m h_card))

end OddShaBound
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.DivisibleSelmerModules
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Ideal end GRHReadable.Ideal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer modules with divisible coefficients

`O` is a discrete valuation ring and `New.Selmer.DivisibleQuot O` is the module `Frac(O) / O`. For a
matrix-valued function `ρ` on the Galois group `Gal(Ω/E)` of `Ω` over the number field `E`
(`EmbeddedNumberField E`) with entries in `O` and `a ≠ 0`, the Selmer module with coefficients in
`O / a` is identified with the `a`-torsion of the Selmer module with coefficients in `Frac(O) / O`,
so it is no longer than the latter.

## Main definitions and results

* `New.Selmer.comp_mem_selmerModule_iff`, `New.Selmer.selmerModuleMapOfInjective`: an injective map
  of coefficient modules preserves and reflects the Selmer conditions, and so maps Selmer modules
  injectively.
* `New.Selmer.length_torsionBy_selmerModule`: if the map identifies `O / a` with the `a`-torsion of
  the coefficients, the Selmer module with coefficients in `O / a` has the length of the `a`-torsion
  of the other.
* `New.Selmer.divisibleSelmerLength`, `New.Selmer.length_le_divisibleSelmerLength`: the length of
  the Selmer module with coefficients in `Frac(O) / O` (for `E` with `CMFieldWithRoot5040 E`), which
  bounds the lengths of those with coefficients in `O / a`.

Notions from other files:
* `New.selmerModule ρ S L B`: the locally constant cocycles for `ρ` with values in `B ^ n` that are
  unramified outside `S` and obey the linear relations `L`.

## Relation to the literature

Known. The comparison of Selmer groups with coefficients in `O / a` and in `Frac(O) / O` is
standard; here it is immediate, because cocycles are counted and not classes.
-/

noncomputable section

namespace New.Selmer

section SelmerLevels

open _root_.Module _root_.Submodule _root_.GRHReadable.Ideal _root_.Ideal _root_.IsDiscreteValuationRing _root_.LinearMap

variable {O : Type} [CommRing O]
  {E n : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
  {B B' : Type} [AddCommGroup B] [Module O B] [AddCommGroup B'] [Module O B']

/-- An injective map `f` of coefficient modules preserves and reflects the Selmer conditions:
`f ∘ z` is in the Selmer module (the locally constant cocycles for `ρ` that are unramified outside
the set `S` of finite places and obey the relations `L`) if and only if `z` is. -/
lemma comp_mem_selmerModule_iff {f : B →ₗ[O] B'} (hf : Function.Injective f)
    {z : Gal(Ω/E) → n → B} :
    (fun (g : Gal(Ω/E)) (i : n) ↦ f (z g i)) ∈ selmerModule ρ S L B' ↔
      z ∈ selmerModule ρ S L B := by
  have h_obeying (R : Set (Gal(Ω/E) →₀ Matrix n n O)) :
      (fun (g : Gal(Ω/E)) (i : n) ↦ f (z g i)) ∈ obeying R B' ↔ z ∈ obeying R B := by
    simp only [comp_mem_obeying_iff, mem_obeying (c := z), map_eq_zero_iff f hf, funext_iff,
      Pi.zero_apply]
  have h_locallyConstant :
      IsLocallyConstant (fun (g : Gal(Ω/E)) (i : n) ↦ f (z g i)) ↔ IsLocallyConstant z :=
    ⟨fun h ↦ IsLocallyConstant.desc z (fun v : n → B ↦ f ∘ v) h hf.comp_left,
      fun h ↦ h.comp fun v : n → B ↦ f ∘ v⟩
  -- The Selmer module is cut out by a set of relations and by local constancy.
  simp only [selmerModule, Submodule.mem_inf]
  exact and_congr (h_obeying _) h_locallyConstant

/-- The map of Selmer modules `z ↦ f ∘ z` induced by an injective map `f` of coefficient
modules. -/
def selmerModuleMapOfInjective {f : B →ₗ[O] B'} (hf : Function.Injective f) :
    selmerModule ρ S L B →ₗ[O] selmerModule ρ S L B' :=
  ((f.compLeft n).compLeft Gal(Ω/E)).restrict fun (_ : Gal(Ω/E) → n → B) hz ↦
    (comp_mem_selmerModule_iff ρ S L hf).2 hz

end SelmerLevels

section DivisibleLength

variable {E O n : Type} [Field E] [CMFieldWithRoot5040 E] [CommRing O] [DVR O] [Fintype n]
  [DecidableEq n]
  {ρ : Gal(Ω/E) → Matrix n n O} {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}

variable (ρ S L) in
/-- For `E` a CM field containing the 5040th roots of unity (`CMFieldWithRoot5040`), the length over
`O` of the Selmer module with coefficients in `Frac(O) / O`: the locally constant cocycles for `ρ`
that are unramified outside `S` and obey the relations `L`. -/
noncomputable def divisibleSelmerLength : ℕ∞ :=
  Module.length O (selmerModule ρ S L (DivisibleQuot O))

end DivisibleLength

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.LinearAlgebra.BlockEmbeddings
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Extending columns, block matrices and block embeddings

For an embedding `ι : r ↪ n` of index sets, `New.inclMatrix k ι` has the standard basis vectors
`e (ι j)` as columns. Such a map splits `n` into two blocks, and the file studies the corresponding
block matrices. Over a field, independent columns extend to an invertible matrix. The embedding
`a ↦ diag(a, 1)` of unitary groups of sign matrices is a proper map, and the norm of a block
diagonal matrix is the larger of those of its blocks, for the L² operator norm.

## Main definitions and results

* `New.extendGL`: the embedding g ↦ diag(g, 1); `New.submatrix_extendGL` and
  `New.extendGL_apply_of_notMem_range` give its block g and its rows outside that block.
* `New.rangeParabolic`, `New.mem_rangeParabolic_iff`: the opposite parabolic for the two blocks, and
  its description in entries.
* `New.index_rangeParabolic_mul_card_GL`, `New.index_stabilizer_inclMatrix`: the index of the
  opposite parabolic times |GL_r(R)| is the index of the group that fixes the basis vectors of
  the first block, and over a finite field the latter index is computed.
* `New.residueDatum`: a function of adelic matrices given by their reductions at a family of
  places.
* `New.DiscreteSeries.isProperMap_inl`: the embedding `a ↦ diag(a, 1)` is a proper map.

Notions from other files:
* `New.parabolic`: the subgroup of GL_n(R) of matrices that are block upper triangular for a given
  level function on the indices.
* `New.U`, `New.U.sum`: U(J) is the group of g with gᴴJg = J; for a block diagonal sum J'' of J
  and J', `New.U.sum` is the homomorphism U(J) × U(J') → U(J'') sending (g,h) to diag(g,h).
-/

noncomputable section

/-!
## Extension of independent columns to an invertible matrix
-/

section ExtendColumns

open _root_.GRHReadable.Matrix _root_.Matrix _root_.LinearEquiv _root_.Submodule

namespace New

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n] (ι : r ↪ n)

/-- A matrix b over a field with linearly independent columns extends to an invertible matrix u:
column ι(j) of u is column j of b. -/
lemma exists_GL_mul_inclMatrix {k : Type*} [Field k] {b : Matrix n r k}
    (h : Function.Injective b.mulVecLin) :
    ∃ u : GL n k, u.val * inclMatrix k ι = b := by
  -- Both matrices are injective as linear maps, so their ranges are isomorphic. Extend this
  -- isomorphism to an automorphism `g` of `n → k` and take its matrix.
  let e : (r → k) ≃ₗ[k] LinearMap.range (inclMatrix k ι).mulVecLin :=
    ofInjective _ (inclMatrix_mulVecLin_injective ι k)
  obtain ⟨g, hg⟩ := exists_linearEquiv_restrict_eq (e.symm ≪≫ₗ ofInjective b.mulVecLin h)
  have h_apply (v : r → k) : g (inclMatrix k ι *ᵥ v) = b *ᵥ v := by
    simpa [e] using (hg (e v)).symm
  refine ⟨.mk'' g.toMatrix' (by simp [← coe_det]), ?_⟩
  simp [ext_iff_mulVec, ← mulVec_mulVec, h_apply]

end New

end ExtendColumns

/-!
## The embedding diag(g, 1), the opposite parabolic and residue data

Here `u : r → n` is a map of index sets, mostly an embedding.
-/

/-!
## The block embedding of unitary groups

`New.U.inl` embeds `New.U (New.signMatrix ε)`, the unitary group of the diagonal matrix of signs
`ε`, into the group `New.U (New.signMatrix (Sum.elim ε η))` of the concatenated signs, by
`a ↦ diag(a, 1)`.
-/

/-!
## Norms of block diagonal matrices and properness of block embeddings

Two facts on block diagonal matrices; all norms are `L²` operator norms.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Periods.DescentVanishing
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vanishing theta descents for unitary groups: Fourier coefficients and periods

This file defines the predicate `New.SiegelWeil.DescentsVanish`, the vanishing of all theta descents
of a function on `U(V)(𝔸)` to `U(W)(𝔸)` for data that are vacua above given places. It studies the
Fourier coefficients of theta lifts between unitary groups along the centre of the unipotent
radical. These coefficients are written as sums over rational frames. Then, for an invertible Gram
matrix, Witt's theorem writes them as integrals modulo a stabiliser.

## Main definitions and results

* `New.SiegelWeil.DescentsVanish`: the descents of `Y` vanish for all data that are vacua above the
  places of `S`.
* `New.Space.Splitting.centreCoeff_integral_eq_tsum`: the coefficient at `j β` keeps the frames `x`
  with Gram matrix `β`.
* `New.SiegelWeil.integral_blockEmb_eq_zero_of_descentsVanish`: split `V = V″ ⊕ V°` into blocks of
  ranks `n₁` and `n₂`. Let `o₁` be the frame of `V″` and `I(h)` the period over `[U(V°)]` of the
  right translate by `h`. The vanishing of a Fourier coefficient of the descents makes `I`, times a
  weight, orthogonal to every additive character of the frame `h⁻¹ o₁` that ignores its components
  at the places of `T` and their conjugates, hence, by Stone–Weierstrass, to every continuous
  function of these characters. On the support of the weight `I` is such a function, so it vanishes
  there.

Notions from other files:
* `New.𝒮`: the Banach space of data on which the Weil representation of a hermitian space acts;
  `New.Space.projOn` projects it on the vectors that are vacua above a set of finite places and
  their conjugates.
* `New.pairTheta W V a b f`: the theta kernel on `U(W)(𝔸) × U(V)(𝔸)` of a datum `f` on `Hom(W, V)`,
  twisted by the characters `a`, `b` of `U(1)`. `New.pairThetaKer` bundles it, and `New.Space.lift`
  for `(pairThetaKer W V a b).swap` integrates a function on `U(V)(𝔸)` against it.
* `New.Space.Splitting.radicalCentre`: the parametrisation of the centre of the unipotent radical by
  adelic `p × p` matrices; `centreCoeff T F g` is the mean of `ψ (tr (T M)) * F (z M * g)` over the
  `M` modulo rational matrices, `z` being this parametrisation.
* `New.WeilData.upsilonU1`: the restriction of the splitting character υ to the norm-one ideles.

## Relation to the literature

Known result: Fourier coefficients of theta lifts as periods over stabilisers. Here a single
non-degenerate coefficient of a theta lift to a split unitary group is unfolded once by Witt's
theorem. Hence a form on the definite U(n) orthogonal to the theta kernels of the split space has
zero period over the complementary unitary group. Source: P. Walls, The theta correspondence,
periods of automorphic forms and special values of standard automorphic L-functions, arXiv
1501.01565 (2015), Prop. 2.1.1; S. Rallis, On the Howe duality conjecture, Compositio Math. 51
(1984) 333–399.
-/

/-! ## Vanishing of descents -/

/-!
## Fourier coefficients of a theta integral via rational frames

Fourier coefficients of the theta lift of `y` from `U(V)` to `U(W)`, where `W` has the splitting `D`
(`New.Space.Splitting`) with isotropic frames of rank `p`. The element `j` of `E` is the imaginary
element of `New.WeilData`.
-/

/-!
## Vanishing of periods over a block subgroup

`stdSpace E n` is the definite space with Gram matrix `1`, and `(stdSpace E n).Γ` is its group of
rational points. `(stdSpace ..).quotMeasure` is the measure on the quotient by it. `New.G.blockEmb`
is the block-diagonal embedding of `U(n₁) × U(n₂)` in `U(n)`. The three groups are those of `V″`,
`V°` and `V = V″ ⊕ V°`.

The Fourier coefficient at the unit matrix is unfolded and integrated over `[U(n₂)]`
(`DescentsVanish.integral_frameChar_mul_blockPeriod_eq_zero`). Then the datum is varied, and the
Stone–Weierstrass theorem replaces the characters `ψ_u` by a continuous function `χ` of them that
equals the complex conjugate of the period wherever `frameWeight` is nonzero, so
`frameWeight · |I|²` has integral zero.
-/

namespace New.SiegelWeil

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Gf _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.G _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.ContinuousMap _root_.MeasureTheory.ContinuousMap _root_.GRHReadable.AddChar _root_.AddChar

variable {E n n₁ n₂ : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (o : n₁ ⊕ n₂ ≃ n)
  (hs : (1 : n → ℤˣ) ∘ o = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))

/-- The embedding `h₂ ↦ diag(1, h₂)` of the unitary group of the second block of the splitting
`n₁ ⊕ n₂ ≃ n` in that of the whole space. -/
noncomputable def secondBlock : G E (1 : n₂ → ℤˣ) →* G E (1 : n → ℤˣ) :=
  (blockEmb hs).comp (.inr (G E (1 : n₁ → ℤˣ)) (G E (1 : n₂ → ℤˣ)))

/-- The period `I(h) = ∫ Y(diag(h₁, h₂) h) dh₂` over the adelic quotient `[U(n₂)]`, for a fixed
`h₁`. -/
noncomputable def blockPeriod (Y : G E (1 : n → ℤˣ) → ℂ) (h₁ : G E (1 : n₁ → ℤˣ))
    (h : G E (1 : n → ℤˣ)) : ℂ :=
  ∫ h₂ : G E (1 : n₂ → ℤˣ), Y (blockEmb hs (h₁, h₂) * h) ∂(stdSpace E n₂).quotMeasure

end New.SiegelWeil
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.AuxiliaryPrimes
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Auxiliary primes, anticyclotomic characters, slopes and ties

The setting is a CM field `E` and anticyclotomic characters of `Gal(Ω/E)` with values in `ℤ/q`. The
file defines data at auxiliary primes and sets of auxiliary primes. Chebotarev's theorem yields
auxiliary primes carrying such data.

## Main definitions and results

* `New.IsAuxPrimeDataAt`: a prime `P ≠ P̄` of norm `≡ 1 mod q` outside `T`, with a Frobenius
  element, a generator of tame inertia and a character to `ℤ/q` that comes from an idele class
  character of level `P` (`New.IsFromU1`).
* `New.IsAuxiliary`: finite sets of primes of prime norm, disjoint from their conjugates, with
  neither the primes nor their conjugates in `S`.
* `New.Selmer.exists_anticyclotomicChar_of_frob_fixes_roots`: a Galois character that sends the tame
  generator above a prime `P` to the generator `1 ∈ ℤ/q` and comes from an idele class character of
  level `P`.
* `New.Selmer.exists_isAuxPrimeDataAt`: an auxiliary prime `P` of `E` of prime norm with data
  `New.Selmer.AuxPrimeData`. These include a Frobenius element close to a given element of the
  normal closure of the inertia groups at the places of a finite set `R` outside `S ∪ S̄` and not
  above `ℓ`, and a character of `Gal(Ω/E)` to `ℤ/ℓ^N` that is trivial at this Frobenius element. The
  data satisfy `New.IsAuxPrimeDataAt` for every `T` contained in `S ∪ {v ∣ ℓ}`.
* `New.Selmer.IsTiedPrimes`: a set `J` of auxiliary primes with their data (place, tame generator
  `γ = tameGenerator`, Frobenius `φ = frob`, character, slopes) and a first prime `P₀`.
* `New.Selmer.tieRelations`: the relations `z γ = s • z φ` imposed on cocycles at the primes of `J`
  and their conjugates.

Notions from other files:
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver.tameGenerator`: a chosen generator of tame inertia at a place above `w`, as an
  element of the inertia group.
* `New.idOrConjInv`: `g` if `b` is true, and `g^{-c} = (conjGal g)⁻¹` if `b` is false.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` and `New.Congruences.Selmer.Descent` for related work.
-/

noncomputable section

/-!
## Auxiliary prime data and auxiliary sets of primes
-/

/-!
## An anticyclotomic character ramified at a new prime with prescribed Frobenius

`P` comes from Chebotarev's theorem so that, for a suitable finite set `T` of places, all `T`-units
are `ℓ^N`-th powers modulo `P`. The discrete logarithm at `P` then descends to idele classes.
-/

/-!
## Auxiliary primes with slopes, and ties

Statements about a prime and its conjugate are indexed by `b : Bool` through `New.idOrConjInv`.

* `New.Selmer.pointChar`: the character `g ↦ ∏ j, y j ^ h j g` for `q`-th roots of unity `y j`.
-/

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.Module _root_.Fintype _root_.Matrix.Module

open scoped _root_.Classical in
/-- A set of tied primes for the finite set `S₀` of places records the auxiliary primes chosen so
far: a set `J` that consists of a first prime `P₀`, whose Frobenius element lies in `W`, and later
primes. Each prime `v ∈ J` carries the data `(x v).1` (place, Frobenius element, tame generator,
character to `ℤ / ℓ ^ N`) and a slope `(x v).2 i` for each datum `i`. One set `J` serves all data:
the primes chosen for datum `i` are those with a nonzero slope, and there the Frobenius elements
satisfy the given condition `U i` (typically: they act trivially on the datum `i`). -/
structure IsTiedPrimes (ℓ : ℕ) {E ι O : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] [CommRing O]
    (S₀ : Finset (FinPlace E)) (U : ι → Gal(Ω/E) → Prop) (W : Set Gal(Ω/E)) (N : ℕ)
    (P₀ : FinPlace E) (J : Finset (FinPlace E))
    (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)) : Prop where
  /-- `J` is a set of auxiliary primes for `S₀`. -/
  auxiliary : IsAuxiliary S₀ J
  /-- The first prime `P₀` lies in `J`. -/
  first_mem : P₀ ∈ J
  /-- At each `v ∈ J` the first component is a place over `v`, a Frobenius, the tame generator
  and the character attached to them. -/
  isAuxPrimeDataAt : ∀ v ∈ J, IsAuxPrimeDataAt (placesDividing E ℓ) v (x v).1
  /-- For `v ≠ P₀` in `J`, the Frobenius at `v` has value `1` in `ℤ / ℓ ^ N` under the character of
  `P₀` and value `0` under the characters of the other primes of `J`. -/
  char_frob_eq_ite : ∀ v ∈ J, v ≠ P₀ → ∀ w ∈ J,
    (x w).1.character (x v).1.frob = if w = P₀ then Multiplicative.ofAdd 1 else 1
  /-- The Frobenius element of the first prime lies in `W`. -/
  first_frob_mem : (x P₀).1.frob ∈ W
  /-- The first prime has slope `0` for every datum. -/
  first_slope : (x P₀).2 = 0
  /-- The primes of `S₀` and the later primes do not divide the norm of the first prime, so that the
  Greenberg–Wiles count can choose its extra primes away from the first prime. -/
  notMem_placesDividing : ∀ v : FinPlace E, v ∈ S₀ ∨ v ∈ J ∧ v ≠ P₀ → v ∉ placesDividing E P₀.q
  /-- Where the slope for datum `i` at `v` is not zero, `U i` holds at `φ_v = (x v).1.frob` and at
  `φ_v^{-c}`. -/
  frob_of_slope_ne_zero : ∀ v ∈ J, ∀ i : ι,
    (x v).2 i ≠ 0 → U i (x v).1.frob ∧ U i (conjGal (x v).1.frob)⁻¹

/-- If a tied prime has a nonzero slope, its Frobenius `φ_v` and the inverse `φ_v^{-c}` of its
conjugate satisfy the chosen condition. -/
lemma IsTiedPrimes.apply_idOrConjInv_of_slope_ne_zero {ℓ : ℕ} {E ι O : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E]
    [CommRing O] {S₀ : Finset (FinPlace E)} {U : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {N : ℕ}
    {P₀ : FinPlace E} {J : Finset (FinPlace E)}
    {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} (hJ : IsTiedPrimes ℓ S₀ U W N P₀ J x)
    {v : FinPlace E} (hv : v ∈ J) {i : ι} (h_slope : (x v).2 i ≠ 0) (b : Bool) :
    U i (idOrConjInv b (x v).1.frob) := by
  obtain ⟨h_frob, h_conj⟩ := hJ.frob_of_slope_ne_zero v hv i h_slope
  cases b
  exacts [h_conj, h_frob]

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.EvenClasses
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Even classes and auxiliary places for Selmer cocycles

The file concerns cocycles of `Gal(Ω/E)` in the twists `O/ℓ^ν(-e)`. Here `Ω` is the algebraic
closure of `ℚ`, `E ⊆ Ω` is a CM field containing the `5040`-th roots of unity
(`New.CMFieldWithRoot5040`), and `O` is the ring of integers of a finite Galois extension of `ℚ_ℓ`
(`New.CoeffRing`). Further, `cyc` is the `ℓ`-adic cyclotomic character (`New.cyclotomicChar`),
`cyc mod N` is the one modulo `N` (`New.cyclotomicCharMod`), and `g^c = conjGal g` is the conjugate
of `g` by the chosen complex conjugation. The reciprocity law for even classes is in
`New.Congruences.FirstOrder.KummerMaps`.

## Main definitions and results

* `New.Selmer.evenClasses`: the even classes, that is the cocycles unramified off `ℓ` and a set of
  places and its conjugate that are invariant under `g ↦ g^c` and zero on the kernel of
  `cyclotomicChar` in the decomposition groups above `ℓ`.
* `New.Selmer.IsTameGeneratorFamily`: places `w j` off `ℓ`, tame generators `τ j`, and `φ j` fixing
  `μ_{ℓ^ν}`; `New.Selmer.withConjInv f` doubles a family by the `(f j ^ c)⁻¹`, which serve the
  conjugate places.
* `New.Selmer.IsPrimeTriangle`: an even class that kills the earlier elements `τ i`, and `φ i` of
  the same exponent, is killed at `τ j` up to a bounded power of `ℓ`.
* `New.Selmer.IsAuxTwist`: an auxiliary set of places with an anticyclotomic character whose values
  at tame generators are not too close to `1`.
* `New.Selmer.IsTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero`: killing the doubled tame
  generators removes the ramification at the places `w j` and their conjugates.
* `New.Selmer.eq_zero_of_forall_mem_Z1_of_mem_evenClasses`: to show that an element `b` of
  `O / ℓ ^ ν` vanishes, given an even class `c`, it is enough to test `b` with the additive maps `u`
  to `ℤ/ℓ ^ ν` for which `u ∘ c` is a cocycle of the twist `-e`; in fact every `u` has this
  property.

Notions from other files:
* `New.selmerModule ρ S L B`: the locally constant cocycles of `ρ` with values in `B` that
  are unramified outside `S` and satisfy the relations `L`.
* `New.Selmer.tateTwist ℓ E O e`: the character `cyclotomicInv ℓ E O ^ e` as `1 × 1` matrices, where
  `cyclotomicInv` is `cyc⁻¹` with values in `O`.
* `New.Selmer.shaLocalSet ℓ E 1`: the elements of decomposition groups above `ℓ` with `cyc = 1`.
* `New.Z1` and `New.charRep`: the continuous cocycles of a representation, and the representation
  given by scalars through a character.
-/

namespace New.Selmer

open _root_.PadicInt

variable {ℓ : ℕ} [ThePrime ℓ] {E J : Type} [Field E] [CMFieldWithRoot5040 E]

/-- The even classes of exponent `e` for a set `S` of places: the locally constant cocycles
`c : Gal(Ω/E) → O/ℓ^ν(-e)` (values indexed by `Unit`) that are unramified outside the places above
`ℓ`, `S` and its conjugate, satisfy `c (conjGal g) = c g` (where `conjGal g` is the conjugate of `g`
by complex conjugation), and vanish on the elements with trivial cyclotomic character of the
decomposition groups above `ℓ` (`shaLocalSet ℓ E 1`). -/
def evenClasses (O : CoeffRing ℓ) (S : Set (FinPlace E)) (ν : ℕ) (e : ℕ) :
    Set (Gal(Ω/E) → Unit → QuotSpan ((ℓ : (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ))) ^ ν)) :=
  {c ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ ∪ Set.conjClosure S) ∅
    (QuotSpan (ℓ ^ ν : ↑O)) |
    (∀ g : Gal(Ω/E), c (conjGal g) = c g) ∧ ∀ g ∈ shaLocalSet ℓ E 1, c g = 0}

/-- A triangle of primes: places `w j` off `ℓ`, with elements `τ j` and `φ j`, indexed by a finite
linear order `J`. The place `w j` serves the exponent `ty j`, where `0 < ty j < t` and `ty` is
monotone, and `a` is a fixed element of `Gal(Ω/E)`. In the application `a` generates this group
modulo the kernel of the cyclotomic character, and `φ j` is a Frobenius element at the place of the
tame generator `τ j`.
* `exists_test_points`: a finite set `s` of elements with trivial cyclotomic character, with
`(#J + #s + 1) * h ≤ c`, detects together with `a` the cocycles unramified off `ℓ`; for each
exponent and each `g` in `s`, the even classes unramified off `ℓ` take at some `φ j` of that
exponent twice their value at `g`.
* `prod_dvd`: the element `a` separates the powers `u ^ e`, `e < t`, of
`u = cyclotomicChar Ω ℓ a⁻¹`, up to `ℓ ^ h`. -/
structure IsPrimeTriangle (ν : ℕ) (w : J → FinPlace E) (τ φ : J → Gal(Ω/E)) (a : Gal(Ω/E))
    [LinearOrder J] [Fintype J] (t : ℕ) (ty : J →o {e : Fin t // 0 < (e : ℕ)}) (h c : ℕ) :
    Prop where
  /-- The `w j` are places off `ℓ` with tame generators `τ j`, and the `φ j` fix the `ℓ ^ ν`-th
  roots of unity (`New.Selmer.IsTameGeneratorFamily`). -/
  isTameGeneratorFamily : IsTameGeneratorFamily ν w τ φ
  /-- There is a finite set `s` of test points with trivial cyclotomic character and
  `(#J + (#s + 1)) h ≤ c`. A locally constant cocycle in `O/ℓ^ν(-e)` unramified off `ℓ` that
  vanishes at `a` and on `s` is zero, for all `O` and `e`. For each exponent `e` and each `g` in `s`
  there is a `j` of exponent `e` with `z (φ j) = 2 z(g)` for all even classes `z` unramified off
  `ℓ`. -/
  exists_test_points : ∃ s : Finset Gal(Ω/E),
    (∀ g ∈ s, cyclotomicChar Ω ℓ g = 1) ∧
    (Fintype.card J + (s.card + 1)) * h ≤ c ∧
    (∀ (O : CoeffRing ℓ) (e : ℕ),
      ∀ z ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ ν : ↑O)),
      z a = 0 → (∀ g ∈ s, z g = 0) → z = 0) ∧
    ∀ e : {e : Fin t // 0 < (e : ℕ)}, ∀ g ∈ s, ∃ j : J, ty j = e ∧
      ∀ O : CoeffRing ℓ, ∀ z ∈ evenClasses O ∅ ν e, z (φ j) = 2 • z g
  /-- For `e < t` and `u = cyclotomicChar Ω ℓ a⁻¹`, the product in `ℤ_[ℓ]` of `u ^ e - u ^ k` over
  `k < t`, `k ≠ e`, divides `ℓ ^ h`. -/
  prod_dvd (e : Fin t) :
    ∏ k ∈ ({e}ᶜ : Finset (Fin t)),
      ((cyclotomicChar Ω ℓ a⁻¹ ^ (e : ℕ)).val - (cyclotomicChar Ω ℓ a⁻¹ ^ (k : ℕ)).val) ∣ ℓ ^ h
  /-- If an even class `z` of exponent `ty j` for the places `w` kills `τ i` for all `i < j`, and
  `φ i` for the `i < j` with the same exponent as `j`, then `ℓ ^ h` kills `z (τ j)`. -/
  pow_smul_eq_zero (O : CoeffRing ℓ) (j : J) : ∀ z ∈ evenClasses O (Set.range w) ν (ty j),
    (∀ i < j, z (τ i) = 0 ∧ (ty i = ty j → z (φ i) = 0)) → ℓ ^ h • z (τ j) = 0
  /-- For `0 < e < t`, the element `4 (cyclotomicInv ℓ E O a ^ e - 1)²` of `O` divides `ℓ ^ h`. -/
  four_mul_sq_dvd (O : CoeffRing ℓ) (e : {e : Fin t // 0 < (e : ℕ)}) :
    4 * (cyclotomicInv ℓ E O a ^ (e : ℕ) - 1) ^ 2 ∣ (ℓ ^ h : ↑O)

end New.Selmer

/-! ## Detecting even classes modulo ℓ^ν -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.KummerMaps
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kummer maps

Throughout, `ℓ` is a prime and `E` is a CM field in the algebraic closure `Ω` of `ℚ` that contains a
primitive `5040`-th root of unity (`New.CMFieldWithRoot5040`). We pass from `E` to its maximal real
subfield `F`. We write `G = Gal(Ω/E)` and `G_F = Gal(Ω/F)`, `c` for the chosen complex conjugation
and `G_ν` for the elements of `G` that fix the `ℓ ^ ν`-th roots of unity. A Kummer map is the
restriction to `G` of a relation over `F` for the module `ℤ/ℓ^ν` on which `G_F` acts by a power of
`cyc⁺`, the extension to `G_F` of the cyclotomic character of `G` that is `1` at `c`.

* `New.Selmer.IsNuSplitPlace`: a prime of degree one off `ℓ` with a Frobenius element in `G_ν`.
* `New.Selmer.IsKummerMap`, `New.Selmer.IsKummerMap.hasKummerType`: Kummer maps are odd
  homomorphisms on `G_ν`, and conjugation by `g` multiplies those of exponent `e` by
  `cyc(g) ^ (e + 1)`.
* `New.Selmer.IsKummerMap.sum_eq_zero`: the reciprocity law for Kummer maps and even classes;
  `New.Selmer.IsKummerMap.nsmul_apply_tameGenerator_eq_zero` is the case where one term is left.
* `New.Selmer.exists_card_lt_finrank_kummerReductions`: there are many Kummer maps modulo `ℓ`.

Notions from other files:
* `New.FrobeniusDatum`: a prime `w` of `E` of prime norm, a place `valuationSubring` of `Ω` above it
  and a geometric Frobenius element `frob` at that place.
* `New.RelationSetting`: a discrete Galois module with local conditions;
  `New.RelationSetting.relations` is the module of relations off a finite set `T` of primes, in
  place of dual cocycles; `New.Selmer.IsKummerMap` spells the notion out in the case used here.
* `New.Selmer.evenClasses`: for a coefficient ring `O` and a set `S` of primes of `E`, the even
  classes in `(O/ℓ^ν)(-e)` that are unramified off `ℓ`, `S` and `S̄` and vanish on
  `shaLocalSet ℓ E 1`, the elements of `ker cyc` in decomposition groups above `ℓ`.
* `New.cyclotomicCharMod`: the cyclotomic character modulo `N`; `New.cyclotomicChar` is the `ℓ`-adic
  one, written `cyc`.
-/

noncomputable section

namespace New.Selmer

open _root_.NumberField _root_.GRHReadable.New.Cohomology _root_.NumberField.IsCMField _root_.GRHReadable.Function _root_.Function _root_.Fintype _root_.PadicInt _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteModule _root_.GRHReadable.New.QZ

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [CMFieldWithRoot5040 E]

/-! ### Passing to the maximal real subfield -/

lemma isFrob_toGalPlus_iff {A : ClosurePlace} {q : ℕ} {g : Gal(Ω/E)} :
    IsFrob A q (toGalPlus E g) ↔ IsFrob A q g := Iff.rfl

/-- The inertia group in `G` of a place `A` of `Ω` is the preimage of the one in `G_F`. -/
lemma toGalPlus_mem_inertiaGroup_iff {A : ClosurePlace} {g : Gal(Ω/E)} :
    toGalPlus E g ∈ inertiaGroup Gal(Ω/maximalRealSubfield E) A ↔ g ∈ inertiaGroup Gal(Ω/E) A :=
  Iff.rfl

lemma cyclotomicChar_toGalPlus (g : Gal(Ω/E)) :
    cyclotomicChar Ω ℓ (toGalPlus E g) = cyclotomicChar Ω ℓ g := rfl

lemma toGalPlus_ofGalPlus_of_notMem {σ : Gal(Ω/maximalRealSubfield E)}
    (hσ : σ ∉ (toGalPlus E).range) : toGalPlus E (ofGalPlus σ) = σ * conjPlus E :=
  (toGalPlus_ofGalPlus σ).trans (ite_eq_right hσ)

/-- Let `E` be a CM field in the algebraic closure `Ω` of `ℚ` that contains a primitive `5040`-th
root of unity, and let `F` be its maximal real subfield. Then `E / F` is unramified at the finite
places: the inertia group in `Gal(Ω/F)` of a place `A` of `Ω` above a prime `v` of `F` lies in the
image of the inclusion `toGalPlus E` of `Gal(Ω/E)` in `Gal(Ω/F)`. -/
lemma inertiaGroup_le_range_toGalPlus (A : ClosurePlace) {v : FinPlace (maximalRealSubfield E)}
    (hA : IsPlaceOver A v) :
    inertiaGroup Gal(Ω/maximalRealSubfield E) A ≤ (toGalPlus E).range := by
  intro g hg
  by_contra h_notMem
  -- Otherwise `g` acts on `E` as complex conjugation. There is an integer `y` of `E` such that
  -- `y - star y` is a unit, and this unit would lie in the prime below `A`.
  obtain ⟨w, hw, -⟩ := hA.exists_above (L := E)
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 E, IsUnit (y - star y) := HasPrimitiveRoot5040.exists_isUnit_sub_star
  have g_star : g (algebraMap E Ω (star (y : E))) = algebraMap E Ω y := by
    have h_fix : toGalPlus E (ofGalPlus g) (algebraMap E Ω y) = algebraMap E Ω y :=
      (ofGalPlus g).commutes y
    rw [toGalPlus_ofGalPlus_of_notMem h_notMem] at h_fix
    simpa [conjPlus] using h_fix
  obtain ⟨-, h_inertia : ∀ z : Ω, A.valuation z ≤ 1 → A.valuation (g • z - z ^ 1) < 1⟩ := hg
  have h_val : A.valuation (algebraMap E Ω (y - star y : 𝓞 E)) < 1 := by
    simpa [g_star] using h_inertia (algebraMap E Ω (star (y : E)))
      (A.valuation_le_one ⟨_, algebraMap_ringOfIntegers_mem A (star y)⟩)
  exact w.asIdeal.notMem_of_isUnit hy ((hw (y - star y)).1 h_val)

/-- Let `F` be the maximal real subfield of `E`, `G = Gal(Ω/E)` and `G_F = Gal(Ω/F)`. The map
`ofGalPlus : G_F → G`, a left inverse of the inclusion, sends the inertia groups above a set `W` of
primes of `F` into the inertia groups above the primes of `E` over `W`. -/
lemma ofGalPlus_mem_inertiaAbove {W : Set (FinPlace (maximalRealSubfield E))}
    {g : Gal(Ω/maximalRealSubfield E)} (hg : g ∈ inertiaAbove W) :
    ofGalPlus g ∈ inertiaAbove (primeBelowPlus ⁻¹' W) := by
  obtain ⟨v, hv, A, hA, hgA⟩ := hg
  obtain ⟨s, rfl⟩ : ∃ s : Gal(Ω/E), toGalPlus E s = g := inertiaGroup_le_range_toGalPlus A hA hgA
  obtain ⟨w, hw, rfl⟩ : ∃ w : FinPlace E, IsPlaceOver A w ∧ primeBelowPlus w = v := hA.exists_above
  exact ⟨w, hv, A, hw, by simpa using toGalPlus_mem_inertiaGroup_iff.1 hgA⟩

section Kummer

variable {ν : ℕ} (e : ℕ) {I : Type}

open _root_.Classical in
/-- A place of `Ω` above each prime `u` of `F`; if `u` lies below a member of the family `x`, it is
the place of such a member. -/
def familyPlace (x : I → FrobeniusDatum E) (u : FinPlace (maximalRealSubfield E)) : ClosurePlace :=
  if h : ∃ i : I, primeBelowPlus (x i).place = u then (x h.choose).valuationSubring else placeOver u

/-- If the prime `u` of `F` lies below a member of the family `x`, then `familyPlace x u` is the
place of such a member. -/
lemma exists_familyPlace_eq {x : I → FrobeniusDatum E} {u : FinPlace (maximalRealSubfield E)}
    (hu : ∃ i : I, primeBelowPlus (x i).place = u) :
    ∃ i : I, primeBelowPlus (x i).place = u ∧ familyPlace x u = (x i).valuationSubring :=
  ⟨hu.choose, hu.choose_spec, dite_eq_left hu⟩

/-- The place `familyPlace x u` of `Ω` lies above the prime `u` of `F`. -/
lemma isPlaceOver_familyPlace {x : I → FrobeniusDatum E} (u : FinPlace (maximalRealSubfield E)) :
    IsPlaceOver (familyPlace x u) u := by
  by_cases hu : ∃ i : I, primeBelowPlus (x i).place = u
  · obtain ⟨i, rfl, h_place⟩ := exists_familyPlace_eq hu
    simpa [h_place] using (x i).isPlaceOver.isPlaceOver_below
  · simpa [familyPlace, hu] using u.isPlaceOver_placeOver

/-- If the prime `u` of `F` lies below a member of the family `x`, then for some `i` the inverse of
the geometric Frobenius element of `x i` is an arithmetic Frobenius element of `G_F` (for the norm
`u.q` of `u`) at `familyPlace x u`, the chosen place of `Ω` above `u`. -/
lemma exists_isFrob_familyPlace {x : I → FrobeniusDatum E} {u : FinPlace (maximalRealSubfield E)}
    (hu : ∃ i : I, primeBelowPlus (x i).place = u) :
    ∃ i : I, IsFrob (familyPlace x u) u.q (toGalPlus E (x i).frob⁻¹) := by
  obtain ⟨i, rfl, h_place⟩ := exists_familyPlace_eq hu
  exact ⟨i, by simpa [h_place, q_primeBelowPlus, isFrob_toGalPlus_iff, -map_inv]
    using (x i).isFrob_inv⟩

variable (ℓ) in
/-- The set `S₀` of the primes of `F` above `ℓ` or below a member of the finite family `x`. -/
def familyPrimes [Finite I] (x : I → FrobeniusDatum E) :
    Finset (FinPlace (maximalRealSubfield E)) :=
  (Set.toFinite (placesDividing (maximalRealSubfield E) ℓ ∪
    Set.range fun i : I ↦ primeBelowPlus (x i).place)).toFinset

lemma mem_familyPrimes [Finite I] {x : I → FrobeniusDatum E}
    {u : FinPlace (maximalRealSubfield E)} :
    u ∈ familyPrimes ℓ x ↔
      (ℓ : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal ∨ ∃ i : I, primeBelowPlus (x i).place = u :=
  Set.Finite.mem_toFinset _

end Kummer

/-- A function `ψ : G → ℤ/ℓ^ν` has the Kummer type of exponent `e` if it is locally constant and, on
the kernel `G_ν` of the cyclotomic character modulo `ℓ ^ ν`, it is a homomorphism that complex
conjugation negates and that conjugation by `g ∈ G` multiplies by `cyc(g) ^ (e + 1)`. -/
structure HasKummerType (ν e : ℕ) (ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)) : Prop where
  /-- `ψ` is continuous for the discrete topology. -/
  isLocallyConstant : IsLocallyConstant ψ
  /-- `ψ` is a homomorphism on `G_ν`. -/
  map_mul {a b : Gal(Ω/E)} : cyclotomicCharMod Ω (ℓ ^ ν) a = 1 → cyclotomicCharMod Ω (ℓ ^ ν) b = 1 →
    ψ (a * b) = ψ a + ψ b
  /-- `ψᶜ = -ψ` on `G_ν`. -/
  map_conjGal {a : Gal(Ω/E)} : cyclotomicCharMod Ω (ℓ ^ ν) a = 1 → ψ (conjGal a) = -ψ a
  /-- `ψ (g a g⁻¹) = cyc(g) ^ (e + 1) ψ a` for `a ∈ G_ν`. -/
  map_conj (g : Gal(Ω/E)) {a : Gal(Ω/E)} : cyclotomicCharMod Ω (ℓ ^ ν) a = 1 →
    ψ (g * a * g⁻¹) = cyclotomicCharMod Ω (ℓ ^ ν) g ^ (e + 1) * ψ a

/-- The reduction `G_ν → 𝔽_ℓ` of a map to `ℤ/ℓ^ν`. -/
def reductionModL {ν : ℕ} (ψ : Gal(Ω/E) → ZMod (ℓ ^ ν))
    (g : (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ ν)).ker) : ZMod ℓ :=
  (ψ g).cast

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.SelmerData
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer data, tied Selmer groups and classes as functions

A lattice `T` is given by matrices `ρ g` over `O`, and `W = (O / a) ^ n` is its reduction modulo
`a`. The datum includes an element `γ_*` of the Galois group that acts on `T` by a scalar `ζ_*`
with `ζ_* ^ 2 - 1` a unit. A class in `H¹(E, W)` is identified with its cocycle that vanishes at
`γ_*`.

* `New.Selmer.SelmerDatum`: a lattice with modules `Z_w` of local cocycles above `ℓ`;
  `New.Selmer.SelmerDatum.β` is the sum of a global term and local terms.
* `New.Selmer.SelmerDatum.localRelations`,
  `New.Selmer.SelmerDatum.length_localCocycles_le_finrank_mul`: the linear relations that hold on
  the `Z_w`, and the length of the local cocycles that obey them.
* `New.Selmer.SelmerDatum.tiedSelmer`: the classes with ties at auxiliary primes.
* `New.Selmer.IsNewAuxiliaryPrime`: the primes that may be added.
* `New.Selmer.SelmerDatum.sahGroup`, `New.Selmer.SelmerDatum.span_image_sahGroup_eq_top`: the group
  `H` generated by commutators with `γ_*` and `γ_*^c`, on which classes are detected.
* `New.Selmer.congruenceTerm_le`: a bound for the global term from one element that acts by scalars.

Notions from other files:
* `New.Selmer.IsTiedPrimes`: a set `J` of auxiliary primes ("tied primes") with places, Frobenius
  elements `φ`, tame generators `γ`, characters to `ℤ / ℓ ^ N` and slopes, and a first prime
  `P₀ ∈ J`.
* `New.IsAuxPrimeDataAt`: for auxiliary data at a prime `P`, says that they consist of a place
  over `P`, a Frobenius, the tame generator `γ` and a character with value `1` at `γ` that is
  unramified outside `P` and its conjugate and kills the decomposition groups above a given set.
* `New.idOrConjInv`: `g` if `b` is true, and `g^{-c} = (conjGal g)⁻¹` if `b` is false.

## Relation to the literature

Known result: Sah's lemma, by which cocycles vanishing at an element that acts by a scalar `ζ` with
`ζ - 1` a unit are detected on commutators.

See `New.Congruences.Selmer.Descent` for related work.
-/

noncomputable section

namespace New.Selmer

section Data

/-! ### Selmer data and tied Selmer groups -/

open _root_.IsDiscreteValuationRing _root_.Module _root_.Matrix.Module

variable (ℓ : ℕ) [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]

section Terms

variable {O n : Type} [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n]
  (ρ : Gal(Ω/E) →* Matrix n n O)

/-- The local term at a place `v` (used for `v` prime to `ℓ`): the supremum over `a ≠ 0` of the
excess of the length of `localCocycles` (restrictions to the decomposition group of global
cocycles, with no condition) over the length of `W = (O / a) ^ n`. For all cocycles of the
decomposition group the excess is the length of `H⁰(E_v, W^*)`, by the local Euler characteristic
formula and local duality. -/
def localTerm (v : FinPlace E) : ℕ∞ :=
  ⨆ (a : O) (_ : a ≠ 0),
    length O (localCocycles ρ ∅ (placeOver v) (QuotSpan a)) - length O (n → QuotSpan a)

open scoped _root_.Classical in
/-- The sum of the local terms `localTerm ρ v` over the places `v` of `S` prime to `ℓ`. -/
def placeTerms (S : Finset (FinPlace E)) : ℕ∞ :=
  ∑ v ∈ S with v ∉ placesDividing E ℓ, localTerm ρ v

end Terms

/-- A Selmer datum for the set `S₀` of places and the element `g₀`: an action `ρ` on the lattice
`T = O ^ n`, a set `S = places` of places outside which `T` is unramified, a module `Z_w` of local
cocycles for each `w ∣ ℓ`, and an element `γ_*` that acts by a scalar. The set `S` lies in `S₀`, and
`g₀` enters only through the local terms `v(det(ρ g - 1))` for `g = g₀, g₀^{-c}`, which are
finite. -/
structure SelmerDatum (S₀ : Finset (FinPlace E)) (g₀ : Gal(Ω/E)) (O : Type) [CommRing O]
    [PadicIntegerRing O ℓ] (n : Type) [Fintype n] [DecidableEq n] where
  /-- The rank of `T` is at least `1`. -/
  nonempty : Nonempty n
  /-- The action on the lattice `T = O ^ n`. -/
  ρ : Gal(Ω/E) →* Matrix n n O
  /-- The action is continuous: its reductions modulo powers of `ℓ` are locally constant. -/
  isLocallyConstant (M : ℕ) : IsLocallyConstant (reduceModPow ℓ M ρ)
  /-- The set `S` of places where `T` may ramify. -/
  places : Finset (FinPlace E)
  /-- `S` lies in `S₀`. -/
  subset : places ⊆ S₀
  /-- `S` contains the places above `ℓ`. -/
  placesDividing_subset : placesDividing E ℓ ⊆ places
  /-- `T` is unramified outside `S`. -/
  unramified : ∀ g ∈ inertiaAbove placesᶜ, ρ g = 1
  /-- The module `Z_w` of maps from the decomposition group at `w ∣ ℓ` to `T`. -/
  Z (w : placesDividing E ℓ) : Submodule O (decompGroup Gal(Ω/E) (placeOver w.1) → n → O)
  /-- `Z_w` is finitely generated. -/
  finite_Z (w : placesDividing E ℓ) : Module.Finite O (Z w)
  /-- The members of `Z_w` are cocycles. -/
  apply_mul_of_mem_Z (w : placesDividing E ℓ) : ∀ z ∈ Z w,
    ∀ g h : decompGroup Gal(Ω/E) (placeOver w.1), z (g * h) = z g + ρ g • z h
  /-- `Z_w` contains the coboundaries. -/
  coboundary_mem_Z (w : placesDividing E ℓ) (b : n → O) :
    (fun g : decompGroup Gal(Ω/E) (placeOver w.1) ↦ ρ g • b - b) ∈ Z w
  /-- `T / ϖ` is absolutely irreducible, in Burnside's form: the matrices `ρ g` span all
  matrices. -/
  span_range_eq_top : Submodule.span O (Set.range ρ) = ⊤
  /-- `∑ (rk Z_w - r') ≤ f r'`, summed over `w ∣ ℓ`, where `r'` is the rank of `T` and `f` is the
  number of infinite places. -/
  sum_finrank_Z_le : ∑ w : placesDividing E ℓ, finrank O (Z w) ≤
    (Fintype.card (placesDividing E ℓ) + Core.numInfPlaces E) * Fintype.card n
  /-- The global term is finite. -/
  congruenceTerm_ne_top : congruenceTerm ℓ ρ ≠ ⊤
  /-- The sum of the local terms is finite. -/
  localTerms_ne_top : placeTerms ℓ ρ places + firstPrimeTerms ℓ ρ g₀ ≠ ⊤
  /-- The element `γ_*`. -/
  γ : Gal(Ω/E)
  /-- The scalar `ζ_*`. -/
  ζ : O
  /-- `γ_*` is inertial at a place of `S` prime to `ℓ`. -/
  γ_mem_inertiaAbove : γ ∈ inertiaAbove (places \ placesDividing E ℓ)
  /-- `γ_*` and `γ_*^{-c}` act on `T` by the scalar `ζ_*`. -/
  ρ_eq_smul_one (b : Bool) : ρ (idOrConjInv b γ) = ζ • 1
  /-- `ζ_* ^ 2 - 1` is a unit. -/
  isUnit_sq_sub_one : IsUnit (ζ ^ 2 - 1)

end Data

namespace SelmerDatum

open _root_.IsDiscreteValuationRing _root_.Module _root_.Matrix.Module

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n)

/-- The global term of the datum `T`: the supremum over `a ≠ 0` of the lengths of
`Hom_G(W, W^{*c})` for `W = (O / a) ^ n` with the action `T.ρ`. -/
abbrev globalTerm : ℕ∞ := congruenceTerm ℓ T.ρ

/-- The sum of the local terms of the datum `T` at the places of `T.places` prime to `ℓ`. -/
abbrev placesTerm : ℕ∞ := placeTerms ℓ T.ρ T.places

/-- The sum of the valuations of `det(T.ρ g - 1)` over `g = g₀` and `g = g₀^{-c}`. -/
abbrev firstPrimeTerm : ℕ∞ := firstPrimeTerms ℓ T.ρ g₀

/-- The sum of all local terms of the datum `T`: those at places and those from `g₀`. -/
abbrev localTerms : ℕ∞ := T.placesTerm + T.firstPrimeTerm

/-- The number `β_T`: the global term of the datum `T` plus all its local terms. -/
def β : ℕ∞ := T.globalTerm + T.localTerms

/-- The local conditions of the datum `T` as linear equations that do not depend on the
coefficients: the relations `∑ j, a j • z (g j) = 0`, with matrices `a j` and with `g j` in the
decomposition group at some `w ∣ ℓ`, that hold for all `z` in `Z_w = T.Z w`. -/
def localRelations : Set (Gal(Ω/E) →₀ Matrix n n O) :=
  ⋃ w : placesDividing E ℓ, Finsupp.mapDomain Subtype.val '' relationsOn (T.Z w)

/-- A function `c` with values in `B ^ n` obeys a relation `f`, a finitely supported function to
matrices over `O`, if `∑ g, f g • c g = 0`, where a matrix multiplies a column vector. It obeys
the local conditions `T.localRelations` if and only if, at each `w ∣ ℓ`, its restriction to the
decomposition group obeys all the relations that the members of `Z_w = T.Z w` obey
(`relationsOn`). -/
lemma mem_obeying_localRelations_iff {B : Type} [AddCommGroup B] [Module O B]
    {c : Gal(Ω/E) → n → B} :
    c ∈ obeying T.localRelations B ↔ ∀ w : placesDividing E ℓ,
      (fun g : decompGroup Gal(Ω/E) (placeOver w.1) ↦ c g) ∈ obeying (relationsOn (T.Z w)) B := by
  -- A relation pushed forward by `Finsupp.mapDomain` is evaluated on the restriction of `c`.
  simp [localRelations, obeying, forall_comm (α := _ →₀ _), Function.comp_def]

/-- Let the Galois group act on `(O / a) ^ n` by the matrices `T.ρ g` of the Selmer datum `T`. The
coboundary `g ↦ g b - b` of a vector `b` obeys the local conditions `T.localRelations`, the linear
relations that hold on the modules `Z_w = T.Z w` of local cocycles at `w ∣ ℓ`: it lifts to a
coboundary with values in `O ^ n`, which lies in each `Z_w`. -/
lemma coboundary_mem_obeying_localRelations (a : O) (b : n → QuotSpan a) :
    (fun g : Gal(Ω/E) ↦ T.ρ g • b - b) ∈ obeying (O := O) T.localRelations (QuotSpan a) := by
  refine T.mem_obeying_localRelations_iff.2 fun w ↦ ?_
  have h_lift (k : n) : ∃ c : O, Ideal.Quotient.mk _ c = b k := Ideal.Quotient.mk_surjective _
  choose c hc using h_lift
  have h_red (g : decompGroup Gal(Ω/E) (placeOver w.1)) :
      T.ρ g • b - b = fun k : n ↦ (Ideal.span {a}).mkQ ((T.ρ g • c - c) k) := by
    ext k
    simp [Matrix.Module.smul_apply, hc, Algebra.smul_def]
  simpa only [h_red] using mkQ_mem_obeying_relationsOn _ (T.coboundary_mem_Z w c)

/-- The local conditions of `T` together with vanishing at `γ_* = T.γ`, which picks one cocycle in
each cohomology class. -/
def classRelations : Set (Gal(Ω/E) →₀ Matrix n n O) := T.localRelations ∪ {Finsupp.single T.γ 1}

/-- The tied Selmer group modulo `a`: the locally constant cocycles `z` with values in
`(O / a) ^ n` that vanish at `γ_*`, are unramified outside `T.places ∪ R ∪ R̄`, obey the local
conditions `T.localRelations`, and satisfy the ties `z(γ_v) = s • z(φ_v)` and
`z(γ_v^{-c}) = s • z(φ_v^{-c})` for `v ∈ J` (`tieRelations`). Here `γ_v` and `φ_v` are the tame
generator and the Frobenius element in the data `(x v).1`, which also hold a character to `ℤ / q`,
and `s = (x v).2 i` is the slope of datum `i`. It is used for `R = J`, and for `R = J ∪ {P}`, where
there is no condition at `P` and `P̄`. -/
def tiedSelmer {ι : Type} {q : ℕ} (R J : Finset (FinPlace E))
    (x : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι) (a : O) :
    Submodule O (Gal(Ω/E) → n → QuotSpan a) :=
  selmerModule T.ρ (unionWithConj T.places R) (T.classRelations ∪ tieRelations J x i) (QuotSpan a)

end SelmerDatum

section Eligible

/-! ### New auxiliary primes -/

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.GRHReadable.Set _root_.Set

variable {ℓ : ℕ} {E ι O : Type} [Field E]
  [EmbeddedNumberField E] [NumberField.IsCMField E] [CommRing O]
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {S₀ J : Finset (FinPlace E)} {N : ℕ}
  {P₀ : FinPlace E} {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

open scoped _root_.Classical in
variable (ℓ S₀ V P₀ J x) in
/-- The prime `P`, with the place, Frobenius element, tame generator and character to `ℤ / ℓ ^ N`
given by `l`, is a new auxiliary prime for datum `i` and the primes `J` chosen so far, of which `P₀`
is the first: it may be added to them with a nonzero slope for datum `i`. Here `(x v).1` are the
data of `v ∈ J`, `S₀` is the set of places to avoid, and `V i` is the property asked of the
Frobenius elements at the primes where datum `i` has a nonzero slope. -/
structure IsNewAuxiliaryPrime (i : ι) (P : FinPlace E) (l : AuxPrimeData E (ℓ ^ N)) : Prop where
  /-- `P` has degree one: its absolute norm `P.q` is a prime number. -/
  prime_norm : P.q.Prime
  /-- `P` is a new prime. -/
  notMem : P ∉ J
  /-- The conjugate of `P` is a new prime. -/
  star_notMem : star P ∉ J
  /-- `P` lies outside `S₀`. -/
  notMem_bad : P ∉ S₀
  /-- The conjugate of `P` lies outside `S₀`. -/
  star_notMem_bad : star P ∉ S₀
  /-- `P` does not divide the absolute norm `P₀.q` of the first prime. -/
  notMem_placesDividing : P ∉ placesDividing E P₀.q
  /-- The data `l` are auxiliary prime data at `P` (`IsAuxPrimeDataAt`) relative to every set of
  places above `ℓ` and primes of `J` other than `P₀`; so the character of `P` vanishes on their
  decomposition groups. -/
  anticyclotomic : ∀ X : Set (FinPlace E), X ⊆ ↑(J.erase P₀) ∪ placesDividing E ℓ →
    IsAuxPrimeDataAt X P l
  /-- The character of `P` vanishes at the Frobenius element of `P`. -/
  char_frob_eq_one : l.character l.frob = 1
  /-- The Frobenius element has value `1` under the character of `P₀` and `0` under the others. -/
  char_frob_eq_ite : ∀ v ∈ J,
    (x v).1.character l.frob = if v = P₀ then Multiplicative.ofAdd 1 else 1
  /-- `V i` holds at the Frobenius element `φ` and at `φ^{-c}`. -/
  apply_idOrConjInv_frob (b : Bool) : V i (idOrConjInv b l.frob)

end Eligible

section Sah

/-! ### Classes as functions on the group `H` generated by commutators -/

open _root_.Matrix.Module _root_.GRHReadable.Subgroup _root_.Subgroup _root_.commutatorElement

namespace SelmerDatum

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n)

/-- The group `H` generated, as an abstract group, by the commutators `[g, γ_*]` and
`[g, γ_*^c]`, where `γ_* = T.γ` is the element of the datum that acts by a scalar and
`γ_*^c = conjGal T.γ` is its conjugate. -/
def sahGroup : Subgroup Gal(Ω/E) :=
  closure (Set.range (fun g : Gal(Ω/E) ↦ ⁅g, T.γ⁆) ∪ Set.range fun g : Gal(Ω/E) ↦ ⁅g, conjGal T.γ⁆)

end SelmerDatum

end Sah

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.Count
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The dual of a tied Selmer group and the count

The dual group is a module of relations at split primes, and the count is the Greenberg–Wiles
inequality with the local terms estimated above `ℓ`, at the other places of `S`, and at the ties.

* `New.Selmer.SelmerDatum.dualSelmer`: the dual of the tied Selmer group.
* `New.Selmer.SelmerDatum.exists_length_tiedSelmer_le`: the tied group is no longer than its dual,
  up to the local terms at the places of `S` prime to `ℓ`.

Notions from other files:
* `New.Selmer.SelmerDatum`: a lattice `T = O ^ n` with Galois action `T.ρ`, unramified outside the
  finite set `S = T.places ⊆ S₀`, a module `Z_w = T.Z w` of local cocycles for each `w ∣ ℓ`, and an
  element `γ_* = T.γ` that acts by a scalar. The local conditions `T.localRelations` are the linear
  relations that hold on the modules `Z_w`. The module `T / a` is `n → QuotSpan a`.
* `New.Selmer.SelmerDatum.tiedSelmer T R J x i a`: the cocycles with values in `T / a` that are
  unramified outside `S ∪ R ∪ R̄` and obey `T.classRelations` (the local conditions
  `T.localRelations` and vanishing at `γ_*`) and the ties of index `i` on `J`.
* `New.Selmer.IsTiedPrimes ℓ S₀ V W N P₀ J x`: a set `J` of auxiliary primes, which with their
  conjugates lie outside `S₀`. Here `(x v).1` holds a tame generator `γ_v` and a Frobenius element
  `φ_v` at `v ∈ J`, and `(x v).2 i` is the slope at `v` for the index `i`. The first prime `P₀ ∈ J`
  has slope `0` and `φ_{P₀} ∈ W`. Where the slope for `i` is not zero, `φ_v` and `φ_v^{-c}` satisfy
  the condition `V i`.
* `New.Selmer.tieRelations`: the ties `z(γ_w) = s • z(φ_w)` with slope `s` at the primes `w` of `J`
  and of `J̄`; `New.Selmer.unionWithConj S J` is the set `S ∪ J ∪ J̄`.
* `New.Selmer.localCocycles`: the restrictions to a decomposition group of the cocycles that obey
  given relations.
* `New.RelationSetting`: a finite Galois module with local conditions;
  `New.RelationSetting.relations` is the module of relations at split primes, in place of dual
  cocycles.

## Relation to the literature

See `New.Congruences.Selmer.Descent` for related work.
-/

noncomputable section

namespace New.Selmer.SelmerDatum

open _root_.Module _root_.Matrix.Module _root_.GRHReadable.Finset _root_.Finset _root_.commutatorElement

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n ι : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) {M N : ℕ} {a : O}

/-- An element that acts trivially on `T / ℓ ^ M` fixes `T / a` for `a ∣ ℓ ^ M`. -/
lemma smul_eq_self_of_reduceModPow_eq_one (ha : a ∣ ℓ ^ M) {g : Gal(Ω/E)}
    (hg : reduceModPow ℓ M T.ρ g = 1) (b : n → QuotSpan a) : T.ρ g • b = b := by
  let : Module (QuotSpan (ℓ ^ M : O)) (QuotSpan a) :=
    IsTorsionBy.module (smul_quot_eq_zero_of_dvd ha)
  change reduceModPow ℓ M T.ρ g • b = b
  rw [hg, one_smul]

/-- For `a ∣ ℓ ^ M` the orbit map `g ↦ g • b` of a vector `b` of `T / a` is locally constant, as it
factors through the action on `T / ℓ ^ M`. -/
lemma isLocallyConstant_smul (ha : a ∣ ℓ ^ M) (b : n → QuotSpan a) :
    IsLocallyConstant fun g : Gal(Ω/E) ↦ T.ρ g • b := by
  let : Module (QuotSpan (ℓ ^ M : O)) (QuotSpan a) :=
    IsTorsionBy.module (smul_quot_eq_zero_of_dvd ha)
  change IsLocallyConstant fun g : Gal(Ω/E) ↦ reduceModPow ℓ M T.ρ g • b
  exact (T.isLocallyConstant M).comp fun B ↦ B • b

/-- The discrete Galois module `T / a`, for `a ∣ ℓ ^ M`. -/
abbrev reductionModule (ha : a ∣ ℓ ^ M) : DiscreteModule O Gal(Ω/E) :=
  letI : TopologicalSpace (QuotSpan a) := ⊥
  haveI : DiscreteTopology (QuotSpan a) := ⟨rfl⟩
  .of (actionRep O (n → QuotSpan a) T.ρ)
    (continuous_prod_of_discrete_right.2 fun b ↦ (T.isLocallyConstant_smul ha b).continuous)

/-- The kernel `U` of the action on `T / ℓ ^ M` and on the roots of unity of order `ℓ ^ N`. -/
def reductionKer (M N : ℕ) : OpenNormalSubgroup Gal(Ω/E) where
  toSubgroup := (reduceModPow ℓ M T.ρ).ker ⊓ (cyclotomicCharMod Ω (ℓ ^ N)).ker
  isOpen' := .inter (T.isLocallyConstant M {1}) isOpen_ker_cyclotomicCharMod.1
  isNormal' := inferInstanceAs (Subgroup.Normal (_ ⊓ _))

lemma mem_reductionKer {g : Gal(Ω/E)} :
    g ∈ T.reductionKer M N ↔ reduceModPow ℓ M T.ρ g = 1 ∧ cyclotomicCharMod Ω (ℓ ^ N) g = 1 :=
      Iff.rfl

/-- For `a ∣ ℓ ^ M`, every `g` in the group `T.reductionKer M N` acts trivially through `T.ρ` on
`n → QuotSpan a`, the reduction `T / a` with coordinates in `O / aO`. -/
lemma smul_eq_self_of_mem_reductionKer (ha : a ∣ ℓ ^ M) {g : Gal(Ω/E)} (hg : g ∈ T.reductionKer M N)
    (b : n → QuotSpan a) : T.ρ g • b = b :=
  T.smul_eq_self_of_reduceModPow_eq_one ha (T.mem_reductionKer.1 hg).1 b

variable {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
  {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i : ι}

/-- Let `J` be a set of tied primes, where `V i g` says that `g` acts trivially on `T / ℓ ^ M`, and
let `a ∣ ℓ ^ M`. Then the coboundary of `b ∈ T / a` obeys the ties on `J`: the tame generators `γ_v`
fix `T / a`, and so do the Frobenius elements `φ_v` at the primes whose slope `s_v` is not zero. -/
lemma coboundary_mem_obeying_tieRelations (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (ha : a ∣ ℓ ^ M)
    (b : n → QuotSpan a) :
    (fun g : Gal(Ω/E) ↦ T.ρ g • b - b) ∈ obeying (tieRelations J x i) (QuotSpan a) := by
  refine mem_obeying_tieRelations_iff.2 fun v hvJ side ↦ ?_
  obtain ⟨hv : v ∉ S₀, -, -, hv_conj : star v ∉ S₀⟩ := hp.auxiliary v hvJ
  have h_aux : IsAuxPrimeDataAt (placesDividing E ℓ) v (x v).1 := hp.isAuxPrimeDataAt v hvJ
  have h_mem : idOrConjInv side (x v).1.tameGenerator ∈
      inertiaAbove (T.places : Set (FinPlace E))ᶜ :=
    idOrConjInv_mem_inertiaAbove (S := (T.places : Set (FinPlace E))ᶜ) h_aux.isPlaceOver
      h_aux.tame_gen.1 ⟨fun h ↦ hv (T.subset h), fun h ↦ hv_conj (T.subset h)⟩ side
  have hγ : T.ρ (idOrConjInv side (x v).1.tameGenerator) = 1 := T.unramified _ h_mem
  by_cases h_slope : (x v).2 i = 0
  · simp [hγ, h_slope]
  · have hφ : T.ρ (idOrConjInv side (x v).1.frob) • b = b :=
      T.smul_eq_self_of_reduceModPow_eq_one ha
        ((hV _).1 (hp.apply_idOrConjInv_of_slope_ne_zero hvJ h_slope side)) b
    simp [hγ, hφ]

/-- Let `J` be a set of tied primes, where `V i g` says that `g` acts trivially on `T / ℓ ^ M`, and
let `a ∣ ℓ ^ M`. Then the coboundary of `b ∈ T / a` is a cocycle unramified outside `T.places` that
obeys the local conditions `T.localRelations` and the ties on `J`. -/
lemma coboundary_mem_selmerModule (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (ha : a ∣ ℓ ^ M)
    (b : n → QuotSpan a) :
    (fun g : Gal(Ω/E) ↦ T.ρ g • b - b) ∈
      selmerModule T.ρ T.places (T.localRelations ∪ tieRelations J x i) (QuotSpan a) := by
  refine mem_selmerModule_iff.2 ⟨fun g h ↦ by simp [mul_smul, smul_sub],
    fun g hg ↦ by simp [T.unramified g hg], mem_obeying.2 ?_,
    (T.isLocallyConstant_smul ha b).sub (.const b)⟩
  rintro f (hf | hf)
  · exact mem_obeying.1 (T.coboundary_mem_obeying_localRelations a b) f hf
  · exact mem_obeying.1 (T.coboundary_mem_obeying_tieRelations hp hV ha b) f hf

open scoped _root_.Classical in
/-- The setting of global duality for the tied Selmer group modulo `a`: the module `T / a`, the
primes `T.places ∪ I ∪ Ī` with `I = J \ {P₀}` and the places `A v` above them, and the kernel `U` of
the action on `T / ℓ ^ M` and on the `ℓ ^ N`-th roots of unity. The allowed local cocycles at `v`
are the restrictions of the global cocycles that obey the local conditions `T.localRelations` and
the ties on `J`.

That `J` is a set of tied primes (`hp`) means: `J` is a finite set of primes of `E` that lie, with
their conjugates, outside the finite set `S₀ ⊇ T.places`. At `v ∈ J`, `(x v).1` holds a tame
generator `γ_v` of inertia, a Frobenius element `φ_v` and a character to `ℤ / ℓ ^ N`, and
`s_v = (x v).2 i` in `O` is the slope for the index `i`. The first prime `P₀ ∈ J` has slope `0` and
`φ_{P₀} ∈ W`, and `V i` holds at `φ_v` and `φ_v^{-c}` if `s_v ≠ 0`, where `g^{-c} = (c g c)⁻¹` for
complex conjugation `c`. The ties on `J` are the relations `z(γ_v) = s_v • z(φ_v)` and
`z(γ_v^{-c}) = s_v • z(φ_v^{-c})` for `v ∈ J`. -/
def tiedSetting (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) :
    RelationSetting (T.reductionModule ha) (ℓ ^ N) where
  nsmul_eq_zero b := funext fun j ↦ nsmul_quot_eq_zero (ha.trans (pow_dvd_pow _ hN.le)) (b j)
  subgroup := T.reductionKer M N
  apply_eq_of_mem _ hg := T.smul_eq_self_of_mem_reductionKer ha hg
  cyclotomicCharMod_eq_one _ hg := (T.mem_reductionKer.1 hg).2
  notMem_of_isComplexConj hc := hc.false_of_isTotallyComplex.elim
  ρ_eq_one_of_isComplexConj hc := hc.false_of_isTotallyComplex.elim
  localPrimes := unionWithConj T.places (J.erase P₀)
  unramified g := fun ⟨v, hv, h_inertia⟩ ↦ LinearMap.ext fun b ↦ by
    change T.ρ g • b = b
    rw [T.unramified g ⟨v, fun h ↦ hv (mem_union_left _ h), h_inertia⟩, one_smul]
  place v := A v
  isPlaceOver v := (A v).property
  allowed v := localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) (A v) (QuotSpan a)
  coboundary_le := by
    rintro v - z ⟨b, hb⟩
    exact ⟨fun g ↦ T.ρ g • b - b, mem_selmerModule_of_subset
      (T.coboundary_mem_selmerModule hp hV ha b) .rfl (Set.subset_univ _), hb⟩

open scoped _root_.Classical in
/-- The dual `Sel^*(J)` of the tied Selmer group modulo `a`, given as the module of relations off
`R \ {P₀, P̄₀}`, for a finite set `R` of primes. These are the equivariant homomorphisms from
`U = T.reductionKer M N` to the character module of `T / a` that are unramified outside that set, so
at `P₀` and `P̄₀`, and satisfy the reciprocity law at split primes outside it. -/
abbrev dualSelmer (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) (R : Finset (FinPlace E)) :
    Submodule O (Gal(Ω/E) → CharacterModule (n → QuotSpan a)) :=
  (T.tiedSetting hp hV hN ha A).relations (R \ {P₀, star P₀})

end New.Selmer.SelmerDatum

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.Mirror
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Reciprocity at conjugate primes

Given a tied class `z` of full order whose Frobenius values at all new auxiliary primes are tame
values, one attaches to each member `y` of the dual group a `G`-map `η : T / a → (T / a)^{*c}` with
`η(z(h)) = y(h^c)` on `H`, which determines `y`. Here `G = Gal(Ω/E)`, `T / a` is the lattice modulo
`a`, `g^c = New.conjGal g` is the conjugate of `g` by complex conjugation, and `(T / a)^{*c}` is
the Cartier dual of `T / a` with `g` acting through `g^c`. The proof shows that the form
`Ψ(h, h') = ⟨z(h), y(h')⟩ - ⟨z(h'^c), y(h^c)⟩` vanishes on `H × H`.

* `New.Selmer.SelmerDatum.exists_isNewAuxiliaryPrime`: there are new auxiliary primes whose
  Frobenius element is near any element of `γ₀ H`, where `γ₀` is the tame generator at the first
  prime.
* `New.Selmer.SelmerDatum.mirrorForm_self_eq_zero`: first step, `Ψ(h, h) = 0` by reciprocity.
* `New.Selmer.SelmerDatum.mirrorForm_eq_zero`: second step, `Ψ = 0` by conjugation with `γ_*`.
* `New.Selmer.SelmerDatum.exists_linearMap_apply_eq_dualSelmer_conj`: third step, the map `η`.
* `New.Selmer.SelmerDatum.length_dualSelmer_le`: the dual group has length at most `globalTerm(T)`.

Notions from other files:
* `New.Selmer.SelmerDatum`: a lattice `T = O ^ n` with Galois action `T.ρ`, local conditions and an
  inertial element `γ_* = T.γ` that acts by a scalar; `T.tiedSelmer` is its tied Selmer group.
* `New.Selmer.SelmerDatum.reductionKer`, `New.Selmer.SelmerDatum.sahGroup`: the kernel `U` of the
  action on `T / ℓ ^ M` and `μ_{ℓ ^ N}`, and the group `H` generated by all `[g, γ_*]` and
  `[g, γ_*^c]`.
* `New.Selmer.SelmerDatum.dualSelmer`: the dual of the tied Selmer group, formed for a finite set
  `R` of primes. Its members are equivariant homomorphisms from `U` to the characters
  `T / a → ℚ/ℤ`, extended by zero to `Gal(Ω/E)`, that are unramified outside `R \ {P₀, P̄₀}` and
  satisfy reciprocity at split primes outside that set.
* `New.Selmer.IsTiedPrimes`: says that `J` is a set of auxiliary primes with data `x` (place,
  Frobenius element, tame generator, character, slopes). It has a first prime `P₀`, whose Frobenius
  element lies in `W` and whose slopes are `0`, so that tied classes are unramified there.
-/

noncomputable section

namespace New.Selmer

open _root_.Module _root_.Matrix.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.commutatorElement

namespace SelmerDatum

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n ι : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) {M N : ℕ} {a : O}

/-! ### New auxiliary primes -/

/-- The group `U ∩ U^c` of the elements `g` such that `g` and `g^c = conjGal g` lie in the kernel
`U = T.reductionKer M N` of the action on `T / ℓ ^ M` and on the `ℓ ^ N`-th roots of unity. It
contains `H = T.sahGroup` and the inertia groups at auxiliary primes. -/
def reductionKerInfConj (M N : ℕ) : Subgroup Gal(Ω/E) :=
  (T.reductionKer M N).toSubgroup ⊓ (T.reductionKer M N).toSubgroup.comap conjGal

variable {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
  {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i : ι}

/-! ### The form `Ψ` and the dual group -/

open scoped _root_.Classical in
/-- The functions `z` with `ev_φ z ∈ ev_γ (Sel^𝔮(J))` modulo `a`. Here `𝔮 = P` is a new prime with
Frobenius element `φ = l.frob` and tame generator `γ = l.tameGenerator`, `ev_g` (`evalConjPair g`)
takes the values at `g` and `g^{-c}`, and `Sel^𝔮(J)` is the tied Selmer group with ramification also
allowed at `𝔮, 𝔮̄`. -/
abbrev frobInTameImage (J : Finset (FinPlace E))
    (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)) (i : ι) (a : O) (P : FinPlace E)
    (l : AuxPrimeData E (ℓ ^ N)) : Submodule O (Gal(Ω/E) → n → QuotSpan a) :=
  ((T.tiedSelmer (insert P J) J x i a).map (evalConjPair l.tameGenerator)).comap
    (evalConjPair l.frob)

end SelmerDatum

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.OneSystem
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The universal twist and one system of equations for all twists

For homomorphisms `h_j : G → ℤ / q` let `ψ_X(g) = ∏ (1 + X_j) ^ (h_j g)`, and let `Sel(x)` be the
Selmer module of the twist of a representation by the value `ψ_x` at a point `x`. The members of all
`Sel(x)` are functions on one finite quotient of the Galois group, and the cocycle rule and the
other conditions are linear equations over `O[X]` for their values.

* `New.Selmer.universalChar`, `New.Selmer.IsTiedPrimes.universalChar_frob`,
  `New.Selmer.IsTiedPrimes.universalChar_tame_gen`: the polynomial `ψ_X` and its values at the
  auxiliary primes.
* `New.Selmer.finite_selmerModule`: for finite `S` and `ρ` locally constant modulo `ℓ ^ M`, the
  Selmer module with coefficients in a finite `O / a`, `a ∣ ℓ ^ M`, is finite.
* `New.Selmer.exists_matrix_selmerAtPoint_equiv`: there is one matrix `A` over `O[X]` such that each
  `Sel(x)` is isomorphic to the kernel of `A(x)` on a power of `O' / ℓ ^ M`.
* `New.Selmer.exists_isLeast_length_selmerAtPoint`, `New.Selmer.exists_sharp_polynomial`: the
  valuations of a set of polynomials (in the proof, maximal minors) bound the lengths of `Sel(x)` at
  all points over discrete valuation rings of characteristic zero, and one is sharp at a given
  point.

Notions from other files:
* `New.selmerModule ρ S L B`: the locally constant cocycles for `ρ` with values in `B ^ n` that are
  unramified outside `S` and obey the relations `L`.
* `New.obeying`, `New.mapRel`: a relation is a finitely supported `f : Γ →₀ Matrix n n O`; a
  function `c` obeys it if `∑ γ, f γ • c γ = 0`, and `mapRel e f` applies `e` to all entries of `f`.
* `New.Selmer.IsTiedPrimes ℓ S₀ V W N P₀ J d`: a finite set `J` of primes that, with their
  conjugates, avoid `S₀`, and a first prime `P₀ ∈ J`. At `v ∈ J`, `(d v).1` holds a place, a
  Frobenius element `φ`, a tame generator `γ` and a character to `ℤ / ℓ ^ N`, and `(d v).2 i ∈ O` is
  the slope for the index `i : ι`. The Frobenius element of `P₀` lies in `W`, and where the slope
  for `i` is not zero, the condition `V i` holds at `φ` and at `(c φ c)⁻¹` for the complex
  conjugation `c`.
* `New.QuotSpan a`, `New.Selmer.reduceModPow ℓ M ρ`: the ring `O / a`, and `ρ` modulo `ℓ ^ M`.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

noncomputable section

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.Module _root_.MvPolynomial _root_.Matrix.Module

variable {E G n σ Λ O O' : Type} [Field E] [EmbeddedNumberField E] [Monoid G] [Fintype n]
  [DecidableEq n] [Fintype σ] [CommRing Λ] [CommRing O] [CommRing O'] {q : ℕ} {S : Set (FinPlace E)}

/-- The module `Sel(x)`: the locally constant cocycles in `(O' / ℓ ^ M) ^ n` for the twist
`pointTwist h x e ρ` of `ρ` by `ψ_x` that are unramified outside `S` and obey the relations `L`,
with coefficients mapped by `e`. -/
def selmerAtPoint (ℓ M : ℕ) (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q))
    (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
    (e : O →+* O') (x : σ → O') : Submodule O' (Gal(Ω/E) → n → QuotSpan (ℓ ^ M : O')) :=
  selmerModule (pointTwist h x e ρ) S (mapRel e '' L) (QuotSpan (ℓ ^ M : O'))

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.Descent
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The descent

Primes are added as long as this makes the tied Selmer groups modulo `ϖ ^ k`, `1 ≤ k ≤ e`, shorter.
When no prime does, reciprocity bounds the dual Selmer group at the level given by the exponent of
the tied group, and the comparison of the lengths of the two groups gives the bound for the tied
group. All data are treated at once: a prime that is added for one datum has slope `0` for the
others, which means that their classes stay unramified there. Lengths count composition factors, so
that each step lowers the sum of the lengths by at least `1`.

* `New.Selmer.tilting`: off few residues of `a`, the kernel of `a • evγ - evφ` is short.
* `New.Selmer.exists_slope_totalTiedLength_lt`: one step of the descent.
* `New.Selmer.SelmerDatum.length_tiedSelmer_pow_le`: the bound when no step is possible.
* `New.Selmer.exists_isTiedPrimes_card_le_and_length_le`: boundedly many new primes with slopes make
  the tied Selmer groups of finitely many data short.

Throughout, `E` is a number field with a chosen embedding into the algebraic closure `Ω` of `ℚ`
(`New.EmbeddedNumberField`). From the first prime on, `E` is a CM field, `ℓ` is a prime
(`New.ThePrime`) and `S₀` is a finite set of finite places of `E`; for the Selmer data, `O` is the
integer ring of a finite extension of `ℚ_ℓ` (`New.PadicIntegerRing`).

Notions from other files:
* `New.selmerModule ρ S K B`: locally constant cocycles for `ρ` with values in `Bⁿ`, unramified
  outside `S` and obeying the linear relations `K`; `New.QuotSpan a` is the ring `O / a`.
* `New.Selmer.SelmerDatum ℓ S₀ g₀ O n`: a Galois lattice `T = Oⁿ` with local conditions, unramified
  outside a set `T.places ⊆ S₀`, on which `det(g - 1) ≠ 0` for `g = g₀, g₀^{-c}`.
  `T.tiedSelmer R J x i a` is its Selmer group modulo `a`, unramified outside `T.places ∪ R ∪ R̄`,
  with the ties `z(γ) = s • z(φ)` at the primes of `J` and their conjugates, `s` the slope of datum
  `i`. It is `Sel(J)` for `R = J` and `Sel^𝔮(J)` for `R = J ∪ {𝔮}`. The global term `T.globalTerm`
  is the supremum over `a ≠ 0` of the lengths of `Hom_G(T / a, (T / a)^{*c})`, and `T.placesTerm` is
  the sum `lt_S(T)` of the local terms at the places of `T.places` prime to `ℓ`.
* `New.Selmer.IsTiedPrimes ℓ S₀ V W N P₀ J x`: a set `J` of primes outside `S₀ ∪ S̄₀` with places,
  Frobenius elements `φ`, tame generators `γ`, characters to `ℤ / ℓ ^ N` and slopes, all recorded in
  `x`. The first prime `P₀ ∈ J` has slope `0` and its Frobenius element in the set `W`, and `V i`
  holds at `φ` and `φ^{-c}` where the slope for datum `i` is not zero.
* `New.Selmer.IsNewAuxiliaryPrime ℓ V S₀ J P₀ x i P l`: the prime `P` with data `l` may be added to
  `J` with any slope for datum `i`. In particular `P` and `P̄` lie outside `S₀ ∪ J`, and `V i` holds
  at `φ = l.frob` and `φ^{-c}`.
* `New.Selmer.evalConjPair g`: the evaluation `ev_g` of a function at `g` and at `g^{-c}`, the
  inverse of the complex conjugate of `g`.

## Relation to the literature

Lowering Selmer groups mod ℓ^n by new local conditions at Chebotarev primes with trivial Frobenius
is known in the literature. Related work: Fakhruddin–Khare–Patrikis, Relative deformation theory,
relative Selmer groups, and lifting irreducible Galois representations, 2021; Mazur–Rubin,
Diophantine stability, 2018; Darmon–Diamond–Taylor, Fermat's Last Theorem, 1995.
-/

noncomputable section

namespace New.Selmer

open _root_.Module _root_.IsLocalRing _root_.Module.IsLocalRing _root_.LinearMap

/-! ### Tilting -/

/-! ### Levels and the exponent of a Selmer group -/

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function

/-! ### Room for slopes -/

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)}

/-! ### The first prime -/

variable {O ι : Type} [CommRing O] [PadicIntegerRing O ℓ]

variable {n : ι → Type} [∀ i : ι, Fintype (n i)] [∀ i : ι, DecidableEq (n i)]
  (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O (n i))

/-! ### The loop over all data and levels -/

/-- The sum of the lengths of the tied Selmer groups `Sel(J)` of `T i` modulo `ϖ ^ k`, over all data
`i` and all levels `1 ≤ k ≤ i₀`. -/
def totalTiedLength [Fintype ι] (ϖ : O) (i₀ : ℕ) (J : Finset (FinPlace E)) {N : ℕ}
    (x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)) : ℕ∞ :=
  ∑ p ∈ univ ×ˢ Icc 1 i₀, length O ((T p.1).tiedSelmer J J x p.1 (ϖ ^ p.2))

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.StickelbergerSystems
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Stickelberger systems

A Stickelberger system consists of elements `Θ_Q` of the group rings over `ℤ̄_ℓ` of the class groups
`Cl_Q` of norm-one finite ideles, one for each finite set `Q` of places. Their values under
characters for `Q` change by Euler factors when `Q` grows to an auxiliary set. A character for
`Q` is a Galois character with `IsFromU1 (placesDividing E ℓ) Q`; it is read on `Cl_Q` through
`y / ȳ ↦ Art y`. Its order is not assumed to be a power of `ℓ`.

* `New.Selmer.U1ClassGroup`, `New.Selmer.groupRingEval`: the group `Cl_Q`, and the value of a
  function on the Galois group at an element of its group ring.
* `New.Selmer.StickelbergerSystem`, `New.Selmer.StickelbergerSystem.β`: the systems and their
  constant.

Notions from other files:
* `New.Ω`: the algebraic closure of `ℚ` into which every number field in this file is embedded;
  `Gal(Ω/E)` is the absolute Galois group of `E`, and `New.ClosurePlace` is the type of places
  (valuation subrings) of `Ω`.
* `New.IsFromU1 S I χ`, for sets `S` and `I` of finite places of a CM field `E`: the Galois
  character `χ` is locally constant and satisfies `χ(Art y) = η(y / ȳ)` for an idele class
  character `η` that is trivial on the local components at `S` and its conjugates and has
  modulus `I` away from these places.
* `New.IsAuxiliary S Q`: the places of `Q` have prime norm, neither they nor their conjugates lie in
  `S`, and their conjugates lie outside `Q`.
* `New.ellVal`: the valuation `v` on `ℚ̄_ℓ` with `v ℓ = 1`, cut off below at `0`; `New.intQpBar ℓ`
  is the ring `ℤ̄_ℓ` of integral elements.
* `New.artinMap`: the Artin map from the finite ideles to the abelianised Galois group.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Finset _root_.Finset

open scoped _root_.ENNReal

namespace Selmer

section ClassGroup

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  (Q : Finset (FinPlace E))

/-- The group `Cl_Q`: finite ideles `u` with `u ū = 1`, modulo those in `Eˣ` and the units that
are `≡ 1` at the primes of `Q`. -/
abbrev U1ClassGroup : Type :=
  unitary (𝔸f E) ⧸ Subgroup.closure {u : unitary (𝔸f E) |
    Unitary.toUnits u ∈ principalIdele.range ∨ Unitary.toUnits u ∈ idelesUnitOff ∅ ∧
      ∀ w ∈ Q, Valued.v ((ideleAt w (Unitary.toUnits u)).1 - 1) < 1}

/-- The class of `y / ȳ` in `Cl_Q`, for a finite idele `y`. -/
def divStarClass : (𝔸f E)ˣ →* U1ClassGroup Q := (QuotientGroup.mk' _).comp divStar.toMonoidHom

/-- Let `E` be a CM field, with complex conjugation `y ↦ ȳ`, and `Q` a finite set of finite places
of `E`. The map `divStarClass Q`, which sends a finite idele `y` to the class of `y / ȳ` in `Cl_Q`,
is surjective, by Hilbert's Theorem 90 for finite ideles. -/
lemma divStarClass_surjective (Q : Finset (FinPlace E)) :
    Function.Surjective (divStarClass Q : (𝔸f E)ˣ → U1ClassGroup Q) := by
  refine QuotientGroup.mk_surjective.forall.2 fun u ↦ ?_
  let σ : Gal(E/NumberField.maximalRealSubfield E) := NumberField.IsCMField.complexConj E
  -- The adele map of complex conjugation is, by definition, the involution `star`.
  have h_star_mul : adeleMap σ u.1 * u.1 = 1 := Unitary.coe_star_mul_self u
  have h_norm : ∏ i ∈ range (orderOf σ), adeleMap (↑(σ ^ i) : E →+* E) u.1 = 1 := by
    simpa [σ, NumberField.IsCMField.orderOf_complexConj, range, AlgEquiv.aut_one] using h_star_mul
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hilbert90_finite_idele h_norm
  have h_eq : u.1 * star y.1 = y.1 := hy
  have h_divStar : y.1 * star y⁻¹.1 = u.1 := by
    nth_rw 1 [← h_eq, mul_assoc, ← star_mul', Units.mul_inv, star_one, mul_one]
  exact ⟨y, congrArg QuotientGroup.mk (Subtype.ext h_divStar)⟩

variable {Q}

/-- A chosen element of the Galois group that lifts `Art y`, for a chosen finite idele `y` with
`y / ȳ` in the class `c`. -/
def galoisLift (c : U1ClassGroup Q) : Gal(Ω/E) :=
  (artinMap Gal(Ω/E) (Function.surjInv (divStarClass_surjective Q) c)).out

variable {O R R' : Type*} [CommSemiring O] [AddCommMonoid R] [Module O R] [AddCommMonoid R']
  [Module O R']

/-- The value of a function `f` on the Galois group, read on `Cl_Q` through `galoisLift` and
extended linearly, at an element of the group ring of `Cl_Q`. -/
def groupRingEval (f : Gal(Ω/E) → R) (a : MonoidAlgebra O (U1ClassGroup Q)) : R :=
  Finsupp.linearCombination O (fun c ↦ f (galoisLift c)) a.coeff

end ClassGroup

section EulerFactor

variable {K : Type*} [Field K] (exps : List ℤ) (a : K) (q : ℕ)

/-- The product of the factors `1 - a ^ (±1) q ^ (-e)` over a list of integers `e` and both
signs. -/
def eulerFactor : K :=
  (exps.map fun e ↦ ∏ ε : ℤˣ, (1 - a ^ (ε : ℤ) * (q : K) ^ (-e))).prod

end EulerFactor

variable (ℓ : ℕ) [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]

open scoped _root_.Classical in
/-- A Stickelberger system for a finite set `S₀` of places of the CM field `E` and an element `g₀`
of `Gal(Ω/E)` consists of a character `ϑ = twistChar` unramified outside `S₀` with `ϑ g₀ ≠ 1`, a
list of integers `exponents`, and an element `Θ_Q = element Q` of the group ring of `Cl_Q` over
`ℤ̄_ℓ` for every finite set `Q` of places, whose values under characters for `Q` change by Euler
factors when a place is added to `Q` such that the enlarged set is auxiliary for `S₀`. -/
structure StickelbergerSystem (S₀ : Finset (FinPlace E)) (g₀ : Gal(Ω/E)) where
  /-- The character `ϑ` by which the characters `ψ` are twisted in the Euler factors. -/
  twistChar : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ
  /-- `ϑ` is continuous; so its values are `ℓ`-adic units. -/
  continuous_twistChar : Continuous twistChar
  /-- `ϑ` is unramified outside `S₀`. -/
  unramified : ∀ g ∈ inertiaAbove (S₀ : Set (FinPlace E))ᶜ, twistChar g = 1
  /-- `ϑ` is not trivial at `g₀`. -/
  twistChar_apply_ne_one : twistChar g₀ ≠ 1
  /-- The list of exponents `e` of `(N P)⁻¹` in the Euler factors. -/
  exponents : List ℤ
  /-- The element `Θ_Q` of the group ring of `Cl_Q` attached to a finite set `Q` of places. -/
  element (Q : Finset (FinPlace E)) : MonoidAlgebra (intQpBar ℓ) (U1ClassGroup Q)
  /-- The trivial character does not vanish at the element for the empty set. -/
  one_element_empty_ne_zero : groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (element ∅) ≠ 0
  /-- The norm relation: for a character `ψ` for `Q`, adding a prime `P` to `Q` multiplies the
  value of `ψ` by the factors `1 - (ϑ ψ)(φ) ^ (±1) (N P) ^ (-e)`, where `φ` is any Frobenius
  element at `P`. As both signs occur, arithmetic and geometric Frobenius elements give the same
  product. -/
  element_insert (Q : Finset (FinPlace E)) (P : FinPlace E) (hP : P ∉ Q)
    (hQ : IsAuxiliary S₀ (insert P Q)) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ)
    (hψ : IsFromU1 (placesDividing E ℓ) Q ψ) (A : ClosurePlace) (hA : IsPlaceOver A P)
    (φ : Gal(Ω/E)) (hφ : IsFrob A P.q φ) :
    groupRingEval ψ (element (insert P Q)) =
      groupRingEval ψ (element Q) * eulerFactor exponents ((twistChar φ : PadicAlgCl ℓ) * ψ φ) P.q

namespace StickelbergerSystem

variable {ℓ} {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} (Y : StickelbergerSystem ℓ S₀ g₀)

/-- For a Stickelberger system `Y`, the number `β = v(1(Θ_∅)) + ∑_e 2 v(ϑ(g₀) - 1)`. Here `v` is
the `ℓ`-adic valuation `ellVal`, `ϑ = Y.twistChar`, `g₀` is the Galois element at which the system
has `ϑ(g₀) ≠ 1`, `e` runs over the list `Y.exponents`, and `1(Θ_∅)` is the value of the trivial
character at the group-ring element `Θ_∅ = Y.element ∅`. -/
def β : ℝ≥0∞ :=
  ellVal (groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (Y.element ∅)) +
    Y.exponents.length * (2 * ellVal (Y.twistChar g₀ - 1 : PadicAlgCl ℓ))

end StickelbergerSystem

end Selmer

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.StickelbergerLine
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Stickelberger systems on a line

Let `P = ψ_X(Θ_J)` be the value of the polynomial character `ψ_X = ∏_j (1 + X_j) ^ h_j` at the
element `Θ_J` of a Stickelberger system, where `J` is a set of tied auxiliary primes, the first
prime `P₀` included. On the line on which all variables but the one of `P₀` vanish, `P` is a
polynomial `P(X, 0)` in one variable. Up to a power of `1 + X` it is congruent to `R₀ R₁` modulo
`(1 + X) ^ ℓ ^ N - 1`. Here `R₀` comes from the element for `{P₀}` and has `v(R₀(0)) ≤ β` if
`ϑ(φ_{P₀})` is close enough to `ϑ(g₀)` and `N` is large, and `R₁` comes from the Euler factors at
the other primes and has small Gauss valuation. If `ρ ≤ 1` and `v_ρ(R₀ R₁) < N ρ`, the congruence
bounds the valuation of `P` at a point where `R₀ R₁` attains its Gauss valuation.

* `New.Selmer.StickelbergerSystem.exists_congruence_lineChar_element`: the congruence.
* `New.Selmer.StickelbergerSystem.exists_point_ellVal_universalChar_le`: an upper bound for the
  valuation of `P` at some point whose coordinates have valuation at least `ρ`.

Notions from other files:
* `New.Selmer.StickelbergerSystem`: elements `Θ_Q` of the group rings of class groups `Cl_Q` with a
  norm relation, a character `ϑ`, a list of integers `e`, and the number `β`.
* `New.Selmer.IsTiedPrimes`: an auxiliary set `J` of primes with places, Frobenius elements `φ`,
  tame generators `γ`, characters `h` to `ℤ / ℓ ^ N` and slopes, and a first prime `P₀ ∈ J`; for
  primes `v, w ≠ P₀` of `J` one has `h_{P₀}(φ_v) = 1` and `h_w(φ_v) = 0`.
* `New.Selmer.groupRingEval`: the value of a function on `Gal(Ω/E)`, read on `Cl_Q` and extended
  linearly, at an element of the group ring of `Cl_Q`.
* `New.ellVal`: the valuation `v` of `ℚ̄_ℓ` with `v(ℓ) = 1`, cut off at `0` from below;
  `New.intQpBar` is its valuation ring.
* `New.Selmer.gaussVal`: the Gauss valuation `v_ρ(g) = min_i (v(y_i) + ρ i)` of `g = ∑ y_i Y ^ i`.
-/

noncomputable section

namespace New.Selmer

open _root_.GRHReadable.Finset _root_.Finset _root_.Filter _root_.GRHReadable.Polynomial _root_.Polynomial

open scoped _root_.GRHReadable.NNReal _root_.NNReal _root_.ENNReal _root_.NNRat

section Line

variable {ℓ : ℕ} [ThePrime ℓ] {E σ : Type} [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] {q : ℕ} {Q : Finset (FinPlace E)}

/-- The polynomial `(1 + X) ^ (h g)`, with the exponent `h g ∈ ℤ / q` read as a natural number. It
is the restriction of `ψ_X(g) = ∏ (1 + X_j) ^ (h_j g)` to the line on which all variables but the
one belonging to `h` vanish. -/
def lineChar (h : Gal(Ω/E) →* Multiplicative (ZMod q)) (g : Gal(Ω/E)) : (intQpBar ℓ)[X] :=
  (1 + X) ^ (h g).toAdd.val

end Line

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.Untied
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The failure to be tied

At a prime of norm `≡ 1` modulo `ℓ ^ N`, a Frobenius element `φ` and an inertial element `γ` commute
up to wild inertia and `ℓ ^ N`-th powers of inertia. If these act trivially and a cocycle `z`
vanishes on them, then `z(γ φ) = z(φ γ)`, which is the relation `(φ - 1) z(γ) = (γ - 1) z(φ)`.

Let `𝔮₀` be the first auxiliary prime and `s_𝔮` the slopes at the others. At a point of the line
`X_{𝔮₀} = Y`, `X_𝔮 = s_𝔮 Y` the relation puts `tie_w(z) = z(γ_w) - s_𝔮 z(φ_w)`, for `w = 𝔮, 𝔮̄`, in
the kernel of `φ_w - 1` for the twisted action. At `Y = 0` it does the same for `z(γ_w)`,
`w = 𝔮₀, 𝔮̄₀`. The valuation of a determinant bounds the length of the kernel.

* `New.Selmer.sub_one_smul_eq_of_tame`: the relation.
* `New.Selmer.selmerOnLine`: the Selmer module of the twist at a point of the line.
* `New.Selmer.IsTiedPrimes.relLength_tied_le`: the failure to be tied at the primes other than the
  first is at most `v(P¹(y))`, where `P¹ = New.Selmer.tiePolynomial`.
* `New.Selmer.IsTiedPrimes.relLength_tieRelations_le_sum_addVal_det`: the cost of dropping the ties
  at the first prime and its conjugate, at the point `0`.

Letters: `J` is the set of all auxiliary primes, `P₀ ∈ J` is the first prime `𝔮₀`, and `d` attaches
to `v ∈ J` the elements `φ_v = (d v).1.frob` and `γ_v = (d v).1.tameGenerator`, the homomorphism
`λ_v = (d v).1.character` to `ℤ / ℓ ^ N` and, for each index `i : ι`, the slope `(d v).2 i`.
Coefficients are taken modulo `ℓ ^ M`.

Notions from other files:
* `New.Selmer.IsTiedPrimes`: an auxiliary set `J` of primes with places, Frobenius elements `φ`,
  tame generators `γ`, characters to `ℤ / ℓ ^ N` and slopes, and a first prime `P₀ ∈ J`.
* `New.Selmer.tieRelations`: the ties `z(γ) = s z(φ)` at the primes of a set and at their
  conjugates.
* `New.Selmer.universalChar`: the polynomial `ψ_X(g) = ∏ (1 + X_j) ^ (h_j g)`;
  `New.Selmer.selmerAtPoint` is the Selmer module `Sel(x)` of the twist by `ψ_x`.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

noncomputable section

namespace New.Selmer

open _root_.GRHReadable.Finset _root_.Finset

open scoped _root_.GRHReadable.Polynomial _root_.Polynomial

variable {ℓ : ℕ}

section Line

open _root_.Matrix.Module _root_.Module _root_.IsDiscreteValuationRing _root_.GRHReadable.Polynomial _root_.Polynomial

variable {E ι O n : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  [CommRing O] [Fintype n] [DecidableEq n]
  {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {S₀ J : Finset (FinPlace E)} {M N : ℕ}
  {P₀ : FinPlace E} {ρ : Gal(Ω/E) →* Matrix n n O}
  {d : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)}

/-- The Selmer module at the point `Y = y` of the line with index `i`. The point `x` has coordinates
`x_{P₀} = y` and `x_v = e(s_v) y` for `v ≠ P₀` in `J`, where `s_v = (d v).2 i` (`lineDirection`).
The module is `Sel(x)` (`selmerAtPoint`) for the characters that `d` attaches to the primes of `J`:
the locally constant cocycles in `(O' / ℓ ^ M) ^ n` for the twist of `ρ` at `x` that are unramified
outside `S` and obey the linear relations `L`. -/
def selmerOnLine (ℓ M : ℕ) {q : ℕ} (ρ : Gal(Ω/E) →* Matrix n n O) (P₀ : FinPlace E)
    (J : Finset (FinPlace E)) (d : FinPlace E → AuxPrimeData E q × (ι → O)) (i : ι)
    {O' : Type} [CommRing O'] (e : O →+* O') (y : O') (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) : Submodule O' (Gal(Ω/E) → n → QuotSpan (ℓ ^ M : O')) :=
  selmerAtPoint ℓ M (fun v : J ↦ (d v).1.character) ρ S L e fun v : J ↦
    e (lineDirection P₀ J d i v) * y

end Line

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.Line
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Restriction to a line

For Selmer data and Stickelberger systems there is an integer `s₀` such that, for each radius `r`
with `0 < r` and `s₀ r < 1` and each large `N`, we find auxiliary primes `𝔮` and, for each datum and
each system, a polynomial `P` in variables `X_𝔮`. At a point `x = (ζ_𝔮 - 1)_𝔮` given by `ℓ ^ N`-th
roots of unity, `v(P(x))` bounds the length of the twisted Selmer group of a datum `T` if it is less
than `β_T + 1`, and `P(x)` is the twisted value of a system. At some point with coordinates of
valuation at least `r`, the valuation of `P` is at most `β + s₀ r`, where `β` is the number of the
datum or system. For a datum this point is taken on the line `X_{𝔮₀} = Y`, `X_𝔮 = s_𝔮 Y`, where `𝔮₀`
is the first prime and the `s_𝔮` are the slopes of the datum at the other primes.

For a datum, `v(P(x))` is bounded by `v(P⁰(y)) + v(P¹(y))` at the point `x` of the line with
`Y = y`. Here `P⁰` is the restriction to the line of a minor for the tied module that is sharp at
`0`, so that `v(P⁰(0)) ≤ β_T`, the polynomial `P¹` bounds the failure to be tied, and `y` is generic
for both.

* `New.Selmer.SelmerDatum.TwistedLengthLe`: a bound for the length of the twisted Selmer group.
* `New.Selmer.SelmerDatum.exists_boundsSelmer_and_eval_dvd`,
  `New.Selmer.SelmerDatum.exists_boundsSelmer_ellVal_eval_le`: the choice of `P⁰`, of `y` and of the
  polynomial `P` of a datum.
* `New.Selmer.IsTorsionLevel`: the power `ℓ ^ M` modulo which the Selmer modules are computed.
* `New.Selmer.TwistPolynomials`, `New.Selmer.exists_twistPolynomials`: the primes, polynomials and
  points.

Letters: for a set of tied primes (`New.Selmer.IsTiedPrimes`), `J` is the set `Q` of all auxiliary
primes, `P₀ ∈ J` is the first prime `𝔮₀`, and `d` attaches to `v ∈ J` a Frobenius element, a tame
generator, the homomorphism `λ_v = (d v).1.character` to `ℤ / ℓ ^ N` and the slopes `(d v).2 i`.

Notions from other files:
* `New.selmerModule ρ S L B`: the locally constant cocycles for `ρ` with values in `B ^ n` that are
  unramified outside `S` and obey the linear relations `L`. The coefficients `B` are
  `New.QuotSpan a = O / a` or `New.Selmer.DivisibleQuot O = Frac(O) / O`.
* `New.Selmer.SelmerDatum`: a lattice `T` with local conditions and the number `β_T`;
  `New.Selmer.SelmerDatum.tiedSelmer` is its tied Selmer group.
* `New.Selmer.StickelbergerSystem`: elements `Θ_Q` of the group rings of class groups `Cl_Q` with a
  norm relation, and the number `β`.
* `New.CoeffRing`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`;
  `New.CoeffRing.normLength` scales lengths so that `O / ℓ` has length `1`.

## Relation to the literature

See `New.Congruences.Selmer.TwistingTheorem` for related work.
-/

noncomputable section

namespace New.Selmer

open _root_.GRHReadable.Finset _root_.Finset _root_.Filter _root_.Module _root_.MvPolynomial _root_.Subalgebra

open scoped _root_.GRHReadable.NNReal _root_.NNReal _root_.ENNReal _root_.NNRat

section Choice

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)}

namespace SelmerDatum

/-- The Selmer group `Sel_Q(T ψ)` modulo `a` of a Selmer datum `T`, for a character `ψ` with values
in a ring `O'` over `O` (by the map `e`): the cocycles in `T ψ ⊗ O' / a` that vanish at the element
`γ_* = T.γ`, are unramified outside `S ∪ Q ∪ Q̄`, where `S = T.places`, and satisfy the
local conditions of `T`. If `ψ(γ_*) = 1`, each class has exactly one cocycle that vanishes at
`γ_*`. -/
def twistedSelmer {O O' n : Type} [CommRing O] [PadicIntegerRing O ℓ] [CommRing O'] [Fintype n]
    [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) (Q : Finset (FinPlace E)) (e : O →+* O')
    (ψ : Gal(Ω/E) →* O') (a : O') : Submodule O' (Gal(Ω/E) → n → QuotSpan a) :=
  selmerModule (twistRep e ψ T.ρ) (unionWithConj T.places Q) (mapRel e '' T.classRelations)
    (QuotSpan a)

/-- The Selmer group `Sel_Q(T ψ)` of a Selmer datum `T` with divisible coefficients, for a character
`ψ` with values in a discrete valuation ring `O'` over `O` (by the map `e`): the cocycles in
`T ψ ⊗ Frac(O') / O'` that vanish at `γ_* = T.γ`, are unramified outside `S ∪ Q ∪ Q̄`,
where `S = T.places`, and satisfy the local conditions of `T`. -/
def divisibleSelmer {O O' n : Type} [CommRing O] [PadicIntegerRing O ℓ] [CommRing O'] [DVR O']
    [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) (Q : Finset (FinPlace E))
    (e : O →+* O') (ψ : Gal(Ω/E) →* O') : Submodule O' (Gal(Ω/E) → n → DivisibleQuot O') :=
  selmerModule (twistRep e ψ T.ρ) (unionWithConj T.places Q) (mapRel e '' T.classRelations)
    (DivisibleQuot O')

/-- The length over `O'` of the Selmer group `Sel_Q(T ψ)` with coefficients in `Frac(O') / O'`. -/
def divisibleLength {O O' n : Type} [CommRing O] [PadicIntegerRing O ℓ] [CommRing O'] [DVR O']
    [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n) (Q : Finset (FinPlace E))
    (e : O →+* O') (ψ : Gal(Ω/E) →* O') : ℕ∞ :=
  length O' (T.divisibleSelmer Q e ψ)

/-- For all large coefficient rings `O' ⊇ O`, the character `ψ` has values in `O'` and the group
`Sel_Q(T ψ)` with coefficients in `Frac(O') / O'` has length at most `b`, normalised by
`len O' / ℓ = 1`. -/
def TwistedLengthLe {O : CoeffRing ℓ} {n : Type} [Fintype n] [DecidableEq n]
    (T : SelmerDatum ℓ S₀ g₀ O.val n) (Q : Finset (FinPlace E)) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ)
    (b : ℝ≥0∞) : Prop :=
  ∀ᶠ O' : CoeffRing ℓ in atTop, ∃ hO : O ≤ O', ∃ ψ' : Gal(Ω/E) →* O'.val,
    (∀ g : Gal(Ω/E), (ψ' g : PadicAlgCl ℓ) = ψ g) ∧
    O'.normLength (T.divisibleLength Q (inclusion hO).toRingHom ψ') ≤ b

end SelmerDatum

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Polynomial _root_.Polynomial

/-- The polynomial `P` bounds the length of `Sel(x)`, the Selmer module modulo `ℓ ^ M` of the twist
of `ρ` by `ψ_x(g) = ∏ (1 + x_j) ^ (h_j g)`: we have `len Sel(x) ≤ v(P(x))` at all points `x` over
all discrete valuation rings of characteristic zero over `O`, not only where `ψ_x` is a
character. -/
def BoundsSelmer (ℓ : ℕ) {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    {O n σ : Type} [CommRing O] [Fintype n] [DecidableEq n] [Fintype σ] {q : ℕ} (M : ℕ)
    (h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) (ρ : Gal(Ω/E) →* Matrix n n O)
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O)) (P : MvPolynomial σ O) : Prop :=
  ∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O'] (e : O →+* O') (x : σ → O'),
    length O' (selmerAtPoint ℓ M h ρ S L e x) ≤ addVal O' (P.eval₂ e x)

/-- The restriction of a polynomial to the line `X_j = a_j Y`. -/
def restrictToLine {O σ : Type} [CommRing O] (a : σ → O) (P : MvPolynomial σ O) : O[X] :=
  MvPolynomial.aeval (fun j : σ ↦ Polynomial.C (a j) * Polynomial.X) P

end Choice

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)}

variable {ι κ : Type} {n : ι → Type} [∀ i : ι, Fintype (n i)] [∀ i : ι, DecidableEq (n i)]
  {O : CoeffRing ℓ}

/-- `ℓ ^ M` is a suitable level of torsion for the Selmer data `T i`: the exponent `M` exceeds the
normalised numbers `β_T` by more than `1`, and the residue field of `O` is large. -/
structure IsTorsionLevel (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i)) (M : ℕ) : Prop where
  /-- `M > β_T + 1` for each datum, with `β_T` scaled so that `O / ℓ` has length `1`. -/
  β_lt (i : ι) : O.normLength (T i).β + 1 < M
  /-- The residue field has more than `2 rank(T i) len(O / ℓ ^ M) + 1` elements, which leaves room
  for the choice of slopes. -/
  lt_card_residueField (i : ι) :
    2 * Fintype.card (n i) * IsDiscreteValuationRing.addVal O.val (ℓ ^ M) + 1 <
      Nat.card (IsLocalRing.ResidueField O.val)

/-- Auxiliary primes, homomorphisms to `ℤ / ℓ ^ N`, and polynomials with points for Selmer data
`T i` and Stickelberger systems `Y k`, for an integer `s₀` and a radius `r`. Valuations are those
of `ellVal`, with `v(ℓ) = 1`. -/
structure TwistPolynomials (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i))
    (Y : κ → StickelbergerSystem ℓ S₀ g₀) (s₀ : ℕ) (r : ℚ≥0) (N : ℕ) where
  /-- The set `Q` of primes. -/
  auxPrimes : Finset (FinPlace E)
  /-- `Q` is auxiliary for `S₀`. -/
  auxiliary : IsAuxiliary S₀ auxPrimes
  /-- `Q` has at most `s₀ / 2` primes. -/
  two_mul_card_le : 2 * #auxPrimes ≤ s₀
  /-- The homomorphisms `λ_𝔮` to `ℤ / ℓ ^ N`, one for each prime `𝔮` of `Q`. -/
  primeChar : auxPrimes → Gal(Ω/E) →* Multiplicative (ZMod (ℓ ^ N))
  /-- `λ_𝔮` is continuous and `λ_𝔮(Art y) = η(y / ȳ)` for an idele class character `η` of tame
  level `𝔮` that is trivial above `ℓ`. So it is anticyclotomic, unramified outside `𝔮` and `𝔮̄`, and
  zero on the decomposition groups above `ℓ`. -/
  isFromU1_primeChar (v : auxPrimes) : IsFromU1 (placesDividing E ℓ) {v.val} (primeChar v)
  /-- `λ_𝔮` is onto on inertia at `𝔮`. -/
  exists_eq_ofAdd_one (v : auxPrimes) : ∃ g ∈ inertiaAbove {v.val},
    primeChar v g = Multiplicative.ofAdd 1
  /-- The polynomials of the data. -/
  datumPoly : ι → MvPolynomial auxPrimes (intQpBar ℓ)
  /-- The polynomials of the systems. -/
  systemPoly : κ → MvPolynomial auxPrimes (intQpBar ℓ)
  /-- The points of the data. -/
  datumPoint : ι → auxPrimes → intQpBar ℓ
  /-- The points of the systems. -/
  systemPoint : κ → auxPrimes → intQpBar ℓ
  /-- The coordinates of the point of a datum have valuation at least `r`. -/
  le_ellVal_datumPoint (i : ι) (v : auxPrimes) : (r : ℝ≥0) ≤ ellVal (datumPoint i v).val
  /-- The coordinates of the point of a system have valuation at least `r`. -/
  le_ellVal_systemPoint (k : κ) (v : auxPrimes) : (r : ℝ≥0) ≤ ellVal (systemPoint k v).val
  /-- At the point of a datum, `v(P) ≤ β_T + s₀ r`. -/
  ellVal_datumPoly_le (i : ι) :
    ellVal (eval (datumPoint i) (datumPoly i)).val ≤ O.normLength (T i).β + s₀ * (r : ℝ≥0)
  /-- At the point of a system, `v(P) ≤ β + s₀ r`. -/
  ellVal_systemPoly_le (k : κ) :
    ellVal (eval (systemPoint k) (systemPoly k)).val ≤ (Y k).β + s₀ * (r : ℝ≥0)
  /-- For `ℓ ^ N`-th roots of unity `ζ_𝔮`, `ψ = ∏ ζ_𝔮 ^ λ_𝔮` and `x = (ζ_𝔮 - 1)_𝔮`, the value of `ψ`
  at the element `Θ_Q` of a system is `P(x)`. -/
  groupRingEval_eq_eval (ζ : auxPrimes → intQpBar ℓ)
    (hζ : ∀ v : auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) (k : κ) :
    groupRingEval (pointChar primeChar (fun v : auxPrimes ↦ (ζ v : PadicAlgCl ℓ)) hζ)
      ((Y k).element auxPrimes) =
      (eval (fun v : auxPrimes ↦ ζ v - 1) (systemPoly k) : intQpBar ℓ)
  /-- For the same `ψ` and `x`, the group `Sel_Q(T ψ)` has length at most `v(P(x))` if
  `v(P(x)) < β_T + 1`. -/
  length_le (ζ : auxPrimes → intQpBar ℓ) (hζ : ∀ v : auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (i : ι)
    (h_lt : ellVal (eval (fun v : auxPrimes ↦ ζ v - 1) (datumPoly i)).val <
      O.normLength (T i).β + 1) :
    (T i).TwistedLengthLe auxPrimes
      (pointChar primeChar (fun v : auxPrimes ↦ (ζ v : PadicAlgCl ℓ)) hζ)
      (ellVal (eval (fun v : auxPrimes ↦ ζ v - 1) (datumPoly i)).val)

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.GeneralTheorem
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.NNReal end GRHReadable.NNReal
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Twisting, general form

For finitely many Selmer data and Stickelberger systems (under the hypotheses of
`New.Selmer.exists_anticyclotomic_twist`) there is one anticyclotomic character whose first `m`
powers have short Selmer groups, values of small valuation at the elements of the systems, and
values far from `1` at the tame generators. The character is `∏ ζ_𝔮 ^ λ_𝔮`, with the `λ_𝔮` of
`New.Selmer.exists_twistPolynomials` and roots of unity `ζ_𝔮` from
`New.Selmer.exists_rootsOfUnity_ellVal_eval_le_add`.

* `New.Selmer.IsSmallTwist`: the bounds for one character.
* `New.Selmer.exists_rootsOfUnity_ellVal_eval_le`: roots of unity that serve all powers up to `m`.
* `New.Selmer.exists_anticyclotomic_twist`: one twist that works for all powers up to `m`.

Notions from other files:
* `New.Selmer.SelmerDatum ℓ S₀ g₀ O n`: a lattice `T = O ^ n` with an action of `Gal(Ω/E)`
  unramified outside `S₀`, local conditions above `ℓ`, and the number `β_T`, which includes the
  valuations of `det(ρ g - 1)` for `g = g₀` and its conjugate inverse. `TwistedLengthLe Q ψ b`
  says that its Selmer group `Sel_Q(T ψ)` has normalised length at most `b` over all large
  coefficient rings (`CoeffRing.normLength`: `len (O / ℓ) = 1`).
* `New.Selmer.StickelbergerSystem ℓ S₀ g₀`: a character `ϑ` unramified outside `S₀` with
  `ϑ g₀ ≠ 1`, elements `Θ_Q` of the group rings of class groups `Cl_Q` with a norm relation, and
  the number `β`.
* `New.Selmer.TwistPolynomials T Y s₀ r N`: an auxiliary set `Q` of at most `s₀ / 2` primes,
  homomorphisms `λ_𝔮` to `ℤ / ℓ ^ N` for `𝔮 ∈ Q`, and for each datum and system a polynomial in
  variables indexed by `Q` with a point whose coordinates have valuation at least `r`.
* `New.ellVal`: the valuation `v` on `PadicAlgCl ℓ` with `v(ℓ) = 1`, read in `[0, ∞]`.
-/

noncomputable section

namespace New.Selmer

open _root_.GRHReadable.Finset _root_.Finset _root_.Filter _root_.Module _root_.MvPolynomial _root_.IsDiscreteValuationRing _root_.IsLocalRing _root_.Module.IsLocalRing

open scoped _root_.GRHReadable.NNReal _root_.NNReal _root_.ENNReal _root_.NNRat

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)}
  {g₀ : Gal(Ω/E)} {ι κ : Type} {n : ι → Type} [∀ i : ι, Fintype (n i)] [∀ i : ι, DecidableEq (n i)]
  {O : CoeffRing ℓ} (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.1 (n i))
  (Y : κ → StickelbergerSystem ℓ S₀ g₀)

open scoped _root_.Classical in
/-- The conclusions of the general twisting theorem for Selmer data `T i`, Stickelberger systems
`Y k`, a bound `ε`, a set of primes `Q` and one character `ψ`. The datum `T i` is a lattice
`O ^ n i` with a Galois action unramified outside `S₀`, local conditions above `ℓ` and a finite
number `β_T = (T i).β`, a sum of lengths of `O`-modules. The system `Y k` has elements
`Θ_Q = (Y k).element Q` of the group rings of class groups `Cl_Q` and a finite number
`β = (Y k).β`, a sum of valuations. The element `g₀` enters the bounds through `β_T` and `β`.
Below, `v` is the valuation `ellVal` with `v(ℓ) = 1`. -/
structure IsSmallTwist (ε : ℝ≥0) (Q : Finset (FinPlace E)) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ) :
    Prop where
  /-- `ψ` comes by `y ↦ y / ȳ` from an idele class character of tame level `Q` trivial above `ℓ`;
  so it is locally constant, anticyclotomic, unramified outside `Q ∪ Q̄` and trivial on the
  decomposition groups above `ℓ`. -/
  isFromU1 : IsFromU1 (placesDividing E ℓ) Q ψ
  /-- The order of `ψ` is a power of `ℓ`. -/
  exists_pow_eq_one : ∃ h : ℕ, ψ ^ ℓ ^ h = 1
  /-- `ψ` is ramified at every prime of `Q`. -/
  ramified : ∀ v ∈ Q, ∃ g ∈ inertiaAbove {v}, ψ g ≠ 1
  /-- (a) `len Sel_Q(T ψ) ≤ β_T + ε` for each datum, with lengths scaled so that
  `len (O / ℓ) = 1`. -/
  length_le (i : ι) : (T i).TwistedLengthLe Q ψ (O.normLength (T i).β + ε)
  /-- (b) `v(ψ(Θ_Q)) ≤ β + ε` for each system. -/
  ellVal_value_le (k : κ) : ellVal (groupRingEval ψ ((Y k).element Q)) ≤ (Y k).β + ε
  /-- (c) `∑ v(ψ(γ_w) - 1) ≤ ε`, over `w ∈ Q ∪ Q̄`, for any tame generators `γ_w` at any places
  `A w` above `w`. -/
  sum_le_of_isTameGenerator (A : FinPlace E → ClosurePlace)
    (hA : ∀ w : FinPlace E, IsPlaceOver (A w) w)
    (γ : ∀ w : FinPlace E, inertiaGroup Gal(Ω/E) (A w))
    (hγ : ∀ w : FinPlace E, IsTameGenerator (γ w)) :
    ∑ w ∈ Q ∪ Q.image star, ellVal (ψ (γ w) - 1) ≤ ε

namespace TwistPolynomials

variable {T Y} {s₀ N : ℕ} {r : ℚ≥0} (X : TwistPolynomials T Y s₀ r N) {ζ : X.auxPrimes → intQpBar ℓ}

/-- The character `ψ = ∏ ζ_𝔮 ^ λ_𝔮`, a product over the primes `𝔮` of `X.auxPrimes`, for twist
polynomials `X` with homomorphisms `λ_𝔮 = X.primeChar 𝔮` to `ℤ / ℓ ^ N`, and for roots of unity
`ζ_𝔮` of order dividing `ℓ ^ N` in the ring `intQpBar ℓ` of integers of `PadicAlgCl ℓ`. The
parameters `s₀` (at least twice the number of primes) and `r` (a lower bound for the valuations of
the points of `X`) play no part in the definition. -/
abbrev twist (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) :
    Gal(Ω/E) →* PadicAlgCl ℓ :=
  pointChar X.primeChar (fun v ↦ (ζ v : PadicAlgCl ℓ)) hζ

/-- If each `ζ_𝔮` has order dividing `ℓ ^ N`, then so does each `ζ_𝔮 ^ j`. -/
lemma coe_pow_apply_pow_eq_one (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) (j : ℕ)
    (v : X.auxPrimes) : ((ζ ^ j) v : PadicAlgCl ℓ) ^ ℓ ^ N = 1 := by
  rw [Pi.pow_apply, SubmonoidClass.coe_pow, pow_right_comm, hζ v, one_pow]

end TwistPolynomials

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Bessel.OpenCellBound
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Bounds near a point of Ω and the open cell bound for a Bessel system

Write Ω = `New.Shape.openCell`, 𝗀(Z) = |det Z|² − |D_ϱ|² and ν(Z)² = 1 − |ξ|², where ξ is the last
diagonal entry of Z⁻¹. At and near a point `Z` of Ω (so `0 < 𝗀(Z)`) the matrix, its inverse, 𝗀 and ν
obey explicit size bounds. Such bounds on a ball supply the hypothesis of
`New.RealPlace.lintegral_gramSection_integral_le`. For a Bessel system, a family of kernels is then
shown to be an `L²` contraction at each `γ` in `New.Shape.G₁` whose frame Gram matrix lies in Ω,
provided that some `y` and `γ⁻¹ y` both lie in a frame box of large enough size.

## Main definitions and results

* `New.RealPlace.isBoundedInCell_of_inv_le_gramDiscReal`: if `M⁻¹ ≤ 𝗀(Z)` and the entries of `Z` are
  at most `M ^ 2`, a power of `M` bounds the matrix, its inverse and `1 / ν`.
* `New.RealPlace.gramDiscReal_div_two_le_and_isBoundedInCell`: on a small ball about such a `Z` the
  matrix stays in Ω with these bounds, and 𝗀 drops by at most a factor two.
* `New.BesselSystem.exists_isOpenCellBound`: the family of shifted kernels is a contraction from
  `L²(ν)` to `L²(m)`, with `m` a probability measure and `ν` of total mass at most `pairingBoundSq`
  (`New.BesselSystem.IsOpenCellBound`).

Notions from other files:
* `New.RealPlace.gramDiscReal`: 𝗀(Z) = |det Z|² − |D_ϱ|² for a (ϱ+1)×(ϱ+1) complex matrix Z
  (`New.Shape.FrameMatrix`), where D_l (`New.leadingMinor`) is the leading principal minor of order
  l.
* `New.Shape.openCell`: The set of invertible (ϱ+1)×(ϱ+1) complex matrices whose inverse has last
  diagonal entry ξ of absolute value less than 1; `New.RealPlace.oneSubNormSqInvCorner` is
  ν² = 1 − |ξ|².
* `New.RealPlace.gramSection`: For Z in Ω, an element γ_Z of G₁ whose frame Gram matrix
  (`New.realFrameGram`) is Z.
* `New.frameBox`: The set of y in G₁ such that every vector y⁻¹f_a of the moved frame
  (`New.frameVector`) has Euclidean norm at most a given bound.
* `New.besselLength`: For y in G₁, the infimum of ‖sy‖ + 1 over s in the Bessel subgroup S
  (`New.Shape.Form.besselS`).
* `New.BesselSystem 𝔰 B f`: a Bessel function `besselFn .full` on G₁ with values in ℂ^I, its cut
  `besselFn .cut` and their bounds. The real `B ≥ 8 r` (r the rank of G₁) sets the scale of the
  bounds, the natural number `f` the rate of decay, and |I| / `deg` is the constant of Schur's
  bound.

## Relation to the literature

See `New.Spanning.Bessel.FillingData` for related work.
-/

/-!
## Sizes at and near a point of Ω

Norms of matrices are `L²` operator norms.
-/

/-!
## The open cell bound for a Bessel system

Let `γ` in `New.Shape.G₁` have its frame Gram matrix in the open cell, and let `X` be a Bessel
system (`New.BesselSystem`). For shifts `t` in `besselFixer`, the products of the values of
`X.besselFn` at `γ t y` and at `t y` form a kernel, which is integrated against `φ y` over a compact
set. The mean of its squared norm over the shifts is at most `∫ ‖φ‖² dν` for a finite measure `ν` of
total mass at most `pairingBoundSq`. In this part the letter `Ω` in the code denotes a subset of
`besselU0`.
-/

section OpenCellBound

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.RealPlace _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Matrix.Norms.L2Operator _root_.ProbabilityTheory _root_.ENNReal _root_.Metric _root_.IdemSemiring _root_.Measure _root_.MeasureTheory.Measure _root_.ComplexConjugate _root_.Fin _root_.Matrix.Fin

/-- The pairs `(h, v)` with `h` in the unitary group `U(κ)` of the positive definite middle part and
`v` in the frame-fixing unipotent subgroup `besselU0` of `G₁`. -/
abbrev New.Shape.FixerFactors (𝔰 : Shape) : Type :=
  U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0

end OpenCellBound
end GRHReadable
end


