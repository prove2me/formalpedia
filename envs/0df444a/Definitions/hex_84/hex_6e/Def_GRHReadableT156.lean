-- Prove2me | Definitions.hex_84.hex_6e.Def_GRHReadableT156
-- name    : GRHReadableT156
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:48:39.949181+00:00
-- url     : https://prove2.me/theorems/846e279c-2a46-5009-ac82-37dd02c2fa68
-- title:
--   Definitions bundle GRHReadableT156 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 98 declarations of that development: 35 definitions, 11 inductive types or structures and 52 theorems. The definitions and types are `GRHReadable.New.HasIntegralBlockRatio`, `GRHReadable.New.IsAnnihilatingRow`, `GRHReadable.New.IsCouplingFamily`, `GRHReadable.New.IsLowestTerm`, `GRHReadable.New.PadicPlace.ofIso`, `GRHReadable.New.Parameters.HasUnitLinearForm`, `GRHReadable.New.Parameters.IsAdmissibleData`, `GRHReadable.New.Parameters.IsLargeScale`, `GRHReadable.New.Parameters.IsPrincipalLevelPrime`, `GRHReadable.New.Patching.BaseLevel.IsCongruent`, `GRHReadable.New.Patching.BaseLevel.IsGalRepTwist`, `GRHReadable.New.Patching.BaseLevel.IsOffLevel`, `GRHReadable.New.Patching.BaseLevel.aevalHecke`, `GRHReadable.New.Patching.BaseLevel.ellIntegralForms`, `GRHReadable.New.Patching.BaseLevel.integralEnd`, `GRHReadable.New.Patching.BaseLevel.lineRep`, `GRHReadable.New.Patching.BaseLevel.localOperators`, `GRHReadable.New.Patching.BaseLevel.placeRep`, `GRHReadable.New.Patching.BaseLevel.reindexResidueGL`, `GRHReadable.New.Patching.BaseLevel.residueRep`, `GRHReadable.New.Patching.Isotypic.galRep`, `GRHReadable.New.Patching.Isotypic.heckeEigenvalues`, `GRHReadable.New.Patching.Isotypic.heckePolyAt`, `GRHReadable.New.Patching.TaylorWilesPlaces.LocalChoice`, `GRHReadable.New.Patching.TaylorWilesPlaces.LocalChoice.diamond`, `GRHReadable.New.Patching.TaylorWilesPlaces.LocalChoice.indDet`, `GRHReadable.New.Patching.TaylorWilesPlaces.LocalChoice.indLine`, `GRHReadable.New.Patching.TaylorWilesPlaces.place`, `GRHReadable.New.Patching.endPreserving`, `GRHReadable.New.Patching.localGroupAlgebra`, `GRHReadable.New.PrimePadicIso.Carries`, `GRHReadable.New.RealPlace.IsTriangularBasis`, `GRHReadable.New.RealPlace.differenceX₀`, `GRHReadable.New.RealPlace.dualProducts`, `GRHReadable.New.RealPlace.imageBasis`, `GRHReadable.New.Rows.IsPointLift`, `GRHReadable.New.Rows.kernelVector`, `GRHReadable.New.Rows.pointFormDatum`, `GRHReadable.New.Rows.pointLift`, `GRHReadable.New.Selmer.TriangleEntry` and 6 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.AutomorphicForms.RealConvolution`, `Lib.Adelic.TraceFormula.Convergence`, `Lib.GaloisRep.Main.AllRanks`, `Lib.GaloisRep.Main.OddRank`, `Lib.GaloisRep.Main.SeedRepresentation`, `Lib.GaloisRep.Main.ThetaLift`, `Lib.GaloisRep.TaylorWiles`, `Lib.Shimura.CongruenceRelation.HeckeNeighbours`, `Lib.Shimura.IntegralModel.TowerExistence`, `Lib.SiegelWeil.RallisInner.Doubling`, `Lib.SiegelWeil.RallisInner.SharpData`, `Lib.SiegelWeil.UnramifiedSeries.RallisSeries`, `Lib.SiegelWeil.UnramifiedSeries.VacuumCoefficients`, `New.Congruences.FirstOrder.TiedTraces`, `New.Congruences.FirstOrder.TrianglePrimes`, `New.Congruences.LocalLoss.Basic`, `New.Derivatives.Sharpness.Couplings`, `New.Derivatives.Sharpness.LeastValuation`, `New.Derivatives.Vacuum.ShortVectors`, `New.OneLift.ComparisonOperator.GluedLattices`, `New.OneLift.FalseLifts.BottomOfTower`, `New.OneLift.TestedForms`, `New.Reduction.Data.Existence`, `New.Reduction.Lattices.TwistedLattice`, `New.Spanning.RemainingTerms.OneRealPlace`.
--
--   **Imports.** It imports the bundles `GRHReadableT126`, `GRHReadableT127`, `GRHReadableT128`, `GRHReadableT129`, `GRHReadableT133`, `GRHReadableT134`, `GRHReadableT138`, `GRHReadableT139`, `GRHReadableT141`, `GRHReadableT142` and `GRHReadableT143` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT166`, `GRHReadableT167`, `GRHReadableT196`, `GRHReadableT197`, `GRHReadableT198` and `GRHReadableT199`; the statement `GRHReadable.New.Patching.BaseLevel.lineRep_mul_eq_self`; the proofs of `GRHReadable.New.Filling.exists_tsum_schurWeight_le`, `GRHReadable.New.Patching.BaseLevel.lineRep_mul_eq_self` and `GRHReadable.New.eventually_exists_data_scales`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_05.hex_9a.Def_GRHReadableT126
import Definitions.hex_ed.hex_62.Def_GRHReadableT127
import Definitions.hex_24.hex_28.Def_GRHReadableT128
import Definitions.hex_ff.hex_5b.Def_GRHReadableT129
import Definitions.hex_81.hex_33.Def_GRHReadableT133
import Definitions.hex_f2.hex_4c.Def_GRHReadableT134
import Definitions.hex_7c.hex_c3.Def_GRHReadableT138
import Definitions.hex_b7.hex_0a.Def_GRHReadableT139
import Definitions.hex_fa.hex_7c.Def_GRHReadableT141
import Definitions.hex_93.hex_4d.Def_GRHReadableT142
import Definitions.hex_f3.hex_80.Def_GRHReadableT143

section
-- module Solutions.GRHReadable.Lib.Adelic.AutomorphicForms.RealConvolution
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Fock.instInvertibleMatrixComplexComplexLinearPart _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.fockMatrixCoeff _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.Fock.unitary_smul_eq_mulVec _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.relIndex_ne_zero_of_isLevel _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Convolution over real points, cusp kernels, the Petersson product and Poincaré series

Let G = G_∞ × G_f be the adelic unitary group, and let R(α)F(g) = ∫ α(x) F(gx) dx over G_∞ be right
convolution over the real points (`New.realConv`). For integrable α, R(α) preserves bounded
automorphic functions, and convolving with an idempotent kernel e produces forms of type e. The
product of discrete series kernels over the infinite places is a cusp kernel under a gap condition.
For the Petersson product, right translation is unitary, and a cusp kernel e projects every real
translate of a form of type e to a multiple of it. A bounded Poincaré series, projected term by
term, is a form.

## Main definitions and results

* `New.continuous_realConv`, `New.Space.isAutomorphic_realConv`: for integrable α, R(α)F is
  continuous when F is bounded, measurable and has an open level, and it is automorphic and bounded
  when F is also invariant under the rational points.
* `New.Space.exists_form_eq_realConv`: convolving with an idempotent kernel gives a form of type e.
* `New.IsCuspKernel`: minimal idempotents e on G_∞ with a moment of order B + 1 and decay of order
  B, and with α ∗ e = e for some continuous compactly supported α.
* `New.isCuspKernel_typeKernel`: the product kernel `New.typeKernel` over the infinite places is
  such a kernel when the parameters satisfy a gap condition.
* `New.Space.IsForm.realConv_translate`, `New.Space.IsForm.petersson_real_translate`: `e` projects
  each real translate of a form to a multiple of the form.
* `New.Space.exists_form_eq_tsum_of_fixesLeft`: if an absolutely bounded sum of measurable functions
  is left invariant under `V.Γ` and has level `K`, projecting each term by R(e) gives a form of type
  `e`; `New.Space.exists_form_eq_tsum` is the case of a sum over `V.Γ` of translates of one
  function. `New.levelSpace (V.formRep e) K` is the space of forms of type `e` fixed by the open
  subgroup `K` of the finite points.

Notions from other files:
* `New.Space.IsAutomorphic`: continuous, left invariant under the rational points `V.Γ`, and right
  invariant under some open subgroup of G_f.
* `New.HCParam.dsKernel`: for a parameter l = 2λ, the function e_λ on U(diag s), the formal degree
  times the conjugate of the discrete series coefficient c_λ (`New.HCParam.dsCoeff`).
* `New.IsIdempotentKernel` (part of `New.IsCuspKernel`): e is continuous and integrable, e(g⁻¹) is
  the conjugate of e(g), e(1) ≠ 0, and ∫ e(z)e(x⁻¹z⁻¹y) dz = e(x⁻¹)e(y)/e(1).
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.Space.quotMeasure`: the measure on `G` that computes integrals over `Γ \ G`.

## Relation to the literature

Known result: convolution over real points, cusp kernels, the Petersson product and Poincaré series
projected to forms, from the theory of cusp forms. For sources see
`Lib.Adelic.AutomorphicForms.Cuspidality`.
-/

/-! ## Convolution over the real points; cusp kernels -/

/-!
## The Petersson product under translation and convolution

The product `New.Space.petersson F F'` is the integral of `conj F * F'` over `Γ \ G`. A form of type
`e` (`New.Space.IsForm`) is a bounded automorphic function fixed by `realConv e` when `e` is
integrable.

In `New.Space.IsForm.realConv_translate`, `New.Space.IsForm.petersson_real_translate` and
`New.Space.IsForm.petersson_realConv_realConv`, `e` is taken to be a cusp kernel
(`New.IsCuspKernel`), though of its properties only those of an idempotent kernel are used.
-/

section Petersson

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ComplexConjugate _root_.InnerProductSpace

namespace New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {e : GInf E s → ℂ} {F F' : G E s → ℂ} {B : ℕ}

/-! ### Translation -/

/-! ### Forms of type `e` -/

/-- Right convolution with an idempotent kernel `e` is self-adjoint for the Petersson product on
bounded automorphic functions, because `e y⁻¹ = conj (e y)`. -/
theorem petersson_realConv_comm (he : IsIdempotentKernel e) (hF_aut : V.IsAutomorphic F)
    (hF_bdd : IsBoundedMeasurable F) (hF'_aut : V.IsAutomorphic F')
    (hF'_bdd : IsBoundedMeasurable F') :
    V.petersson F (realConv e F') = V.petersson (realConv e F) F' := by
  -- Move the translation by `y` across the product, use `e y⁻¹ = conj (e y)`, and invert the
  -- variable.
  calc
    _ = ∫ y : GInf E s, e y * V.petersson F fun g : G E s ↦ F' (g * (y, 1)) :=
      petersson_realConv_right hF'_bdd he.integrable hF_bdd
    _ = ∫ y : GInf E s, e y * V.petersson (fun g : G E s ↦ F (g * (y⁻¹, 1))) F' := by
      simp [hF_aut.petersson_comp_mul_right hF'_aut]
    _ = conj (∫ y : GInf E s, e y⁻¹ * V.petersson F' fun g : G E s ↦ F (g * (y⁻¹, 1))) := by
      simp [he.apply_inv, ← integral_conj]
    _ = conj (∫ y : GInf E s, e y * V.petersson F' fun g : G E s ↦ F (g * (y, 1))) := by
      rw [integral_inv_eq_self (fun y ↦ e y * V.petersson F' fun g ↦ F (g * (y, 1))) volume]
    _ = V.petersson (realConv e F) F' := by
      rw [← petersson_realConv_right hF_bdd he.integrable hF'_bdd, conj_petersson]

/-- Let `e` be an idempotent kernel, `F` a form of type `e` and `T` a bounded automorphic function.
Replacing `T` by its right convolution `realConv e T` does not change the Petersson product of `F`
and `T`: convolution by `e` is self-adjoint and fixes `F`. -/
theorem IsForm.petersson_realConv (he : IsIdempotentKernel e) (hF : V.IsForm e F) {T : G E s → ℂ}
    (hT_aut : V.IsAutomorphic T) (hT_bdd : IsBoundedMeasurable T) :
    V.petersson F (realConv e T) = V.petersson F T := by
  rw [petersson_realConv_comm he hF.toIsAutomorphic hF.isBoundedMeasurable hT_aut hT_bdd,
    hF.realConv_eq he.integrable]

/-- For a cusp kernel `e`, forms `F`, `F'` of type `e` and a real point `x`, the Petersson product
of `F` with the translate `F' (· * (x, 1))` is `conj (e x) / e 1` times the product of `F` and
`F'`. -/
theorem IsForm.petersson_real_translate (he : IsCuspKernel B e) (h : V.IsForm e F)
    (h' : V.IsForm e F') (x : GInf E s) :
    V.petersson F (fun g : G E s ↦ F' (g * (x, 1))) = conj (e x) / e 1 * V.petersson F F' := by
  have rank_one : realConv e (fun g : G E s ↦ F' (g * (x, 1))) =
      fun g : G E s ↦ conj (e x) / e 1 * F' g :=
    funext (h'.realConv_translate he x)
  -- Convolve the translate of `F'` with `e`, which does not change its product with `F`, and apply
  -- the rank one formula.
  rw [← h.petersson_realConv he.toIsIdempotentKernel (h'.toIsAutomorphic.comp_mul_right (x, 1))
    (h'.isBoundedMeasurable.comp (measurable_mul_const (x, 1))), rank_one]
  simp [petersson, mul_left_comm, ← integral_const_mul]

end New.Space

end Petersson

/-! ## Poincaré series projected to forms -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.Convergence
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Convergence of the geometric side

Let `k` be a function on the real points that decays against a high power of the norm, and let `φ`
be a test function on the finite points. The sums of `(k ⊗ φ)(x⁻¹ γ x)` over rational points `γ`
converge absolutely, with a bound by a power of the height of `x`. High in a cusp, short lattice
vectors span an isotropic subspace `A`, and the bound improves: for the `γ` that move `A`, the
points `x⁻¹ γ x` are large at infinity, and, if `k` is a cusp kernel, the terms of the `γ` that keep
`A` cancel along the unipotent radical. So the sum over the `γ` whose characteristic polynomial lies
in a given set is bounded uniformly in `x` and in the set, and the sum over the `γ` with irreducible
polynomial is bounded absolutely. These are known arguments for convergence in a simple trace
formula (cf. Flicker and Kazhdan).

Notions from other files:
* `New.Space E n s`: a hermitian form `J` over `E` with an adelic point. `G E s` is the unitary
  group `GInf E s × Gf E n`, and `V.ratEmbed` embeds the rational unitary group `U V.J` in it.
* `New.Space.height`: `V.height x` is the inverse of the first minimum, cut off at `1`, of the space
  `V.move x` whose point is moved by `x`.
* `New.IsCuspKernel B k`: `k` is a minimal idempotent kernel on the real points with decay of order
  `B`, an integrable moment and a compactly supported function that reproduces it.

## Main definitions and results

* `New.Space.exists_tsum_enorm_kernelTerm_le_height`: the bound by a power of the height.
* `New.Space.exists_norm_tsum_polyTerm_le`: the uniform bound for a set of polynomials.
* `New.Space.exists_tsum_enorm_irreducibleTerm_le`: the absolute bound for irreducible polynomials.
-/

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.Matrix.Norms.L2Operator

noncomputable section

namespace New

namespace Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
  {s : n → ℤˣ} (V : Space E n s)

/-- The value of `k ⊗ φ` at `x⁻¹ γ x` if the characteristic polynomial of `γ` lies in `S`, and
`0` otherwise. -/
abbrev polyTerm (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (S : Set E[X]) (γ : U V.J) (x : G E s) : ℂ :=
  V.kernelTerm k φ (fun γ : U V.J ↦ S.indicator 1 ((γ : GL n E) : Matrix n n E).charpoly) x γ x

section

omit [Nonempty n]

/-- The part of the kernel of `k ⊗ φ` at `g, x` that comes from the rational points in `Z`. -/
def partialKernel (k : GInf E s → ℂ) (φ : Gf E n → ℂ) (Z : Set (U V.J)) (g x : G E s) : ℂ :=
  ∑' γ : U V.J, V.kernelTerm k φ (Z.indicator 1) g γ x

/-- The matrices `A.isotropicCols` and `A.perpCols` of a cusp frame `A` of size `δ` for `V.move x`
(their columns are lattice vectors whose length bounds have product at most `δ`) span an isotropic
subspace and its orthogonal for the hermitian form `V.J`, which is the condition
`New.IsIsotropicFrame`. -/
lemma CuspFrame.isIsotropicFrame {V : Space E n s} {x : G E s} {δ : ℝ}
    (A : (V.move x).CuspFrame δ) : IsIsotropicFrame V.J A.isotropicCols A.perpCols :=
  ⟨V.isHermitian_J, V.isUnit_J, A.isotropic, A.orthogonal, A.spans⟩

end

end Space

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.CongruenceRelation.HeckeNeighbours
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.IsGroupBaseChange end GRHReadable.New.IsGroupBaseChange
namespace GRHReadable.New.Pic end GRHReadable.New.Pic
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
namespace GRHReadable.New.ThetaObject end GRHReadable.New.ThetaObject
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke elements on adelic torsion and reductions of Frobenius twists of Hecke neighbours

Fix a split place `w` of the CM field `E` and a subspace `C` of `(𝓞 / w)ⁿ`, and let `q` be the order
of the residue field. This file describes how the Hecke element `New.Variety.invHeckeIsogeny w C`
acts on the torsion module `New.AdelicTorsion E n`, which is `(𝔸_f / Ô)ⁿ`. These computations are
combined with Frobenius-twisted reductions of linear maps to prove
`New.Variety.UniversalFamily.exists_ne_bot_factorsThrough_sup`. This result is the geometric step
behind the congruence relation at `w`.

## Main definitions and results

* `New.Variety.exists_residue_torsion_emb`: the `w`-torsion is `(𝓞 / w)ⁿ`, compatibly with integral
  matrices.
* `New.Variety.frobeniusTwist`: the absolute Frobenius of a `k`-scheme, as a map between its two
  structures over `V`.
* `New.Variety.IsTwistedReduction`: a map between reductions is the reduction of a map `ψ` twisted
  by a Frobenius.
* `New.Variety.IsTwistedReduction.exists_comp_eq_smul`: a multiple of one twisted reduction factors
  through another.

Notions from other files:
* `New.Variety.invHeckeIsogeny`: For a subspace U of k_wⁿ of dimension r, the product of a central
  factor, the conjugate of N(ϖ_w)^(−r) with N the norm from E to ℚ(√−d₀), and a unitary local
  factor, which is (`New.basicCosetRep` U)⁻¹ at w and 1 away from w and w̄.
* `New.basicCosetRep`: For a subspace U of k_wⁿ of dimension r, a matrix in the double coset of
  diag(ϖ 1_r, 1) in GL_n(E_w) whose reduction modulo w has kernel U.
* `New.Variety.SplitFinPlace`: The finite places w of E with w̄ ≠ w, that is, those split over the
  maximal real subfield.
* `New.Variety.IsSafe`: The place u of ℚ(√−d₀) below w contains some (1 + √−d₀)/2 − b coprime to its
  conjugate (so u is split), and the level 𝔑 lies neither in w nor in a place above ū.

## Relation to the literature

Known result: Pointwise step of the Eichler–Shimura congruence relation for GU(1,n−1) at a split
place. Only the geometric step is treated here, and it uses no ordinary locus. At each geometric
point of the special fibre, the Frobenius-twisted Hecke neighbour of a subspace depends only on its
sum with one fixed non-zero subspace. Source: Wedhorn, Congruence relations on some Shimura
varieties, J. reine angew. Math. 524 (2000) 43–71; the method follows Katz–Mazur 1985 ch. 13 and
Harris–Taylor 2001 III.4.
-/

/-! ## The w-torsion and the action of Hecke elements on adelic torsion -/

/-!
## Reductions of Frobenius twists of Hecke neighbours

Take a point of level one over a valuation subring of ℂ. Let w be the split place below its
reduction to an algebraically closed residue field, good for `D` and safe. The point has one Hecke
neighbour for each subspace A of k_wⁿ. Reduce it to that field and twist by the Frobenius of
exponent q ^ (n - dim A). Under a further condition on `D.β`, for some nonzero subspace W, the
result depends only on A + W.
-/

section CongruenceStep

open _root_.Module _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.FiniteField _root_.NumberField _root_.CategoryTheory.Over _root_.GRHReadable.New _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.GRHReadable.New.Pic _root_.GRHReadable.New.QuadField _root_.GRHReadable.New.IsGroupBaseChange _root_.CategoryTheory.Category _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.AlgebraicGeometry

namespace New.Variety

/-! ### Counting fibres, torsion bounds and Frobenius on residue fields -/

variable {E k : Type} [Field E] [CMBase E] [Field k] {D : PEL E}

variable {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}

/-- Let `X` be a theta family of the PEL datum `D` of the CM field `E`, and `k` an algebraically
closed field. Let `g`, `g'` be twisted reductions of `ψ`, `ψ'` (`hg`, `hg'`), with `D.β - b` in the
kernel of `𝓞 E → k` and coprime to its conjugate (`hb`, `h_cop`), and `c`, `c'` injective families
of torsion vectors killed by that kernel. If `υ` moves the torsion of the kernel of `ψ` into `c`,
`ψ'` kills `c'`, `(D.β - b) ^ n • υ` kills the kernel of the isogeny `g`, and `c`, `c'` have equal
numbers of sections through each `k`-point (weights `l ^ f`, `l ^ f'`), then `υ • g'` factors
through `g`. -/
lemma IsTwistedReduction.exists_comp_eq_smul [IsAlgClosed k] {V : ValuationSubring ℂ}
    {π : V →+* k} {l f f' : ℕ} [Fact l.Prime] [CharP k l]
    {y y₁ y₂ : ThetaObject X (Spec (CommRingCat.of V))}
    {x₀ x₁ x₂ : ThetaObject X (Spec (CommRingCat.of k))} {hx₀ : x₀.IsPullbackAlong (specMap π) y}
    {hx₁ : x₁.IsPullbackAlong (specMap ((iterateFrobenius k l f).comp π)) y₁}
    {hx₂ : x₂.IsPullbackAlong (specMap ((iterateFrobenius k l f').comp π)) y₂}
    {ψ : y.groupScheme ⟶ y₁.groupScheme} {ψ' : y.groupScheme ⟶ y₂.groupScheme}
    {g : x₀.groupScheme ⟶ x₁.groupScheme} {g' : x₀.groupScheme ⟶ x₂.groupScheme}
    [IsIsogeny ψ] [IsIsogeny ψ'] [IsIsogeny g] (hg : IsTwistedReduction hx₀ hx₁ ψ g)
    (hg' : IsTwistedReduction hx₀ hx₂ ψ' g') (e : y.FullLevelStructure) {b : ℤ}
    (hb : D.β - b ∈ RingHom.ker x₀.baseHom) (h_cop : IsCoprime (D.β - b) (star D.β - b))
    {ι ι' : Type} {c : ι → AdelicTorsion E D.Index} {c' : ι' → AdelicTorsion E D.Index}
    (hc_inj : Function.Injective c) (hc'_inj : Function.Injective c')
    (hc_mem : ∀ i : ι, c i ∈
      Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (RingHom.ker x₀.baseHom))
    (hc'_mem : ∀ i : ι', c' i ∈
      Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (RingHom.ker x₀.baseHom))
    {υ : 𝓞 E} {n : ℕ}
    (h_into : ∀ s : AdelicTorsion E D.Index, e.torsionPoint s ≫ ψ = 0 → υ • s ∈ Set.range c)
    (h_kills : ∀ i : ι', e.torsionPoint (c' i) ≫ ψ' = 0)
    (h_killed : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme), u ≫ g = 0 → (D.β - b) ^ n • υ • u = 0)
    (h_count : ∀ a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme,
      l ^ f * sectionCount e c a = l ^ f' * sectionCount e c' a) :
    ∃ ν : x₁.groupScheme ⟶ x₂.groupScheme, IsAdditive ν ∧ g ≫ ν = υ • g' := by
  have hg'_lin : IsLinear g' := hg'.isLinear
  refine exists_isAdditive_comp_eq_of_isIsogeny g (υ • g') ?_
  intro B inst_ring inst_local inst_alg inst_finite inst_noetherian u hu
  set a : (Over.map (specMap π)).obj (specOver k B) ⟶ y.groupScheme :=
    υ • hx₀.isGroupBaseChange.pointEquiv u with ha
  have ha_killed : (D.β - b) ^ n • a = 0 := by
    simpa [ha] using congrArg hx₀.isGroupBaseChange.pointEquiv (h_killed B u hu)
  obtain ⟨res, -⟩ : ∃ res : B →ₐ[k] k, ⊥ ≤ RingHom.ker res :=
    nullstellensatz_exists_le_ker bot_ne_top
  -- For each family, a power of `θ` is a local equation at `a` for its sections; the exponent is
  -- the number of them through the closed point `a₀` of `a`.
  obtain ⟨θ, -, hθ⟩ : ∃ θ : B, res θ = 0 ∧ ∀ ⦃J : Type⦄ (c : J → AdelicTorsion E D.Index),
      Function.Injective c →
      (∀ i : J, c i ∈ Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index)
        (RingHom.ker x₀.baseHom)) →
      IsLocalEquation e c a
        (θ ^ sectionCount e c ((Over.map (specMap π)).map (specOver.map res) ≫ a)) :=
    exists_isLocalEquation_pow_sectionCount e hx₀ hb h_cop n a ha_killed res
  let a₀ : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme :=
    (Over.map (specMap π)).map (specOver.map res) ≫ a
  -- Vanishing along the Frobenius of `B` is vanishing after the twist.
  have hl : (l : B) = 0 := natCast_eq_zero_of_over_charP (B := .of B) (specOver k B).hom
  have h_along (r : ℕ) {A : Over (Spec (CommRingCat.of V))} [AddObj A]
      (p : (Over.map (specMap π)).obj (specOver k B) ⟶ A) :
      VanishesAlong p (frobPow hl r) ↔ (frobeniusTwist π l r).app (specOver k B) ≫ p = 0 :=
    vanishesAlong_iff _ (comp_absFrobenius r (.mk _) (𝟙 _))
  -- The equation for `c` vanishes after Frobenius, since `g` kills `u`; by `h_count` so does the
  -- equation for `c'`, and then `ψ'` kills `a` after Frobenius.
  have h_frob_zero :
      (frobeniusTwist π l f).app (specOver k B) ≫ hx₀.isGroupBaseChange.pointEquiv u ≫ ψ = 0 := by
    simp [← hg.pointEquiv_comp, hu]
  have h_pow : (θ ^ sectionCount e c a₀) ^ l ^ f = 0 :=
    (hθ c hc_inj hc_mem).map_eq_zero ψ rfl h_into
      ((h_along f (hx₀.isGroupBaseChange.pointEquiv u ≫ ψ)).2 h_frob_zero)
  have h_pow' : (θ ^ sectionCount e c' a₀) ^ l ^ f' = 0 := by
    rwa [← pow_mul, mul_comm, ← h_count, mul_comm, pow_mul]
  have h_frob : (frobeniusTwist π l f').app (specOver k B) ≫ a ≫ ψ' = 0 :=
    (h_along f' _).1 ((hθ c' hc'_inj hc'_mem).vanishesAlong ψ' h_kills h_pow')
  simpa [ha, ← hg'.pointEquiv_comp, ← map_smul, ← ModuleObj.comp_smul] using h_frob

/-- The kernel and rigidity steps of `New.Variety.UniversalFamily.exists_ne_bot_factorsThrough_sup`.
Here `X` is a theta family of the PEL datum `D` of the CM field `E`, `k` is a field,
`ψ B : y ⟶ y' B` are linear isogenies respecting the level points, `g B` their twisted reductions,
isogenies with multiplier `l ^ M` onto rigid `x B`, and `σ` embeds `k_wⁿ` onto the torsion killed by
the kernel of `x₀.baseHom`, which holds `D.β - b` (`hb`, `h_cop`). Suppose `ψ B` kills the section
of `σ v` exactly when `v ∈ B`, `l ^ M` kills the torsion classes whose sections `ψ B` kills, those
among them killed by a power of `D.β - b` lie in the range of `σ`, `x₀` is rigid, and each `x B` has
the map `𝓞 E → k` of `x₀`. If `A`, `A'` have equal weighted section counts, then `x A' = x A`, and
some `j` with `g A' ≫ j = g A` respects the maps to the family. -/
lemma exists_comp_eq_and_eq_of_sectionCount_eq [IsAlgClosed k] {d₀ : ℕ}
    [HasQuadSubfield d₀ E] (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀))
    {w : SplitFinPlace E} {V : ValuationSubring ℂ} {π : V →+* k} {l : ℕ} [Fact l.Prime] [CharP k l]
    {y : ThetaObject X (Spec (CommRingCat.of V))} (e : y.FullLevelStructure)
    {x₀ : ThetaObject X (Spec (CommRingCat.of k))} {hx₀ : x₀.IsPullbackAlong (specMap π) y}
    (h_rigid₀ : x₀.HasSpanningCoords) {b : ℤ} (hb : D.β - b ∈ RingHom.ker x₀.baseHom)
    (h_cop : IsCoprime (D.β - b) (star D.β - b))
    {σ : (D.Index → ResField w.val) →ₗ[𝓞 E] AdelicTorsion E D.Index}
    (hσ_inj : Function.Injective σ)
    (hσ_range : σ.range =
      Submodule.torsionBySet (𝓞 E) (AdelicTorsion E D.Index) (RingHom.ker x₀.baseHom))
    {m : Submodule (ResField w.val) (D.Index → ResField w.val) → ℕ} {M : ℕ}
    {y' : Submodule (ResField w.val) (D.Index → ResField w.val) →
      ThetaObject X (Spec (CommRingCat.of V))}
    (e' : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), (y' B).FullLevelStructure)
    {ψ : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      y.groupScheme ⟶ (y' B).groupScheme}
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsIsogeny (ψ B)]
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsLinear (ψ B)]
    (h_level : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), ∀ s ∈ D.levelTorsion,
      e.torsionPoint s ≫ ψ B = (e' B).torsionPoint s)
    (h_tor_killed : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (s : AdelicTorsion E D.Index), e.torsionPoint s ≫ ψ B = 0 → l ^ M • s = 0)
    (h_place : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (s : AdelicTorsion E D.Index) (N : ℕ),
      (D.β - b) ^ N • s = 0 → e.torsionPoint s ≫ ψ B = 0 → s ∈ σ.range)
    (h_ker_res : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (v : D.Index → ResField w.val),
      e.torsionPoint (σ v) ≫ ψ B = 0 ↔ v ∈ B)
    {x : Submodule (ResField w.val) (D.Index → ResField w.val) →
      ThetaObject X (Spec (CommRingCat.of k))}
    {hx : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      (x B).IsPullbackAlong (specMap ((iterateFrobenius k l (m B)).comp π)) (y' B)}
    {g : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      x₀.groupScheme ⟶ (x B).groupScheme}
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsIsogeny (g B)]
    [∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), IsLinear (g B)]
    (hg : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      IsTwistedReduction hx₀ (hx B) (ψ B) (g B))
    (hg_cls : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      pull (g B).left (x B).lineBundle.picClass = l ^ M • x₀.lineBundle.picClass)
    (h_rigid : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val), (x B).HasSpanningCoords)
    (h_baseHom : ∀ B : Submodule (ResField w.val) (D.Index → ResField w.val),
      (x B).baseHom = x₀.baseHom)
    {A A' : Submodule (ResField w.val) (D.Index → ResField w.val)}
    (h_count : ∀ a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme,
      l ^ m A * sectionCount e (fun v : A ↦ σ v) a =
        l ^ m A' * sectionCount e (fun v : A' ↦ σ v) a) :
    ∃ j : (x A').groupScheme ⟶ (x A).groupScheme,
      g A' ≫ j = g A ∧ x A' = x A ∧ j.left ≫ (x A).toFamily.left = (x A').toFamily.left := by
  -- `l ^ M` kills the torsion sections in the kernel of `ψ C`, hence the kernel of `g C`.
  have h_killed (C : Submodule (ResField w.val) (D.Index → ResField w.val)) (B : Type)
      [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme) (hu : u ≫ g C = 0) :
      u ≫ (l ^ M • 𝟙 x₀.groupScheme) = 0 :=
    (hg C).comp_nsmul_id_eq_zero h_rigid₀ (hg_cls C)
      (comp_nsmul_id_eq_zero_of_torsionPoint e (ψ C) (h_tor_killed C)) B u hu
  have h_conj_killed (C : Submodule (ResField w.val) (D.Index → ResField w.val)) (B : Type)
      [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : specOver k B ⟶ x₀.groupScheme) (hu : u ≫ g C = 0) :
      (D.β - b) ^ M • (star D.β - b) ^ M • u = 0 := by
    have h_nsmul : l ^ M • u = 0 := by simpa [comp_nsmul] using h_killed C B u hu
    exact pow_smul_conj_pow_smul_eq_zero hβ hb h_nsmul
  -- `(star D.β - b) ^ M` maps the torsion sections of the kernel of `ψ C` into `σ C`; so
  -- `(star D.β - b) ^ M • g C'` factors through `g C` when the counts agree.
  have h_factor (C C' : Submodule (ResField w.val) (D.Index → ResField w.val))
      (h_count_eq : ∀ a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme,
        l ^ m C * sectionCount e (fun v : C ↦ σ v) a =
          l ^ m C' * sectionCount e (fun v : C' ↦ σ v) a) :
      ∃ ν : (x C).groupScheme ⟶ (x C').groupScheme,
        IsAdditive ν ∧ g C ≫ ν = (star D.β - b) ^ M • g C' :=
    (hg C).exists_comp_eq_smul (hg C') e hb h_cop
      (c := fun v : C ↦ σ v) (c' := fun v : C' ↦ σ v) hσ_inj.injOn.injective
      hσ_inj.injOn.injective (fun v ↦ hσ_range.le ⟨v, rfl⟩) (fun v ↦ hσ_range.le ⟨v, rfl⟩)
      (exists_apply_eq_conj_pow_smul_of_comp_eq_zero hβ hb (h_place C) (h_tor_killed C)
        (h_ker_res C))
      (fun v ↦ (h_ker_res C' v).2 v.property) (h_conj_killed C) h_count_eq
  obtain ⟨ν, -, hν⟩ := h_factor A A' h_count
  obtain ⟨ν', hν'_add, hν'⟩ := h_factor A' A fun a ↦ (h_count a).symm
  -- By rigidity, the two factorizations make the objects `x A'` and `x A` equal.
  exact (hg A).eq_of_conj_pow_smul_factors (hg A') e (e' A) (e' A') (h_level A) (h_level A')
    (h_rigid A) (h_rigid A') (hg_cls A) (hg_cls A') (h_killed A')
    ((h_baseHom A').trans (h_baseHom A).symm) h_cop hν hν'

end New.Variety

/-- The pointwise step of the congruence relation at the split place `w` below `π`, good for `D` and
safe, of norm `q`, where `π : V → k` is onto an algebraically closed field of characteristic `l`.
Here `E` contains the imaginary quadratic field ℚ(√−d₀), and `D.β` is its integer
`betaK d₀ = (1 + √−d₀)/2`. Let `x₀` reduce the object under the level-one point `s` with moduli
point `z`, and let `α A` be the Hecke neighbour of `z` given by `A ≤ k_wⁿ`, with
`l ^ m A = q ^ (n - dim A)` with `n = D.rank`. Then for some `W ≠ ⊥`, the reduction of `α A` twisted
by `t ↦ t ^ l ^ m A` depends only on `A ⊔ W`. -/
lemma New.Variety.UniversalFamily.exists_ne_bot_factorsThrough_sup {E k : Type} {d d₀ : ℕ} [Field E]
  [CMBase E]
    {D : PEL E} {R : Subalgebra (𝓞 E) E} [HasQuadSubfield d₀ E] (U : UniversalFamily D R)
    (hβ : D.β = algebraMap (𝓞 (QuadField d₀)) (𝓞 E) (betaK d₀))
    -- a point of level one over a valuation subring of `ℂ`
    {V : ValuationSubring ℂ} {z : ModuliPoint E D.Index d}
    {s : Spec (CommRingCat.of V) ⟶ (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin d)).left}
    (h_point : U.family.IsPointOf 1 z s)
    -- the reduction `x₀` of the object under `s` to an algebraically closed field
    {w : SplitFinPlace E} [Field k] [IsAlgClosed k] {π : V →+* k} (hπ : Function.Surjective π)
    {x₀ : ThetaObject U.family (Spec (CommRingCat.of k))}
    (hx₀ : x₀.IsPullbackAlong (specMap π)
      (s ≫ (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin d)).hom))
    -- the place lies below the reduction map, and is good and safe
    (h_ker : w.val.asIdeal = RingHom.ker x₀.baseHom) (h_good : D.IsGoodAt w.val.asIdeal)
    (h_safe : IsSafe D.level w.val)
    -- for each subspace, a Frobenius exponent and the point of the Hecke neighbour
    {l : ℕ} [Fact l.Prime] [CharP k l]
    {m : Submodule (ResField w.val) (D.Index → ResField w.val) → ℕ}
    {α : Submodule (ResField w.val) (D.Index → ResField w.val) →
      (Spec (CommRingCat.of V) ⟶ (U.family.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin d)).left)}
    (h_exp : ∀ A : Submodule (ResField w.val) (D.Index → ResField w.val),
      l ^ m A = w.val.q ^ (D.rank - finrank (ResField w.val) A))
    (h_nbr : ∀ A : Submodule (ResField w.val) (D.Index → ResField w.val),
      U.family.IsPointOf 1 (z.act ⟨invHeckeIsogeny w A, invHeckeIsogeny_mem_GUPlus w A⟩) (α A)) :
    ∃ W : Submodule (ResField w.val) (D.Index → ResField w.val), W ≠ ⊥ ∧
      Function.FactorsThrough
        (fun A : Submodule (ResField w.val) (D.Index → ResField w.val) ↦
          specMap ((iterateFrobenius k l (m A)).comp π) ≫ α A)
        (fun A : Submodule (ResField w.val) (D.Index → ResField w.val) ↦ A ⊔ W) := by
  classical
  -- Let `y` and `y' B` be the objects over `V` behind the points `s` and `α B`; `x₀` and `x B` are
  -- their reductions to `k`, the latter twisted by Frobenius. The isogeny `ψ B` from `y` to `y' B`
  -- reduces to an isogeny `g B` from `x₀` to `x B`. Its kernel depends only on the reduction of the
  -- sections in `B`, which does not change when a vector `t` whose section reduces to zero is
  -- added; then rigidity identifies the targets.
  obtain @⟨y, V_torus, inst_torus, Y_period, e, rfl⟩ := h_point
  choose y' V_tori inst_tori Y_periods e' hα_eq using fun A ↦
    (ThetaFamily.isPointOf_iff ..).mp (h_nbr A)
  -- `ψ A` has multiplier `q ^ dim A` and acts on torsion by `(invHeckeIsogeny w A)⁻¹`.
  choose hψ_ρ ψ hψ_isog hψ_lin hψ_cls hψ_ev hψ_π using fun A ↦
    e.exists_isogeny 1 (by simp [ratConj, ModuliPoint.act]) (e' A) (by simp [ModuliPoint.act])
      (invHeckeIsogeny_mem_GUPlus w A).2 isScalarFrame_invHeckeIsogeny
  -- Goodness gives an integer `b` with `D.β - b ∈ w` coprime to its conjugate.
  obtain ⟨b, hb, h_cop⟩ := h_good.exists_coprime
  -- `σ` identifies `k_wⁿ` with the `w`-torsion of `(𝔸_f / Ô)ⁿ`; an integral matrix kills `σ v`
  -- exactly when its reduction modulo `w` kills `v` (`hσ_ker`).
  choose σ hσ_inj hσ_range rep hσ_rep hσ_ker using exists_residue_torsion_emb (n := D.Index) w.val
  -- `ψ C` respects level points, `q ^ dim C` kills the torsion of its kernel, and the part of that
  -- torsion killed by a power of `D.β - b` is `w`-torsion.
  choose h_level h_q_kills h_place using fun C ↦
    torsionPoint_comp_of_heckeIsogeny (hψ_ev C) hβ h_safe h_cop hb
  rw [← hσ_range] at h_place
  simp_rw [h_ker, pointOf_hom] at h_good hb hσ_range hx₀
  -- A nonzero `w`-torsion section `σ t` reduces to zero.
  obtain ⟨_, ⟨t, rfl⟩, ht_ne, ht_red⟩ : ∃ s ∈ σ.range, s ≠ 0 ∧
      toUnit (map (specMap π) (specOver k k)) ≫ e.fullStructure.torsionPoint s = 0 := by
    rw [hσ_range]
    obtain ⟨-, h_exists_zero, -⟩ := exists_param_pow_card_eq_zero h_good e.fullStructure hx₀
    exact h_exists_zero
  -- The reduced isogenies `g B` all have multiplier `l ^ m ⊥ = q ^ n`: a factor `q ^ dim B` from
  -- `ψ B` and `l ^ m B = q ^ (n - dim B)` from Frobenius.
  have h_split (B : Submodule (ResField w.val) (D.Index → ResField w.val)) :
      l ^ m B * w.val.q ^ finrank (ResField w.val) B = l ^ m ⊥ := by
    simpa [h_exp] using pow_sub_mul_pow _ B.finrank_le
  choose x hx g hg hg_cls hg_isog using fun B ↦
    exists_isTwistedReduction_isIsogeny hπ hx₀ (ψ B) (hψ_cls B) (h_split B)
  have hg_lin (B : Submodule (ResField w.val) (D.Index → ResField w.val)) : IsLinear (g B) :=
    (hg B).isLinear
  -- The torsion sections in the kernel of `ψ C`: the `w`-part is `C`, and `l ^ m ⊥` kills them all.
  have h_ker_res (C : Submodule (ResField w.val) (D.Index → ResField w.val))
      (v : D.Index → ResField w.val) : e.fullStructure.torsionPoint (σ v) ≫ ψ C = 0 ↔ v ∈ C :=
    torsionPoint_comp_eq_zero_iff_mem (hψ_ev C) h_safe hσ_rep hσ_ker v
  have h_tor_killed (C : Submodule (ResField w.val) (D.Index → ResField w.val))
      (s : AdelicTorsion E D.Index)
      (hs : e.fullStructure.torsionPoint s ≫ ψ C = 0) : l ^ m ⊥ • s = 0 := by
    rw [← h_split C, mul_smul, h_q_kills C s hs, smul_zero]
  -- The line `W` is spanned by `t`; adding it does not change the weighted counts of sections.
  refine ⟨ResField w.val ∙ t, by simpa using ne_zero_of_map ht_ne, fun A' A h_sup ↦ ?_⟩
  have h_count (a : (Over.map (specMap π)).obj (specOver k k) ⟶ y.groupScheme) :
      l ^ m A * sectionCount e.fullStructure (fun v : A ↦ σ v) a =
        l ^ m A' * sectionCount e.fullStructure (fun v : A' ↦ σ v) a :=
    pow_mul_sectionCount_eq_of_sup_span_eq e.fullStructure σ ht_red h_split h_sup a
  -- The twist by `l ^ m B`, a power of `q`, does not change the map `𝓞 E → k`.
  have h_baseHom (B : Submodule (ResField w.val) (D.Index → ResField w.val)) :
      (x B).baseHom = x₀.baseHom := by
    rw [(hx B).baseHom_eq_comp, hψ_ρ, RingHom.comp_assoc, ← hx₀.baseHom_eq_comp,
      iterateFrobenius_comp_eq_of_ker_eq h_ker (h_exp B)]
  -- By rigidity the objects `x A'` and `x A` are equal, and some `j` with `g A' ≫ j = g A`
  -- respects the maps to the family.
  obtain ⟨j, hj, h_base, h_proj⟩ :=
    exists_comp_eq_and_eq_of_sectionCount_eq hβ e.fullStructure
      (e.hasSpanningCoords_of_specMap_comp_eq π hx₀)
      hb h_cop hσ_inj hσ_range (fun B ↦ (e' B).fullStructure) h_level h_tor_killed h_place h_ker_res
      hg hg_cls (fun B ↦ (e' B).hasSpanningCoords_of_specMap_comp_eq _ (hx B)) h_baseHom h_count
  -- The two points agree on the base by `h_base`, and on each section by `h_proj` and `hj`.
  have hψ_π_one : ∀ (B : Submodule (ResField w.val) (D.Index → ResField w.val))
      (r : RealVectors E D.Index), e.π r ≫ ψ B = (e' B).π r := by simpa using hψ_π
  -- `↓`: `hψ_π_one` must rewrite the sections before `simp` splits the composites
  simp [fibrePower_ext_iff, hα_eq, ModuliPoint.act, ↓← hψ_π_one, -comp_left,
    ← comp_left_assoc, ← (hx _).isGroupBaseChange.pullSection_comp_assoc,
    ← (hg _).pullSection_comp, (hx _).comp_toFamily, ← h_proj, hj, hx, h_base]

end CongruenceStep
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.IntegralModel.TowerExistence
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Modulus.isSchwartzBruhat_liftFn _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instInvertibleMatrixJ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.constantCoeff_jetSeries _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.jet_jetSeries_eq_theta _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.ModuliPoint end GRHReadable.New.Variety.ModuliPoint
namespace GRHReadable.New.Variety.ReducedClosure end GRHReadable.New.Variety.ReducedClosure
namespace GRHReadable.New.Variety.UniversalFamily end GRHReadable.New.Variety.UniversalFamily
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Existence of the model: the tower of Kuga–Sato covers with its congruence relation

The end of the construction of the moduli tower. It goes from a universal family of PEL type
(`New.Variety.UniversalFamily`) to the structure `New.Variety.Model`, which is all that the point
counts use.

* `New.Variety.exists_model`: the model exists.
* `New.Variety.UniversalFamily.GraphClosure.congruenceRelation`,
  `New.Variety.UniversalFamily.GraphClosure.isTangentPoly_localTerm_of_translate`: the congruence
  relation and the tangent map at a fixed point, for the legs of a cover.

Notions from other files:
* `New.Variety.UniversalFamily`: a universal family of PEL type over `R`: a base scheme with an
  abelian scheme over it and its standing hypotheses. `New.Variety.UniversalFamily.GraphClosure` is
  the reduced closure of the graph of finitely many translations `a ↦ a·(g_j, 1)` of complex points;
  `C.proj j` projects it to the factor `j`, sending `C.point a` to `U.datumPoint 𝔪 (a.act g)`, the
  complex point of level `𝔪`, when `γ j = (𝔪, g)`.
* `New.Variety.Model`: the tower of Kuga–Sato varieties over `R`, given by a list of properties.
* `New.Variety.Cancels`: The integers `m i` add up to zero on every fibre of `v`, that is,
  `∑ m i • [v i] = 0` in the free abelian group on `V`.
* `New.Variety.IsSafe`: Safe places w of E: the place u of ℚ(√−d₀) below w satisfies
  `New.GaloisRep.IsSplitPrimeToDisc`, and 𝔑 lies neither in w nor in any place above ū.
* `New.Variety.IsNeat`: The level 𝔑 is neat: 𝔑 ≠ 0 and, whenever `x` is a signed frame with `ℓ` for
  some form (`New.Variety.IsSignedFrame`), every y in GL_n(E) with x⁻¹yx in `levelGU n 𝔑` (the
  subgroup of level 𝔑 of GL_n(𝔸f E), inside `GUPlus E n`, whose elements translate moduli points by
  `a.act`) that fixes ℓ under `New.Variety.ratConj` equals 1.

## Relation to the literature

Known result: Integral Kuga–Sato models for GU(1,n−1) with level covers and the congruence relation.
Here the smooth proper base is a closure of theta values with no moduli property. The covers are
reduced projective closures of tuples of isogenous points. The model asks for smoothness of the base
only, and of the covers that they are Galois on points in characteristic zero. The congruence
relation at good split places is part of the statement.
Source: Harris, Taylor, The geometry and cohomology of some simple Shimura varieties, 2001, III.4;
Kottwitz, Points on some Shimura varieties over finite fields, JAMS 5 (1992), §5.
-/

open _root_.NumberField _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.IsLocalRing _root_.CommRingCat _root_.GRHReadable.New.Variety _root_.AlgebraicGeometry.Spec _root_.ULift _root_.CategoryTheory.ULift _root_.QuotientGroup _root_.CategoryTheory.Category _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Variety.ReducedClosure _root_.GRHReadable.Finset _root_.Finset _root_.IncidenceAlgebra _root_.Filter _root_.Algebra _root_.CategoryTheory.Algebra _root_.GRHReadable.RingHom _root_.RingHom _root_.Algebra.RingHom _root_.CategoryTheory.Over _root_.Finsupp _root_.GRHReadable.New.Variety.ModuliPoint _root_.GRHReadable.New.Variety.UniversalFamily

/-- A map `f` from the closure `C` to the base that translates the complex points by `g` is
determined by the coset of `g` modulo `levelGU D.Index D.level`: there is one map `u` on all cosets
with `f = u ⟦g⟧` for every such `f`. The map `c` serves only (the hypothesis `_hc` is unused) to
show that maps to the base exist. -/
lemma New.Variety.UniversalFamily.GraphClosure.exists_forall_eq_apply_mk_of_translate {E : Type}
    [Field E] [CMBase E] {R : Subalgebra (𝓞 E) E} {D : PEL E} {U : UniversalFamily D R} {ν : ℕ}
    [NeZero ν] {J : Type} [Finite J] {γ : J → nonZeroDivisors (𝓞 E) × GUPlus E D.Index}
    (C : U.GraphClosure γ ν)
    {c : C.scheme ⟶ (Over.map U.base.hom).obj
      (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))}
    (_hc : ∀ a : ModuliPoint E D.Index ν, C.point a ≫ c = U.datumPoint 1 a) :
    ∃ u : (GL D.Index (𝔸f E) ⧸ levelGU D.Index D.level) →
        (C.scheme ⟶ (Over.map U.base.hom).obj
          (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))),
      ∀ {g : GL D.Index (𝔸f E)}
        {f : C.scheme ⟶ (Over.map U.base.hom).obj
          (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))}
        (hg : g ∈ GUPlus E D.Index),
      (∀ a : ModuliPoint E D.Index ν, C.point a ≫ f = U.datumPoint 1 (a.act ⟨g, hg⟩)) →
      f = u ⟦g⟧ := by
  -- the legs: maps `f` that translate complex points by some `g`
  let Leg := Σ' (g : GUPlus E D.Index)
    (f : C.scheme ⟶ (Over.map U.base.hom).obj
      (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))),
    ∀ a : ModuliPoint E D.Index ν, C.point a ≫ f = U.datumPoint 1 (a.act g)
  -- two legs whose `g` have the same coset agree on all complex points, hence are equal
  have factors :
      FactorsThrough (fun p : Leg ↦ p.snd.fst) fun p : Leg ↦
        (p.fst.val : GL D.Index (𝔸f E) ⧸ levelGU D.Index D.level) := by
    rintro ⟨⟨g, hg⟩, f, hf⟩ ⟨⟨g', hg'⟩, f', hf'⟩ hpq
    refine C.isSeparatingFamily.hom_ext fun a ↦ ?_
    -- the isomorphism is `1`; its level condition is the equality of cosets `hpq`
    simpa [hf, hf', act, datumPoint_eq_iff, isLevelIso_iff, ratConj] using ⟨1, by
      simpa [QuotientGroup.eq] using hpq.symm⟩
  have h_nonempty : Nonempty (C.scheme ⟶ (Over.map U.base.hom).obj
      (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))) := ⟨c⟩
  obtain ⟨u, hu⟩ := (factorsThrough_iff _).mp factors
  exact ⟨u, fun hg h ↦ congrFun hu ⟨⟨_, hg⟩, _, h⟩⟩

namespace New.Variety

section TowerHelpers

variable {E : Type} [Field E] [CMBase E] {R : Subalgebra (𝓞 E) E}
  {D : PEL E} {U : UniversalFamily D R} {ν : ℕ}

open scoped _root_.Classical in
/-- On the cover `C` of level `i` with pairs `New.Variety.towerPairs D M i`, the factor `(⟦κ⟧, x)`
of the point of `a` may be computed with the representative `κ` instead of the chosen one: the two
differ by an element of level `M`, which `hM` conjugates into the level of every pair. -/
lemma UniversalFamily.GraphClosure.point_comp_proj_towerPairs
    {M : nonZeroDivisors (𝓞 E)} {i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E D.Index)}
    (hM : ∀ x ∈ insert (M, 1) (insert 1 i), ∀ k ∈ levelGU D.Index (M : 𝓞 E),
      (x.2 : GL D.Index (𝔸f E))⁻¹ * k * x.2 ∈ levelGU D.Index D.level ⊓ levelGU D.Index x.1)
    (C : U.GraphClosure (towerPairs D M i) ν) {a : ModuliPoint E D.Index ν}
    (x : ↥(insert (M, 1) (insert 1 i))) (κ : levelGU D.Index D.level) :
    C.point a ≫ C.proj (⟦κ⟧, x) =
      U.datumPoint x.1.1 (a.act (⟨κ, mem_GUPlus_of_mem_levelGU κ.2⟩ * x.1.2)) := by
  -- `κ⁻¹` times the chosen representative of `⟦κ⟧` has level `M`
  have h_deep : (κ.1⁻¹ * (κ : TowerQuot D M).out) ∈ levelGU D.Index (M : 𝓞 E) := by
    simpa using! QuotientGroup.eq.1 (κ : TowerQuot D M).out_eq.symm 1
  rw [point_comp_proj]
  exact datumPoint_eq_iff.2 ⟨1, by
    simpa [towerPairs, act, isLevelIso_iff, mul_assoc, ratConj] using! hM _ x.2 _ h_deep⟩

open scoped _root_.Classical in
/-- The element `κ` of `levelGU D.Index D.level` acts on the cover `C` of level `i` by a map `p`
that permutes the factors, `(q, x) ↦ (κ⁻¹ q, x)`, and translates complex points by `κ⁻¹`. -/
lemma UniversalFamily.GraphClosure.exists_deck_towerPairs
    {M : nonZeroDivisors (𝓞 E)} {i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E D.Index)}
    (hM : ∀ x ∈ insert (M, 1) (insert 1 i), ∀ k ∈ levelGU D.Index (M : 𝓞 E),
      (x.2 : GL D.Index (𝔸f E))⁻¹ * k * x.2 ∈ levelGU D.Index D.level ⊓ levelGU D.Index x.1)
    (C : U.GraphClosure (towerPairs D M i) ν) (κ : levelGU D.Index D.level) :
    ∃ p : C.scheme ⟶ C.scheme,
      (∀ j : TowerQuot D M × ↥(insert (M, 1) (insert 1 i)),
        p ≫ C.proj j = C.proj (κ⁻¹ * j.1, j.2)) ∧
        ∀ a : ModuliPoint E D.Index ν,
          C.point a ≫ p = C.point (a.act ⟨↑κ⁻¹, mem_GUPlus_of_mem_levelGU κ⁻¹.2⟩) :=
  C.exists_lift _ _ fun a j ↦ by
    rw [← j.1.out_eq]
    exact (C.point_comp_proj_towerPairs hM _ _).trans (by simp [towerPairs, act, mul_assoc])

open scoped _root_.Classical in
/-- The deck maps `p κ` act freely on complex points: if `p κ` and `p κ'` agree at the point of `x`,
then `κ` and `κ'` have the same class in `New.Variety.TowerQuot D M`. Compare the factors
`(⟦κ * q⁻¹⟧, (M, 1))`: the isomorphism between the two translates is an automorphism of level
`D.level`, hence trivial as the level is neat. -/
lemma UniversalFamily.GraphClosure.eq_of_point_comp_deck_eq
    (hN : IsNeat D.Index D.level) {M : nonZeroDivisors (𝓞 E)}
    {i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E D.Index)}
    (hM : ∀ x ∈ insert (M, 1) (insert 1 i), ∀ k ∈ levelGU D.Index (M : 𝓞 E),
      (x.2 : GL D.Index (𝔸f E))⁻¹ * k * x.2 ∈ levelGU D.Index D.level ⊓ levelGU D.Index x.1)
    (C : U.GraphClosure (towerPairs D M i) ν) {p : levelGU D.Index D.level → (C.scheme ⟶ C.scheme)}
    (hp : ∀ (κ : levelGU D.Index D.level) (a : ModuliPoint E D.Index ν),
      C.point a ≫ p κ = C.point (a.act ⟨↑κ⁻¹, mem_GUPlus_of_mem_levelGU κ⁻¹.2⟩))
    {x : ModuliPoint E D.Index ν} {κ κ' : levelGU D.Index D.level}
    (h_eq : C.point x ≫ p κ = C.point x ≫ p κ') :
    (κ : TowerQuot D M) = κ' := by
  refine QuotientGroup.eq.2 fun q ↦ ?_
  rw [hp, hp] at h_eq
  obtain ⟨z, hz⟩ := datumPoint_eq_iff.1
    (by simpa only [C.point_comp_proj_towerPairs hM] using
      h_eq =≫ C.proj ⟨⟦κ * q⁻¹⟧, _, mem_insert_self ..⟩)
  obtain ⟨h_level_𝔑, h_level_M⟩ := hz.mem_level
  have h_aut : x.frame⁻¹ * toFinGL z * x.frame ∈ levelGU D.Index D.level := by
    simpa [mul_mem_cancel_left, mul_assoc, act] using mul_mem h_level_𝔑 q.2
  obtain rfl : z = 1 := hN.eq_one_of_mem_levelGU x.isSignedFrame h_aut hz.reflection_eq
  simpa [mul_assoc, Subgroup.mem_subgroupOf, act] using h_level_M

end TowerHelpers

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SeedRepresentation
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.coe_sqrtNegDInE _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.map_eq_self_of_mem_quadInt _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

open _root_.Classical in
/-- Each place in `insert w₁ S` or its conjugate lies in `levelPlaces d S w₀ w₁ w'`, written out:
`w₁` together with the places `u` of `S` or conjugate to a place of `S` such that the conjugate
of the place below `u` is neither the place below `w₀` nor the place below `w'`. The reason: the
places below `w₀` and `w'` are split and not conjugate to each other, since the place below `w₀`
contains `ℓ` (as `v`, the place of `ε`, does), hence so does its conjugate, and then `hw'`
applies. -/
lemma New.GaloisRep.mem_or_star_mem_insert_filter_of_isSplitPrimeToDisc {ℓ : ℕ} {E : Type}
    {d : ℕ} [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E]
    [HasQuadSubfield d E] {S : Finset (FinPlace E)} {w₀ w₁ v w' : FinPlace E}
    (hw₀_split : IsSplitPrimeToDisc (w₀.below (QuadField d)))
    (hw' : IsSplitPrimeToDisc (w'.below (QuadField d)) ∧
      (↑ℓ ∈ w'.asIdeal → w'.below (QuadField d) = w₀.below (QuadField d)))
    (hv : v ∉ S ∧ star v ∉ S ∧ v.below (QuadField d) = w₀.below (QuadField d))
    {ε : Ω →+* PadicAlgCl ℓ} (hε : placeOfEmb (ε.comp (algebraMap E Ω)) = v) :
    ∀ w ∈ insert w₁ S,
      w ∈ insert w₁ {u ∈ S ∪ S.image star |
          star (u.below (QuadField d)) ∉ [w₀.below (QuadField d), w'.below (QuadField d)]} ∨
        star w ∈ insert w₁ {u ∈ S ∪ S.image star |
          star (u.below (QuadField d)) ∉ [w₀.below (QuadField d), w'.below (QuadField d)]} := by
  have mem_below {n : ℕ} (w : FinPlace E) : ↑n ∈ w.1 ↔ ↑n ∈ (w.below (QuadField d)).1 := by simp
  grind [IsSplitPrimeToDisc.isSplit_and_prime_q, natCast_mem_placeOfEmb, below_star,
    mem_star_place, star_natCast]

open _root_.Classical in
/-- The level `𝔑` is prime to the places the local conditions ask for: if `𝔑` lies exactly in the
places containing `N` and those of `levelPlaces d S w₀ w₁ w'`, `N` is prime to `w₀` and `w'`, and
`w₁` is split and far from `w'`, `S` and `N`, `w₀ ∈ S`, `w₀` and `w'` lie over places with
`IsSplitPrimeToDisc`, `v` and `star v` lie outside `S` with `v` over the place below `w₀`, and `w'`
lies over that place too if `ℓ ∈ w'`, then `v`, and `w'` if `w'` and `star w'` lie outside `S`, are
safe, `𝔑 ∉ star w₀`, and `𝔑` lies in `w₁` but not in `star w₁`. -/
lemma New.GaloisRep.isSafe_and_mem_of_mem_iff {ℓ : ℕ} {E : Type} {d : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {S : Finset (FinPlace E)} {w₀ w₁ v w' : FinPlace E} {N : ℕ+} {𝔑 : 𝓞 E}
    (h𝔑_mem : ∀ w : FinPlace E,
      𝔑 ∈ w.asIdeal ↔ ((N : ℕ) : 𝓞 E) ∈ w.asIdeal ∨ w ∈ levelPlaces d S w₀ w₁ w')
    (hN : ∀ w ∈ ({w₀, w'} : Finset (FinPlace E)), ((N : ℕ) : 𝓞 E) ∉ w.asIdeal) (hS : w₀ ∈ S)
    (hw₀_split : IsSplitPrimeToDisc (w₀.below (QuadField d)))
    (hv : v ∉ S ∧ star v ∉ S ∧ v.below (QuadField d) = w₀.below (QuadField d))
    (hw' : IsSplitPrimeToDisc (w'.below (QuadField d)) ∧
      (↑ℓ ∈ w'.asIdeal → w'.below (QuadField d) = w₀.below (QuadField d)))
    (hw₁ : w₁.IsSplit)
    (hw₁_far : w₁.below (QuadField d) ∉ (insert w' S).image (FinPlace.below (QuadField d)) ∧
      star (w₁.below (QuadField d)) ∉ (insert w' S).image (FinPlace.below (QuadField d)) ∧
      ((N : ℕ) : 𝓞 (QuadField d)) ∉ (w₁.below (QuadField d)).asIdeal) :
    (∀ᶠ w : FinPlace E in
      pure v ⊔ Filter.principal {w : FinPlace E | w' = w ∧ w' ∉ S ∧ star w' ∉ S}, IsSafe 𝔑 w) ∧
    𝔑 ∉ (star w₀).asIdeal ∧ 𝔑 ∈ w₁.asIdeal ∧ 𝔑 ∉ (star w₁).asIdeal := by
  have mem_below {n : ℕ} (w : FinPlace E) : ↑n ∈ w.1 ↔ ↑n ∈ (w.below (QuadField d)).1 := by simp
  simp [IsSafe, h𝔑_mem, levelPlaces]
  grind -ring -linarith [star_star, below_star, mem_star_place, star_natCast]

open _root_.Classical in
/-- A place `u` of `E` is safe for `𝔑` (`IsSafe`) if the place below it satisfies
`IsSplitPrimeToDisc`, neither that place nor its conjugate lies below `w₁` or below a place of `S`,
and it is prime to `N`; here `𝔑` lies exactly in the places that contain `N` and in those of
`levelPlaces d S w₀ w₁ w'`. -/
lemma New.GaloisRep.isSafe_of_notMem_image_below {ℓ : ℕ} {E : Type} {d : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] [Field E] [CMType E] [EmbeddedNumberField E] [HasQuadSubfield d E]
    [HasPrimitiveRoot5040 E] {S : Finset (FinPlace E)} {w₀ w₁ w' u : FinPlace E} {N : ℕ+} {𝔑 : 𝓞 E}
    (h𝔑_mem : ∀ w : FinPlace E,
      𝔑 ∈ w.asIdeal ↔ ((N : ℕ) : 𝓞 E) ∈ w.asIdeal ∨ w ∈ levelPlaces d S w₀ w₁ w')
    (hu_split : IsSplitPrimeToDisc (u.below (QuadField d)))
    (hu_far : u.below (QuadField d) ∉ (insert w₁ S).image (FinPlace.below (QuadField d)) ∧
      star (u.below (QuadField d)) ∉ (insert w₁ S).image (FinPlace.below (QuadField d)) ∧
      ((N : ℕ) : 𝓞 (QuadField d)) ∉ (u.below (QuadField d)).asIdeal) :
    IsSafe 𝔑 u := by
  have mem_below {n : ℕ} (w : FinPlace E) : ↑n ∈ w.1 ↔ ↑n ∈ (w.below (QuadField d)).1 := by simp
  simp [IsSafe, h𝔑_mem, levelPlaces]
  grind -ring -linarith [star_star, below_star, mem_star_place, star_natCast]
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.OddRank
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-- If the decomposition group of a place `A` of the closure above `w` is killed by `χ` and by its
symmetrisation, so that it fixes the field of the step, then `w` is matched: `ideleChar χ` is
trivial on the local ideles at `w`, and `w` splits completely in the field of the step. -/
lemma IsPlaceOver.isMatched_of_decompGroup_le {A : ClosurePlace} {w : FinPlace E}
    (hA : IsPlaceOver A w) (h_dec : decompGroup Gal(Ω/E) A ≤ stepKer χ) :
    IsMatched (stepField χ) (ideleChar χ) w := by
  refine ⟨fun x ↦ ?_, hA.q_eq_and_comap_ne_self_of_decompGroup_le (h_dec.trans inf_le_left)⟩
  simp [(hA.artinAt_trivial_iff_decompGroup_le χ).2 (h_dec.trans inf_le_right)]

/-- Let `f'` be a weak base change of `f` to the field `stepField χ`, off `S` and its conjugate.
Let the place `A` of `Ω` lie over a split place `w` of `E` outside these sets, with
decomposition group killed by `χ` and by its symmetrisation. If `f` has the Hecke polynomial `Q`
at `w`, then every place `u` of `stepField χ` above `w` has the norm of `w` and is split, and `f'`
has the Hecke polynomial `Q` at `u`. -/
lemma IsWeakBaseChange.hasHeckePolyAt_of_decompGroup_le
    (hs : IsWeakBaseChange (ideleChar χ) S f f') {w : FinPlace E} (h_off : w ∉ S.conjClosure)
    {A : ClosurePlace} (hA : IsPlaceOver A w) (h_dec : decompGroup Gal(Ω/E) A ≤ stepKer χ)
    {u : FinPlace (stepField χ)} (h_below : u.below E = w)
    {hw : w.IsSplit} {Q : Polynomial ℂ} (hQ : HasHeckePolyAt f w hw Q) :
    u.q = w.q ∧ ∃ hu : u.IsSplit, HasHeckePolyAt f' u hu Q := by
  have h_matched : IsMatched (stepField χ) (ideleChar χ) w := hA.isMatched_of_decompGroup_le h_dec
  exact ⟨(h_matched.2 u h_below).1, (hs.2 w h_off u h_below).2 h_matched hw Q hQ⟩

end New

/-! ## The general odd-rank case -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.UnramifiedSeries.VacuumCoefficients
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vacuum coefficients, coset representatives and the weight of steps through neighbours

This file defines the coefficients of the vacuum `New.SiegelWeil.vacuumCoeff`, the representatives
`New.SiegelWeil.cosetRep` of the cosets of `localLevel n A` and the series
`New.SiegelWeil.rallisSeries`. It shows that the coefficients and the cosets are multiplicative over
two sets of places with disjoint supports. It bounds sums along a walk (`New.tsum_le_of_walk`) and
shows that every residue field has at least four elements if `E` contains a primitive root of unity
of order `5040` (`New.FinPlace.four_le_q`). It defines the weight `New.SiegelWeil.stepWeight` of the
steps at a place to a neighbouring lattice and bounds it for `2 * card n < M`. If these weights over
`A` and its conjugate add up to at most `1 / 3`, it bounds the sum of the moduli of the coefficients
(`New.SiegelWeil.tsum_ofReal_norm_vacuumCoeff_le`).

## Main definitions and results

* `New.SiegelWeil.vacuumCoeff`, `New.SiegelWeil.cosetRep`, `New.SiegelWeil.rallisSeries`: the
  coefficients, the representatives of the cosets and the series.
* `New.SiegelWeil.stepWeight`: the number `stepWeight n M w`, with the bounds
  `New.SiegelWeil.tsum_stepWeight_conjClosure_singleton_le` and
  `New.SiegelWeil.summable_stepWeight`.

Notions from other files:
* `localLevel n A`: the points of `Gf E n` integral at the places of `A`; `stdLevel E n`: the points
  integral at all finite places.
* `supportedOn n A`: the points with component `1` outside `A` and its conjugate, whose union is
  `A.conjClosure`; `trivialOn n A`: the points with component `1` at `A`.
* `finMultiplier`: the multiplier of a finite point; its squared modulus is the index
  `[L : L ∩ γ⁻¹ L] = [γ L : L ∩ γ L]` at the point `γ`.
* `AutChar E`: the characters `b` of the norm-one adeles of `E` trivial on the norm-one elements of
  `E`; `detFin 1 g`: the determinant of the finite point `g`, as such an adele with component `1` at
  the infinite places.
* `HasLevel y K`: right translation by each point of `K` fixes the function `y` on the adelic points
  `G E s`, the products of a point of `GInf E s` (the real points, the only part that depends on the
  signs `s : n → ℤˣ`) and a point of `Gf E n`.

## Relation to the literature

Known; see `Lib.SiegelWeil.UnramifiedSeries.RallisSeries` for sources.
-/

noncomputable section

namespace New.SiegelWeil

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype _root_.GRHReadable.New.Space _root_.GRHReadable.New.Gf _root_.GRHReadable.New.G _root_.GRHReadable.New.WeilData _root_.NumberField _root_.GRHReadable.New.Rows

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  {s : n → ℤˣ} {b : AutChar E} {A : Set (FinPlace E)} {y : G E s → ℂ}

/-! ### Vacuum coefficients and coset representatives -/

/-- Let `b ∘ det` be trivial on the integral finite points whose component is `1` outside `A` and
its conjugate (`IsUnramifiedOn`). Then for every `M : ℕ`, the coefficient of the vacuum `vacuumCoeff
M b k = (b(det k) · finMultiplier k ^ M)⁻¹` equals `1` at each such point `k`. -/
lemma vacuumCoeff_eq_one_of_mem (hb : IsUnramifiedOn b n A) (M : ℕ) {k : Gf E n}
    (hk : k ∈ stdLevel E n ⊓ supportedOn n A) : vacuumCoeff M b k = 1 := by
  simp [vacuumCoeff, hb _ hk, finMultiplier_eq_one_of_mem hk.1]

/-! ### Sums bounded by a walk -/

/-! ### Two sets of places with disjoint supports -/

/-! ### The number of steps at a place -/

/-! ### The walk through neighbours -/

end New.SiegelWeil

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.RallisInner.Doubling
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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

/-- A chosen number `c` of modulus one with `θ (c • conj f) = conj (θ f)` for all data `f` on
`Hom(S, T)`, where `conj f = negSource.map f` is the transport of `f` to `Hom(S⁻, T)`; see
`norm_negSourceFactor` and `theta_negSourceFactor_smul`. -/
def negSourceFactor (S : Space E n s) (T : Space E m t) : ℂ := (exists_theta_negSource S T).choose

/-- The theta functional of `S⁻, T` at the transport of `f`, multiplied by `negSourceFactor S T`,
is the complex conjugate of the theta functional of `S, T` at `f`. -/
lemma theta_negSourceFactor_smul (f : 𝒮 (S.hom T)) :
    θ (S.neg.hom T) (negSourceFactor S T • negSource.map (V := S.neg.hom T) f) =
      conj (θ (S.hom T) f) :=
  (exists_theta_negSource S T).choose_spec.2 f

/-- The doubling map sending `(f', f)` to the datum `f ⊠ c • conj f'` on `Hom(S ⊕ S⁻, T)`,
conjugate-linear in `f'` and linear in `f`. Here `conj f' = negSource.map f'` is the transport of
`f'` to `Hom(S⁻, T)`, and `c = negSourceFactor S T`, so that `θ (c • conj f') = conj (θ f')`. -/
def doubleDatum : 𝒮 (S.hom T) →L⋆[ℂ] 𝒮 (S.hom T) →L[ℂ] 𝒮 ((S.sum S.neg).hom T) :=
  (Space.boxProd homSigns_sum_source).flip.comp
    (negSourceFactor S T • negSource.map (V := S.neg.hom T))

lemma doubleDatum_apply (f f' : 𝒮 (S.hom T)) :
    doubleDatum f' f = boxProd homSigns_sum_source f
      (negSourceFactor S T • negSource.map (V := S.neg.hom T) f') := rfl

/-- The Heisenberg operator of a map on `S ⊕ S⁻` that vanishes on `S⁻` moves only the factor `f` of
`doubleDatum f' f`. -/
lemma rho_fromCols_zero_doubleDatum (f f' : 𝒮 (S.hom T)) (X : Matrix m n (𝔸 E)) :
    ((S.sum S.neg).hom T).ϱ (matrixToVec (fromCols X 0)) (doubleDatum f' f) =
      doubleDatum f' ((S.hom T).ϱ (matrixToVec X) f) := by
  simp [doubleDatum_apply, rho_fromCols_boxProd]

/-- Let the isotropic frame of a complete splitting `D` of `S ⊕ S⁻` have blocks `K` (in `S`) and
`K'` (in `S⁻`), and let `K' c = 0`, so that the columns of `K c` are vectors of `S` in the
Lagrangian of `D`. Then the zero term at `doubleDatum f' f` does not change when `f` is moved by the
Heisenberg operator of `X⁻¹ Z Yᴴ ε`, where `Z` is any adelic matrix, `X` is the dual frame of `T`,
`Y` holds the adelic coordinates of `K c` and `ε` is the standard form. -/
lemma zeroTerm_doubleDatum_rho {p : Type} [Fintype p] [DecidableEq p]
    (D : CompleteSplitting (S.sum S.neg) p) {K K' : Matrix n p E} (hk : D.k = fromRows K K')
    {c : Matrix p n E} (hc : K' * c = 0) (Z : Matrix m n (𝔸 E)) (f f' : 𝒮 (S.hom T)) :
    D.lagrangian.zeroTerm T (doubleDatum f' ((S.hom T).ϱ
        (matrixToVec (T.dualFrame⁻¹.val * Z * ((S.coordMatrix 1 (K * c))ᴴ * stdForm E s))) f)) =
      D.lagrangian.zeroTerm T (doubleDatum f' f) := by
  -- The map on `S ⊕ S⁻` attached to `c` is the pairing with `K * c` on `S` and zero on `S⁻`.
  have h_block : (c.map toAdele)ᴴ * D.lCoord =
      fromCols ((S.coordMatrix 1 (K * c))ᴴ * stdForm E s) 0 := by
    simp [lCoord, kAdelic, ← map_inv, hk, hc, Space.sum, ← stdForm_sum, ← (c.map _)ᴴ.mul_assoc,
      ← conjTranspose_mul, ← Matrix.map_mul, -conjTranspose_map_toAdele, Matrix.mul_assoc,
      coordMatrix, fromRows_map, fromBlocks_mul_fromRows,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks]
  have h_along : (D.homSource T).kAdelic *ᵥ matrixToVec (Z * (c.map toAdele)ᴴ) = matrixToVec
    (fromCols
      (T.dualFrame⁻¹.val * Z * ((S.coordMatrix 1 (K * c))ᴴ * stdForm E s)) 0) := by
    rw [homSource_kAdelic, kronecker_mulVec_eq_matrixToVec]
    simp [h_block, Matrix.mul_assoc, -conjTranspose_map_toAdele]
  rw [← rho_fromCols_zero_doubleDatum, ← h_along, zeroTerm_lagrangian_eq_theta,
    zeroTerm_lagrangian_eq_theta, zeroTerm_rho_kAdelic]

/-- Let `f` be a clean datum (`IsClean`), and let the isotropic frame of a complete splitting `D` of
`S ⊕ S⁻` have blocks `K` (in `S`) and `K'` (in `S⁻`). If the zero term along the Lagrangian of `D`
is not zero at the doubled datum of `f'` and `ω(g, 1) f`, where `ω = pairWeil S T a b`, then the
Lagrangian contains no nonzero vector of `S`: `K' c = 0` forces `K c = 0`. -/
lemma mul_eq_zero_of_zeroTerm_ne_zero {p : Type} [Fintype p] [DecidableEq p] {a b : AutChar E}
    {f f' : 𝒮 (S.hom T)} {g : G E s} (hf : IsClean f) (D : CompleteSplitting (S.sum S.neg) p)
    (h_ne : D.lagrangian.zeroTerm T (doubleDatum f' (pairWeil S T a b (g, 1) f)) ≠ 0)
    {K K' : Matrix n p E} (hk : D.k = fromRows K K') {c : Matrix p n E} (hc : K' * c = 0) :
    K * c = 0 := by
  obtain hs | ⟨A, Ψ, w, f₀, hA, hΨ, hΨ_inj, rfl⟩ := hf
  · -- All signs agree: the columns of `K * c` are isotropic in an anisotropic space.
    have h_form : (K * c)ᴴ * (S.J * (K * c)) = 0 := calc
      _ = cᴴ * (D.kᴴ * (S.sum S.neg).J * D.k) * c := by
        simp [hk, hc, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, fromBlocks_mul_fromRows,
          conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
      _ = 0 := by rw [D.gram_kk, Matrix.mul_zero, Matrix.zero_mul]
    exact ext_col fun j ↦ S.eq_zero_of_isotropic_of_definite hs _ (congrFun₂ h_form j j)
  · -- Otherwise the term is a bounded functional `ℓ` of the datum that is invariant under the
    -- translations attached to `K * c ≠ 0`. No point of the support of `Ψ` is orthogonal to all
    -- of them, as these points are injective at `w`; so `ℓ` vanishes at
    -- `(S.hom T).schrodingerOp A Ψ f₀`.
    by_contra hKc
    let ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ :=
      D.lagrangian.zeroTerm T ∘L doubleDatum f' ∘L pairWeil S T a b (g, 1)
    have h_inv (z : m × n → 𝔸 E) (φ : 𝒮 (S.hom T)) :
        ℓ ((S.hom T).ϱ (shiftMatrix s T.dualFrame⁻¹.val (S.coordMatrix g (K * c)) *ᵥ z) φ) =
          ℓ φ := by
      simp only [ℓ, ContinuousLinearMap.comp_apply, pairWeil_rho_shiftMatrix,
        zeroTerm_doubleDatum_rho D hk hc]
    exact h_ne (map_schrodingerOp_eq_zero_of_invariant hA _ _ h_inv
      (fun y hy ↦ S.mul_coordMatrix_ne_zero hKc T.dualFrame⁻¹ (hΨ_inj y hy)) f₀)

/-- Let `f` be a clean datum (`IsClean`) and `L` a Lagrangian of `S ⊕ S⁻`. If the term of `L` in the
Siegel–Weil formula is not zero at the doubled datum of `f'` and `ω(g, 1) f`, where
`ω = pairWeil S T a b`, then `L` is the graph of a rational isometry of `S`. -/
lemma exists_graph_eq_of_zeroTerm_ne_zero {a b : AutChar E} {f : 𝒮 (S.hom T)} {g : G E s}
    {f' : 𝒮 (S.hom T)} (hf : IsClean f) (L : Lagrangian (S.sum S.neg))
    (h_ne : L.zeroTerm T (doubleDatum f' (pairWeil S T a b (g, 1) f)) ≠ 0) :
    ∃ δ : U S.J, (graphSplitting S δ⁻¹).lagrangian = L := by
  -- Write the frame of `L` as blocks `K` (in `S`) and `K'` (in `S⁻`). The term being nonzero forces
  -- `K'` to be invertible, and then `L` is the graph of the isometry `-K * K'⁻¹`.
  obtain ⟨⟨r, D⟩, rfl⟩ := L.completeSplitting
  obtain ⟨K, K', hk⟩ : ∃ K K' : Matrix n (Fin r) E, D.k = fromRows K K' :=
    ⟨D.k.toRows₁, D.k.toRows₂, D.k.fromRows_toRows.symm⟩
  have h_iso : Kᴴ * S.J * K = K'ᴴ * S.J * K' := by
    simpa [hk, add_neg_eq_zero, Matrix.mul_assoc, fromBlocks_mul_fromRows,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows] using D.gram_kk
  obtain rfl : card n = r := by simpa [← two_mul] using D.card_eq
  -- As the frame `D.k` has the left inverse `D.lᴴ * J`, multiplication by `K'` is injective, hence
  -- surjective by counting dimensions.
  have h_inj : Function.Injective (mulLeftLinearMap n E K') := by
    refine (injective_iff_map_eq_zero _).2 fun c (hc : K' * c = 0) ↦ ?_
    have hkc : D.k * c = 0 := by simp [hk, hc, mul_eq_zero_of_zeroTerm_ne_zero hf D h_ne hk hc]
    rw [← c.one_mul, ← D.gram_lk, Matrix.mul_assoc, hkc, Matrix.mul_zero]
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin (card n)) n E, K' * B = 1 :=
    ((mulLeftLinearMap n E K').linearEquivOfInjective h_inj
      (by simp [Module.finrank_matrix])).surjective 1
  have h_unitary : (-K * B)ᴴ * S.J * (-K * B) = S.J := calc
    _ = Bᴴ * (Kᴴ * S.J * K) * B := by simp [Matrix.mul_assoc]
    _ = (K' * B)ᴴ * S.J * (K' * B) := by simp only [h_iso, conjTranspose_mul, Matrix.mul_assoc]
    _ = S.J := by simp [hB]
  -- The graph lies in `L`, since its vector at `y` is `D.k *ᵥ (-B *ᵥ y)`; Lagrangians are maximal.
  refine ⟨(U.of (by simp) (-K * B) h_unitary)⁻¹, eq_of_le ?_⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨-B *ᵥ y, by simp [hk, hB]⟩

/-- Distinct isometries `δ` of `S` have distinct graphs, so `δ ↦ (graphSplitting S δ⁻¹).lagrangian`
is injective. -/
lemma graphSplitting_lagrangian_injective :
    Function.Injective fun δ : U S.J ↦ (graphSplitting S δ⁻¹).lagrangian := by
  -- Equal graphs have frames `(δ'⁻¹, -1) = (δ⁻¹, -1) * c`; the lower block forces `c = 1`.
  intro δ δ' h_eq
  have h_frames : ∃ c : Matrix n n E, (graphSplitting S δ⁻¹).k * c = (graphSplitting S δ'⁻¹).k :=
    Filling.exists_mul_eq_of_col_mem_range fun i ↦ h_eq.ge ⟨_, mulVec_single_one _ i⟩
  -- `-coe_units_inv` keeps the inverse of a unit from turning into a matrix inverse.
  simpa [fromRows_ext_iff, ← Units.ext_iff, -coe_units_inv] using h_frames

/-! ### The coefficient of the vacuum -/

/-! ### An integral isotropic frame -/

end New.SiegelWeil

end InnerProductFormula

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.UnramifiedSeries.RallisSeries
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The series of translates weighted by the coefficients of the vacuum

This file extends the bound on the coefficients of the vacuum to all sets of places, by induction
over the weights `New.SiegelWeil.stepWeight`. For `2 n < m` it proves that the coefficients are
absolutely summable and that the series `New.SiegelWeil.rallisSeries` converges uniformly. It proves
that the series keeps levels and forms, is multiplicative over the places and is injective. The last
section defines the sum of the coefficients `New.SiegelWeil.vacuumSum` and writes it as a product
over the pairs of conjugate places.

Let `G_f` be the finite adelic unitary group of rank `n` over the CM field `E`, and let `A` be a set
of finite places. The series `∑ mc(γ) R(γ) y` runs over the cosets `γ` of the points integral at
`A`; here `R` is right translation and `mc(γ)` is the coefficient of the vacuum for a second space
of rank `m`, of modulus `[γ L : L ∩ γ L] ^ (-m / 2)` for the standard lattice `L`. In the inner
product formula `A` is the set of the places off the level and its conjugate. For `2 n < m` the
coefficients are absolutely summable, and, if the character in `mc` is unramified on `A`
(`IsUnramifiedOn`: `b ∘ det` is trivial on the integral points supported on `A` and its conjugate),
the series is an injective operator on the bounded functions fixed by the integral points supported
on `A` and its conjugate.

Both facts come from counting lattices through neighbours. A lattice other than `L` is brought
nearer to `L` by a step at a place `w`. The weight `s_w` is the number of steps at `w` times
`q_w ^ (-m / 2)`, where `q_w` is the order of the residue field at `w`. For `2 n < m` it is at most
`1 / (q_w - 1)`, and at most `1 / ((q_w - 1) √q_w)` if `w` is split. If the `s_w` over `A` and its
conjugate add up to `ϱ ≤ 1 / 3`, the nontrivial cosets contribute at most `ϱ + ϱ ^ 2 + ⋯ ≤ 1 / 2`,
so the series is close to the identity. This holds for one place and its conjugate, because
`q_w ≥ 4` (under `WeilData E`, `E` has a primitive root of unity of order `5040`, hence the third
and fourth roots of unity), and for the places outside a finite set, because `∑ s_w` converges. The
series is multiplicative over the places, which gives all `A`. The last section writes the sum of
the coefficients as a product over the pairs of conjugate places.

## Main definitions and results

* `New.SiegelWeil.summable_norm_vacuumCoeff`: the coefficients are absolutely summable.
* `New.SiegelWeil.exists_form_eq_rallisSeries`: the series keeps forms and their levels.
* `New.SiegelWeil.rallisSeries_union`: the series is multiplicative over the places.
* `New.SiegelWeil.eq_zero_of_rallisSeries_eq_zero`: a function with series `0` is `0`.

Notions from other files:
* `localLevel n A`: the points of `G_f` integral at the places of `A`; `stdLevel E n`: the points
  integral at all finite places; `supportedOn n A`: the points with component `1` outside `A` and
  its conjugate, whose union is `A.conjClosure`.
* `HasLevel y K`: right translation by each point of `K` fixes the function `y` on the adelic points
  `G E s`, the products of a point of `GInf E s` (the real points, the only part that depends on the
  signs `s : n → ℤˣ`) and a point of `Gf E n`.
* `New.SiegelWeil.rallisSeries M b A y`: the series `∑ mc(q) R(q) y`, with coefficient
  `New.SiegelWeil.vacuumCoeff M b` and right translation taken at `New.SiegelWeil.cosetRep q`.
* `New.SiegelWeil.stepWeight n M w`: the number of steps at `w` to a neighbouring lattice times
  `q_w ^ (-M / 2)`.
* `New.SiegelWeil.IsUnramifiedOn`: `b ∘ det` is trivial on the integral finite points supported on
  `A` and its conjugate.

## Relation to the literature

Part of a known result: non-vanishing of theta lifts in large rank. See
`Lib.SiegelWeil.RallisInner.SharpData`. The series is the contribution of the unramified places to
Rallis' inner product formula, left as a sum over cosets instead of being evaluated as an L-value;
for the constant `1` in rank one it is evaluated in `New.vacuumSum_eq_L_div_eulerProd`. The count of
lattices uses neighbours in Kneser's sense; see M. Greenberg and J. Voight, Lattice methods for
algebraic modular forms on classical groups (2014), §5.
-/

noncomputable section

namespace New.SiegelWeil

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype _root_.GRHReadable.New.Space _root_.GRHReadable.New.Gf _root_.GRHReadable.New.G _root_.GRHReadable.New.WeilData _root_.NumberField _root_.GRHReadable.New.Rows

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  {s : n → ℤˣ} {b : AutChar E} {A : Set (FinPlace E)} {y : G E s → ℂ}

/-! ### From few steps to all places -/

/-! ### Convergence, level and forms -/

/-- For a natural number `M`, a character `b : AutChar E` and a set `A` of finite places,
`rallisSeries M b A y` is the series `∑ mc(q) R(q) y` of right translates of `y`. The sum runs over
the cosets `q` of the subgroup of finite points integral at `A`, and the coefficient
`vacuumCoeff M b` and the right translation are taken at the representative `cosetRep q`. The series
commutes with right translation: if the finite part `x.2` of `x` has component `1` at every place of
`A`, then the series of `g' ↦ y (g' * x)` at `g` equals the series of `y` at `g * x`. -/
lemma rallisSeries_comp_mul_right (M : ℕ) (b : AutChar E) (y : G E s → ℂ)
    {x : G E s} (hx : x.2 ∈ trivialOn n A) (g : G E s) :
    rallisSeries M b A (fun g' : G E s ↦ y (g' * x)) g = rallisSeries M b A y (g * x) := by
  have h_comm (q : Gf E n ⧸ localLevel n A) :
      ((1, (cosetRep q).val) : G E s) * x = x * (1, (cosetRep q).val) :=
    Prod.ext (by simp) (commute_supportedOn_trivialOn (cosetRep q).property hx).eq
  simp only [rallisSeries, mul_assoc, h_comm]

/-! ### Injectivity -/

/-- Let `A₂` be disjoint from `A₁` and its conjugate, and let `y` be fixed by the integral
points supported on `A₁` and its conjugate. These points also fix the series of `y` at `A₂`. -/
lemma hasLevel_rallisSeries_of_disjoint {A₁ A₂ : Set (FinPlace E)}
    (h_disj : Disjoint A₁.conjClosure A₂) (M : ℕ) (b : AutChar E)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A₁)) :
    HasLevel (rallisSeries M b A₂ y) (stdLevel E n ⊓ supportedOn n A₁) := by
  intro k hk g
  rw [← rallisSeries_comp_mul_right M b y
    (supportedOn_le_trivialOn_right h_disj (Subgroup.mem_inf.1 hk).2)]
  simp only [hy k hk]

/-! ### The sum of the coefficients as a product over the places -/

variable (n) in
/-- The sum `∑ mc(q)` of the coefficients of the vacuum `mc = vacuumCoeff M b` over the cosets `q`,
in the finite points, of the subgroup of the points integral at `A`, taken at the representatives
`cosetRep q`. It is the value of the series of the constant function `1` (`rallisSeries_const`),
and it is `0` if the terms are not summable. -/
def vacuumSum (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) : ℂ :=
  ∑' q : Gf E n ⧸ localLevel n A, vacuumCoeff M b (cosetRep q).val

end New.SiegelWeil
end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.RallisInner.SharpData
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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

/-- If the finite datum `F` is sharp for the group `J`, then `J` is open. -/
lemma IsSharp.isOpen_level (hF : IsSharp b S₀ F J c) : IsOpen (J : Set (Gf E n)) := by
  -- The matrix coefficient of `F` is continuous, nonzero at `1` and zero on `stdLevel E n` outside
  -- `J`.
  let U : Set (Gf E n) := (stdLevel E n : Set (Gf E n)) ∩ {g | weilMatrixCoeff b F F (1, g) ≠ 0}
  have h_open : IsOpen U := isOpen_stdLevel.inter isOpen_ne.preimage_of_continuous
  have h_one : 1 ∈ U := by simp [U, weilMatrixCoeff, hF.self_ne_zero, Prod.mk_one_one]
  have h_sub : U ⊆ J := fun g ⟨g_int, h_ne⟩ ↦ by_contra fun h_not ↦ h_ne <|
    (hF.weilMatrixCoeff_eq g (stdLevel_le_localLevel g_int)).trans
      (ite_eq_right (mt And.left h_not))
  exact J.isOpen_of_mem_nhds (mem_nhds_iff.2 ⟨U, h_sub, h_open, h_one⟩)

lemma IsSharp.mass_ne_zero (hF : IsSharp b S₀ F J c) : c ≠ 0 := by
  simp [← hF.mass_eq, hF.self_ne_zero, isCompact_stdLevel.relIndex_ne_zero hF.isOpen_level]

open scoped _root_.Classical in
/-- For `F` sharp for `J`, of mass `c`, the function equal to `⟨F, F⟩` on `J ⊓ stdLevel E n` and to
zero elsewhere has integral `c` over the finite points, for the Haar measure that gives
`stdLevel E n` volume `1`. -/
lemma IsSharp.integral_ite_eq_mass (hF : IsSharp b S₀ F J c) :
    ∫ g : Gf E n, (if g ∈ J ⊓ stdLevel E n then dataInner (S.hom T) F F else 0) = c := by
  -- As `stdLevel E n` has volume `1`, the volume of `J ⊓ stdLevel E n` is the inverse of its index.
  trans ∫ g, (J ∩ stdLevel E n : Set (Gf E n)).indicator (fun _ ↦ dataInner (S.hom T) F F) g
  · simp [Set.indicator]
  rw [integral_indicator_const _ (hF.isOpen_level.inter isOpen_stdLevel).measurableSet,
    ← hF.mass_eq]
  simp [measure_inter_eq_inv_relIndex isCompact_stdLevel hF.isOpen_level, Measure.real, field]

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
attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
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

/-- Let `x` be an integral matrix with `xᴴ * x = 0`, let `B` be a finite set of places with
`stdLevel E n ⊓ trivialOn n B ≤ H`, and let `N ≠ 0` have its principal level inside `H`. Let
`z = N⁻¹ • idem B'`, with `B'` the closure of `B` under conjugation, and let `b` be a character
of `U(1)` of weight `c`. Then an integral `g` such that `z * D i j` is integral for
`D = g⁻¹ - 1` lies in `H` and fixes, under the Weil representation, the vacuum translated by
`z • x`. -/
lemma mem_inf_stabilizer_of_integral {m : Type} [Fintype m] [DecidableEq m]
    {H : Subgroup (Gf E n)} {b : AutChar E} {c : InfinitePlace E → ℤ} (hb : b.HasWeight c 1)
    {x : Matrix m n (𝔸f E)} (hx_int : ∀ (i : m) (j : n), x i j ∈ Ô E) (hx_iso : xᴴ * x = 0)
    {B : Finset (FinPlace E)} (hB_off : stdLevel E n ⊓ trivialOn n (B : Set (FinPlace E)) ≤ H)
    {N : ℕ} (hN : N ≠ 0) (hN_cong : (principalLevel n (N : 𝓞 E) : Set (Gf E n)) ⊆ H.carrier)
    (z : 𝔸f E) (hz : z = (N : E)⁻¹ • idem (SetLike.coe B).conjClosure)
    {g : Gf E n} {D : Matrix n n (𝔸f E)} (hD : (g.val.val)⁻¹ = D + 1) (hg : g ∈ stdLevel E n)
    (hzD : ∀ i j : n, z * D i j ∈ Ô E) :
    g ∈ H ⊓ (MulAction.stabilizer _
      (finHeisenbergOp ((stdSpace E n).hom (stdSpace E m)) (matrixToVec (z • x))
        (vacElem ((stdSpace E n).hom (stdSpace E m))) :
        𝒮 ((stdSpace E n).hom (stdSpace E m)))).comap
        ((pairWeil (stdSpace E n) (stdSpace E m) 1 b).comp
          (.prod (.inr (GInf E 1) (Gf E n)) 1)).toHomUnits := by
  constructor
  · -- The part of `g⁻¹` above `B` is congruent to `1` modulo `N`; it cancels that of `g`.
    have h_cut : componentOn n B g⁻¹ ∈ H := by
      refine hN_cong ⟨componentOn_mem_stdLevel (inv_mem hg), fun i j ↦ ⟨z * D i j, hzD i j, ?_⟩⟩
      -- `N` acts on the adeles through `E`; in that form `simp` computes the entry.
      change _ = (N : E) • (z * D i j)
      simp [hz, hN, hD, componentOn, U.cutAt, cutGL, sub_smul]
    refine (mul_mem_cancel_left h_cut).mp (hB_off ?_)
    simp_all [componentOn_mem_stdLevel, mul_mem]
  · -- `g` moves the translation by the integral `x * z • D`, with trivial phase as `xᴴ * x = 0`.
    have h_vac : finHeisenbergOp ((stdSpace E n).hom (stdSpace E m)) (matrixToVec (x * z • D))
        (vacElem _) = vacElem _ :=
      finHeisenbergOp_vacElem fun _ ↦ sum_mem (by simp [hx_int, hzD, mul_mem])
    refine (pairWeil_apply ..).trans (.trans ?_
      (congrArg (finHeisenbergOp _ (matrixToVec (z • x))) h_vac))
    -- The point `g` of the product group is `((1, g), 1, 1)`.
    have h_pt : ((MonoidHom.inr (GInf E (1 : n → ℤˣ)) (Gf E n)).prod 1) g =
        (((1, g), 1, 1) : G E (1 : n → ℤˣ) × G E (1 : m → ℤˣ)) := rfl
    -- The finite part of `onHom` acts on the translation as a Kronecker product (`G.onHom_snd`).
    rw [omega_finHeisenbergOp, ← map_smul, G.onHom_snd, kronecker_mulVec_eq_matrixToVec,
      vecToMatrix_matrixToVec,
      ← pairWeil_apply, h_pt, pairWeil_eq_smul_of_projOn_eq ⊤]
    · simp [hb.apply_det_eq_one, hg, hD, hx_iso, x.mul_add, Dᴴ.mul_assoc, add_comm,
        finHeisenbergOp_finHeisenbergOp]
    -- the three side conditions of `pairWeil_eq_smul_of_projOn_eq`
    all_goals simp [hg]

/-- Let the row `ρ p` of `x` be the unit vector at `p`, let `g` be integral at every place where
the finite adele `z` is integral, and let `D = g⁻¹ - 1`. Unless `g` is integral with every
entry `z * D i j` integral, the Weil matrix coefficient at `g` of `F`, the vacuum translated by
`z • x`, is `0`. -/
lemma weilMatrixCoeff_finHeisenbergOp_eq_zero {m : Type} [Fintype m] [DecidableEq m]
    {b : AutChar E} {x : Matrix m n (𝔸f E)} {ρ : n ↪ m} (hρ : ∀ i : n, x (ρ i) = Pi.single i 1)
    {z : 𝔸f E} {g : Gf E n} (hg : g ∈ localLevel n {w : FinPlace E | 1 < v (z w)}ᶜ)
    {F : 𝒮 ((stdSpace E n).hom (stdSpace E m))}
    (hF_def : F = finHeisenbergOp ((stdSpace E n).hom (stdSpace E m)) (matrixToVec (z • x))
      (vacElem ((stdSpace E n).hom (stdSpace E m))))
    {D : Matrix n n (𝔸f E)} (hD_def : D = g⁻¹.val.val - 1)
    (hg_not : ¬(g ∈ stdLevel E n ∧ ∀ i j : n, z * D i j ∈ Ô E)) :
    weilMatrixCoeff b F F g = 0 := by
  -- The coefficient at `g` is an average over integral `u` of terms that vanish unless
  -- `z • x * (g⁻¹ - 1) + u * g⁻¹` is integral, and that forces `g` and `z • D` to be integral.
  subst hF_def
  have hD : (g.val.val)⁻¹ = D + 1 := by simp [hD_def]
  -- Write `ω(g) vacElem` through the projection on vacua (`omega_vacElem`) and translate both
  -- vectors by `-z • x`, so that the left one is the vacuum.
  -- The point of the product group is `((1, g), 1, 1)`, the form that `onHom_fin` takes.
  have h_pt : (((1, g), 1) : G E (1 : n → ℤˣ) × G E (1 : m → ℤˣ)) = ((1, g), 1, 1) := rfl
  rw [weilMatrixCoeff, pairWeil_apply, h_pt, onHom_fin, omega_finHeisenbergOp, omega_vacElem,
    ← dataInner_finHeisenbergOp _ (-matrixToVec (z • x))]
  simp [finHeisenbergOp_finHeisenbergOp, Prod.mk_one_one, onHom_snd, mulVec_smul]
  -- `simp` leaves a product of scalars and an inner product; it is enough that the last vanishes:
  -- the inner product of the vacuum with a translate of `ω(g) P ω(g⁻¹)` of the vacuum.
  refine .inr (.inr (.inr ?_))
  show dataInner _ (vacElem _)
      (finHeisenbergOp _ (-(z • matrixToVec x) + _) (ω _ _ (projOn _ univ (ω _ _ (vacElem _))))) = 0
  -- The inner projection is a mean over integral `u`, so it is enough that each term vanishes
  -- (`map_projOn_eq_const`). The projection that fixes the left vacuum, moved to the right, kills
  -- translates of the vacuum by vectors that are not integral.
  rw [← projOn_vacElem (S := ⊤), dataInner_projOn]
  -- The three operators applied in turn are one composite `L`, the form of `map_projOn_eq_const`.
  rw [← ContinuousLinearMap.comp_apply (finHeisenbergOp _ _),
    ← ContinuousLinearMap.comp_apply (projOn _ ⊤),
    map_projOn_eq_const _ (projOn _ ⊤ ∘L finHeisenbergOp _ _ ∘L _) (c := 0), map_zero]
  simp [rep_apply_apply, stdLattice.mem_stdLattice, onHom_snd, Prod.mk_one_one,
    finHeisenbergOp_finHeisenbergOp, matrixToVec, projOn_finHeisenbergOp, mem_integralBox]
  show ∀ u : m × n → 𝔸f E, (∀ (a : m) (b : n), u (a, b) ∈ Ô E) →
    (∀ (a : m) (b : n),
      -(z * x a b) +
          z * (kroneckerMap (fun y₁ y₂ ↦ y₁ * y₂) 1 (g.val.val)⁻¹ᵀ *ᵥ matrixToVec x) (a, b) +
        (kroneckerMap (fun y₁ y₂ ↦ y₁ * y₂) 1 (g.val.val)⁻¹ᵀ *ᵥ u) (a, b) ∈ Ô E) → _
  intro u hu h_int
  -- The condition at row `ρ p`, where `x` has the unit vector at `p`.
  replace h_int (p j : n) : z * D p j + ∑ k : n, u (ρ p, k) * D k j ∈ Ô E := by
    simpa [hρ, hD, hu, mulVec_eq_sum, sum_prod_type, mul_add, ← add_assoc, Pi.single_apply,
      matrixToVec, Matrix.one_apply, Finset.sum_add_distrib,
        add_mem_cancel_right] using h_int (ρ p) j
  -- `D` is integral, since `g⁻¹` is integral wherever `z` is
  have hD_int (i j : n) : D i j ∈ Ô E :=
    mem_Ô_of_mul_add_sum_mem_Ô (u := fun p k ↦ u (ρ p, k)) hg hD_def (fun p k ↦ hu (ρ p) k)
      h_int i j
  have hzD (i j : n) : z * D i j ∈ Ô E := by
    simpa (disch := simp [hu, hD_int, mul_mem, sum_mem]) [add_mem_cancel_right] using h_int i j
  have hg_int : g ∈ stdLevel E n := inv_mem_iff.mp <| mem_stdLevel.mpr <| by
    simp [hD, hD_int, Matrix.one_apply, ite_mem, add_mem_cancel_right]
  exact absurd ⟨hg_int, hzD⟩ hg_not

/-- Let `H` be an open subgroup of `Gf E n`, let `b` be a character of `U(1)` of weight `c` with
trivial tame part, and let `2 * card n ≤ card m`. Then there exist a set `S` of finite places
avoiding every `w` with `maxCompactAt n w ≤ H`, a Schwartz datum `F` on
`Hom(stdSpace E n, stdSpace E m)`, a level `J ≤ H` and a number `mass` such that `F` is sharp for
`b`, `S` and `J` (`IsSharp`). Sharpness means: `⟨F, F⟩ ≠ 0`; `F` lies in the finite part and is a
vacuum off `S` (fixed by the projection `projOn` on vacua at every set of places disjoint from `S`)
and clean (true here as all signs of the standard spaces are `1`); at finite points `g` integral off
`S`, the coefficient `⟨F, ω(g) F⟩` of the Weil action `ω` (built from `b`) is `⟨F, F⟩` on
`J ⊓ stdLevel E n` and zero elsewhere, where `stdLevel E n` is the stabiliser `K₀` of `Ô ^ n`; and
`mass` is the quotient of `⟨F, F⟩` by the index `[K₀ : J ⊓ K₀]`. -/
lemma exists_isSharp_of_two_mul_card_le {m : Type} [Fintype m] [DecidableEq m]
    {H : Subgroup (Gf E n)}
    (hH : IsOpen H.carrier) {b : AutChar E} {c : InfinitePlace E → ℤ} (hb : b.HasWeight c 1)
    (h_rank : 2 * card n ≤ card m) :
    ∃ S : Set (FinPlace E),
      (∀ w : FinPlace E, maxCompactAt n w ≤ H → w ∉ S) ∧
      ∃ F : 𝒮 ((stdSpace E n).hom (stdSpace E m)), ∃ J ≤ H, ∃ mass : ℂ,
        IsSharp (S := stdSpace E n) (T := stdSpace E m) b S F J mass := by
  classical
  -- The datum is the vacuum translated by `z • x`, with `x` an integral isotropic frame and `z`
  -- the inverse of a level `N` at the bad places `B` of `H` and their conjugates, zero elsewhere.
  -- `J` is its stabiliser in `H`, and `S` the set of places where `z` is not integral.
  -- The rows `ρ i` of `x` form the identity matrix.
  obtain ⟨x, hx_int, hx_iso, ρ, hρ⟩ := exists_integral_isotropic_frame (E := E) h_rank
  -- `H` contains the integral elements that are trivial at `B`, and those congruent to `1` mod `N`.
  obtain ⟨B, hB, hB_off⟩ := exists_inf_trivialOn_le hH
  obtain ⟨N, hN, hN_cong⟩ := exists_principalLevel_subset (hH.mem_nhds H.one_mem)
  let z : 𝔸f E := (N : E)⁻¹ • idem (SetLike.coe B).conjClosure
  let S : Set (FinPlace E) := {w | 1 < v (z w)}
  let F : 𝒮 ((stdSpace E n).hom (stdSpace E m)) :=
    finHeisenbergOp _ (matrixToVec (z • x)) (vacElem _)
  let J : Subgroup (Gf E n) := H ⊓ (MulAction.stabilizer _ F).comap
    ((pairWeil (stdSpace E n) (stdSpace E m) 1 b).comp
      (.prod (.inr (GInf E 1) (Gf E n)) 1)).toHomUnits
  -- Only the fields `vacuum_off` and `weilMatrixCoeff_eq` of `IsSharp` need an argument. Where
  -- `H` contains the maximal compact subgroup, `w` is not in `B`, so `z` is `0` there.
  refine ⟨S, fun w hw ↦ by simp [hB w hw, S, z, smul_def], F, J, inf_le_left,
    dataInner _ F F / stdLevelIndex J,
    { self_ne_zero := by simp [F, dataInner_finHeisenbergOp]
      mem_finitePart := finHeisenbergOp_mem_finitePart _ vacElem_mem_finitePart
      vacuum_off := fun A _ hA ↦ ?_
      weilMatrixCoeff_eq := fun g hg ↦ ?_
      mass_eq := rfl
      -- all signs of the standard spaces are `1`, so `F` is clean
      clean := fun _ ↦ by simp [IsClean] }⟩
  · -- Off `S` the translation is integral, so `F` is the vacuum there. The closure of `A` under
    -- conjugation is `A` together with its conjugate, and both are disjoint from `S`.
    have hz : idem A.conjClosure * z ∈ Ô E := by
      refine idem_mul_mem_Ô.mpr ?_
      rintro _ (h | h) <;> simpa [← v_star_apply, S, z] using hA.le_compl_left h
    simp [F, ← mul_assoc, hz, hx_int, matrixToVec, projOn_finHeisenbergOp, mem_integralBox, mul_mem]
  -- On `J`, which fixes `F`, the coefficient is constant.
  refine .symm (ite_eq_iff'.mpr ⟨fun hg_mem ↦ ?_, fun hg_not ↦ ?_⟩)
  · obtain ⟨⟨-, hg_fix⟩, -⟩ := hg_mem
    exact congrArg _ hg_fix.symm
  -- Off `J ⊓ stdLevel E n` it vanishes, since an integral `g` with `z • D` integral lies in `J`.
  let D : Matrix n n (𝔸f E) := g⁻¹.val.val - 1
  have hD : (g.val.val)⁻¹ = D + 1 := by simp [D]
  refine .symm (weilMatrixCoeff_finHeisenbergOp_eq_zero hρ hg rfl rfl fun ⟨hg_int, hzD⟩ ↦ ?_)
  exact hg_not
    ⟨mem_inf_stabilizer_of_integral hb hx_int hx_iso hB_off hN hN_cong z rfl hD hg_int hzD, hg_int⟩

omit [DecidableEq n] in
/-- The scalars of the theta lift at the place `w` cancel: `q_w ^ s * frobValue 1 n w`, divided by
`b.frobValue (Fin (card n + s)) w` (scalars at `w` built from powers of `√q_w` and values at a
uniformiser) and multiplied by the value at `w` of the algebraic Hecke character
`hb.toAlgebraic s s`, is `1`. Here `b` is a character of `U(1)` of weight `c`. -/
lemma frobValue_div_mul_heckeCoeff_eq_one {b : AutChar E} {c : InfinitePlace E → ℤ}
    (hb : b.HasWeight c 1) (s : ℕ) (w : FinPlace E) :
    w.q ^ s * frobValue 1 n w / b.frobValue (Fin (card n + s)) w *
      heckeCoeff (hb.toAlgebraic s s).val.fst ∅ w = 1 := by
  simp [HasWeight.toAlgebraic, frobValue, w.coe_q_eq_sq_sqrt, HeckeChar.atUniformizer, heckeCoeff,
    AutChar.spaceChar, zpow_sub₀, zpow_mul (_ : ℂ), field]
  -- What is left is a rearrangement of powers of `√q_w` and of `υ` at a uniformiser.
  ring

omit [DecidableEq n] in
/-- For `l < s`, the value at `w` of the algebraic Hecke character `hb.toAlgebraic (card n + s)
(s - l)` is `q_w ^ l * frobValue 1 n w` times that of `hb.toAlgebraic s s`. Here `b` is a character
of `U(1)` of weight `c`. -/
lemma heckeCoeff_toAlgebraic_eq {b : AutChar E} {c : InfinitePlace E → ℤ}
    (hb : b.HasWeight c 1) {s : ℕ} (w : FinPlace E) (l : Fin s) :
    heckeCoeff (hb.toAlgebraic (card n + s) (s - l)).val.fst ∅ w =
      w.q ^ (l : ℕ) * frobValue 1 n w * heckeCoeff (hb.toAlgebraic s s).val.fst ∅ w := by
  simp [HasWeight.toAlgebraic, frobValue, w.coe_q_eq_sq_sqrt, HeckeChar.atUniformizer, heckeCoeff,
    AutChar.spaceChar, zpow_add₀, zpow_sub₀, zpow_mul (_ : ℂ), field]

omit [DecidableEq n] in
/-- Let `F ≠ 0` be a form of rank `card n + s` that is spherical at the split place `w`
(`star w ≠ w`), and on which the Hecke polynomial operator at `X` acts by `qPochhammer w.q s
(frobValue 1 n w * X) * heckePolyEval n w t (r * X)`, with `qPochhammer w.q s Y` a product over
`l < s` of factors linear in `q_w ^ l * Y`, where `r = q_w ^ s * frobValue 1 n w / b.frobValue (Fin
(card n + s)) w` and `b` is a character of `U(1)` of weight `c`. Then `F` has a Hecke polynomial `Q`
at `w` (`HasHeckePolyAt`), and `Q` with its roots multiplied by the value at `w` of
`hb.toAlgebraic s s` is `heckePoly w.q (card n) t` times `∏ l < s, (X - θ l)`, where `θ l` is the
value at `w` of `hb.toAlgebraic (card n + s) (s - l)`. -/
lemma exists_hasHeckePolyAt_scaleRoots_eq {κ' : InfinitePlace E → ℕ → ℕ} {s : ℕ}
    {b : AutChar E} {c : InfinitePlace E → ℤ} (hb : b.HasWeight c 1) {w : FinPlace E}
    (hw : star w ≠ w) {t : ℕ → ℂ}
    {F : Gf E (Fin (card n + s)) → WeylIndex (Fin (card n + s)) κ' → ℂ} (hF_ne : F ≠ 0)
    (hF_sph : HasHeckePolynomial
      (rightRegular ℂ (Gf E (Fin (card n + s))) (WeylIndex (Fin (card n + s)) κ' → ℂ)) hw
      (fun X : ℂ ↦ qPochhammer w.q s (frobValue 1 n w * X) *
        heckePolyEval n w t (w.q ^ s * frobValue 1 n w / b.frobValue (Fin (card n + s)) w * X))
      F) :
    ∃ Q : ℂ[X],
      HasHeckePolyAt F w hw Q ∧
      Q.scaleRoots (heckeCoeff (hb.toAlgebraic s s).val.fst ∅ w) =
        heckePoly w.q (card n) t *
          ∏ l : Fin s, (X - C (heckeCoeff (hb.toAlgebraic (card n + s) (s - l)).val.fst ∅ w)) := by
  -- The operators `T_i` act on `F` by scalars `t' i`; these give its Hecke polynomial `Q`.
  obtain ⟨t', ht'⟩ : ∃ t' : ℕ → ℂ, ∀ i,
      heckeSplit (rightRegular ℂ (Gf E (Fin (card n + s))) (WeylIndex (Fin (card n + s)) κ' → ℂ))
        hw i F = t' i • F :=
    (exists_heckeSplit_eq_smul _).imp fun _ h_all ↦ h_all F hF_sph
  obtain ⟨hF_spherical, hF_eigval⟩ := hF_sph
  have hF_eig : HasHeckePolyAt F w hw (heckePoly w.q (card (Fin (card n + s))) t') :=
    ⟨hF_spherical, t', rfl, ht'⟩
  -- Two expressions for the eigenvalue of the Hecke polynomial on `F ≠ 0`.
  have h_eigval (X : ℂ) : heckePolyEval (Fin (card n + s)) w t' X =
      heckePolyEval n w t (w.q ^ s * frobValue 1 n w / b.frobValue (Fin (card n + s)) w * X) *
        qPochhammer w.q s (frobValue 1 n w * X) := by
    obtain ⟨-, hF_eigval'⟩ := hasHeckePolynomial_of_heckeSplit hF_spherical ht'
    rw [mul_comm, ← smul_left_inj hF_ne, ← hF_eigval X]
    exact (hF_eigval' X).symm
  refine ⟨_, hF_eig, ?_⟩
  -- The constants of `hasHeckePolynomial_formLift` are values of the algebraic characters.
  exact scaleRoots_heckePoly_eq w
    (fun l ↦ heckeCoeff (hb.toAlgebraic (card n + s) (s - l)).val.fst ∅ w)
    (hF_eig.isMonicOfDegree hF_ne).natDegree_eq h_eigval
    (frobValue_div_mul_heckeCoeff_eq_one hb s w) (heckeCoeff_toAlgebraic_eq hb w)

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.AllRanks
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.AlgHeckeChar end GRHReadable.New.AlgHeckeChar
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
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

section SphericalAllRanks

open _root_.GRHReadable.New _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Filter _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.AlgHeckeChar _root_.GRHReadable.New.AutChar _root_.Metric _root_.Units _root_.NumberField.Units
open scoped _root_.Classical

/-- Let `r` be continuous with non-degenerate trace form, and let its trace be that of `ρ` minus the
traces of the one-dimensional representations `χ l`. Let `ρ` and every `χ l` be continuous and
unramified or crystalline at `A`, with jumps `J + ∑ l, j l` for `ρ` and `j l` for `χ l`. Then `r` is
unramified or crystalline at `A` and has the jumps `J`. Moreover, every polynomial `P` that kills
`s` at `A` for `ρ` and for every `χ l` kills it for `r` (`PolyKillsAt`: `P(r s) = 0` if ℓ is a unit
at `A`, and otherwise `P` kills the Weil pairs of `s` along each local datum at `A`). -/
lemma New.GaloisRep.isGoodAt_hasJumpsAt_of_trace_eq_sub {ℓ : ℕ} {E n m T : Type} [ThePrime ℓ]
    [PadicIso ℓ]
    [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype T] {r : GalRep ℓ E n} {ρ : GalRep ℓ E m} {χ : T → GalRep ℓ E (Fin 1)}
    {A : ClosurePlace} {J : (E →+* ℂ) → Multiset ℤ} {j : T → (E →+* ℂ) → Multiset ℤ}
    (hr : Continuous r) (hr_nondeg : IsTraceNondeg r)
    (htr : ∀ g : Gal(Ω/E), (r g).val.trace = (ρ g).val.trace - ∑ l : T, (χ l g).val.trace)
    (hρ_cont : Continuous ρ) (hρ_good : IsGoodAt ρ A) (hρ_jumps : HasJumpsAt ρ A (J + ∑ l : T, j l))
    (hχ_cont : ∀ l : T, Continuous (χ l)) (hχ_good : ∀ l : T, IsGoodAt (χ l) A)
    (hχ_jumps : ∀ l : T, HasJumpsAt (χ l) A (j l)) :
    IsGoodAt r A ∧ HasJumpsAt r A J ∧
    ∀ (s : Gal(Ω/E)) (P : (PadicAlgCl ℓ)[X]), PolyKillsAt ρ A s P →
      (∀ l : T, PolyKillsAt (χ l) A s P) → PolyKillsAt r A s P := by
  -- `r` is the trace limit (`IsTraceLimit`) of the constant family `σ` of `ρ` and the `χ l`, with
  -- coefficients `a` equal to `1` and `-1`. The index type is `Option T`, with `none` for `ρ`; the
  -- filter `pure ()` makes the limits equalities.
  let a : Option T → PadicAlgCl ℓ := Option.elim' 1 (-1)
  let σ : Option T → Period.PadicRep Gal(Ω/E) ℓ := Option.elim' ⟨ρ⟩ fun l ↦ ⟨χ l⟩
  have hσ_jumps : ∀ i : Option T, HasJumpsAt (σ i).rep A (Option.elim' (J + ∑ l : T, j l) j i) :=
    Option.forall.mpr ⟨hρ_jumps, hχ_jumps⟩
  have h_limit : IsTraceLimit r A (pure ()) (fun _ ↦ a) fun _ ↦ σ :=
    { continuous_limit := hr
      isTraceNondeg := hr_nondeg
      continuous_approx := fun _ ↦ Option.forall.mpr ⟨hρ_cont, hχ_cont⟩
      isGoodAt_approx := fun _ ↦ Option.forall.mpr ⟨hρ_good, hχ_good⟩
      finite_or_hasJumpsAt := .inl inferInstance
      tendstoUniformly_trace := by simp +instances [tendstoUniformly_iff, htr, a, σ] }
  refine ⟨h_limit.isGoodAt, h_limit.jumpsRelAt (fun _ ↦ hσ_jumps) ?_, fun s P hρ_kill hχ_kill ↦ ?_⟩
  · -- The count of a jump in `J` is its count in `J + ∑ l, j l` minus its counts in the `j l`.
    simp +contextual [eq_comm, Multiset.count_sum', a]
  · -- All members of the family are killed by the same polynomial `P`.
    refine h_limit.polyKillsAt (n := P.natDegree + 1) (Q := fun _ _ ↦ P) (Nat.lt_add_one _)
      (fun _ _ ↦ Nat.lt_add_one _) (fun _ ↦ Option.forall.mpr ⟨hρ_kill, hχ_kill⟩) fun d ↦ ?_
    simp +instances [tendstoUniformly_iff, htr, mul_sub, mul_sum, a, σ]

end SphericalAllRanks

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

section

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]

/-- The isomorphism `ιℓ` takes the image in `ℂ` of an element of `EllAdicIntegers` to its image in
`ℚ̄_ℓ`. -/
lemma iota_ell_algebraMap (a : EllAdicIntegers) :
    ιℓ (algebraMap EllAdicIntegers ℂ a) = algebraMap EllAdicIntegers (PadicAlgCl ℓ) a :=
  ιℓ.right_inv _

/-- The `New.Patching.EllAdicIntegers`-algebra of complex-linear endomorphisms of W that map the
submodule M into itself. -/
def endPreserving {W : Type*} [AddCommGroup W] [Module ℂ W] [Module EllAdicIntegers W]
    [IsScalarTower EllAdicIntegers ℂ W] (M : Submodule EllAdicIntegers W) :
    Subalgebra EllAdicIntegers (Module.End ℂ W) where
  carrier := {T : Module.End ℂ W | ∀ f ∈ M, T f ∈ M}
  mul_mem' := by aesop
  add_mem' := by aesop
  algebraMap_mem' := by aesop

variable {E n : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] {V : Space E n 1} {κ : Weight E}

/-! ### Local eigenspaces and isotypic spaces -/

/-- The `New.Patching.EllAdicIntegers`-algebra of operators on forms generated by the right
translations by elements of G_f supported at w and w̄. -/
def localGroupAlgebra (w : FinPlace E) : Subalgebra EllAdicIntegers (V.forms κ →ₗ[ℂ] V.forms κ) :=
  adjoin EllAdicIntegers (V.formTranslation κ '' supportedOn n {w})

variable (V κ)

variable {V κ} {S : Finset (FinPlace E)} {a : V.forms κ →ₗ[ℂ] V.forms κ} {f : V.forms κ}
  {v w : FinPlace E} {t : ℕ → ℂ} (x : Isotypic V κ)

/-- An isotypic space `x` is cut out by some system `t` of Hecke eigenvalues: a form lies in `x`
exactly when it lies in `eigenformsAt V κ w (t w)` at all but finitely many places `w`. -/
lemma Isotypic.exists_heckeEigenvalues :
    ∃ t : FinPlace E → ℕ → ℂ, ∀ f : V.forms κ,
      f ∈ x.val ↔ ∀ᶠ w : FinPlace E in cofinite, f ∈ eigenformsAt V κ w (t w) :=
  x.prop

/-- A chosen system of Hecke eigenvalues, one sequence for each finite place, whose isotypic
space is x (`Isotypic.exists_heckeEigenvalues`). -/
abbrev Isotypic.heckeEigenvalues : FinPlace E → ℕ → ℂ := x.exists_heckeEigenvalues.choose

/-- The Hecke polynomial `heckePoly w.q (card n)` of the chosen eigenvalues of the isotypic space x
at w. -/
abbrev Isotypic.heckePolyAt (w : FinPlace E) : Polynomial ℂ :=
  heckePoly w.q (card n) (x.heckeEigenvalues w)

/-- A chosen representation `Gal(Ω/E) → GL_n(ℚ̄_ℓ)` attached to the Hecke polynomials of the
isotypic space x; arbitrary if none exists. -/
def Isotypic.galRep [Algebra E Ω] : Gal(Ω/E) →* GL n (PadicAlgCl ℓ) :=
  Classical.epsilon (Attached (n := n) x.heckePolyAt)

end

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] {V : Space E n 1} {κ : Weight E}
  {S : Finset (FinPlace E)} {a : V.forms κ →ₗ[ℂ] V.forms κ} {f : V.forms κ} {v w : FinPlace E}
  {t : ℕ → ℂ} {x : Isotypic V κ}

/-- Let `w` be split and let `θ` map a group `G` to `GL_n` of the local field at `w`. For a
subgroup `K` and a set `s` of `G`, the Hecke operator of the indicator of `s`, for the translations
through `θ` and `ofSplitPlace hw`, lies in the algebra `localGroupAlgebra w`. -/
lemma heckeFun_mem_localGroupAlgebra {G : Type*} [Group G] (hw : w.IsSplit)
    (θ : G →* GL n (LocField w)) {K : Subgroup G} {s : Set G} :
    heckeFun (((V.formTranslation κ).comp (ofSplitPlace hw)).comp θ) K (indicator s 1) ∈
      localGroupAlgebra w := by
  -- The Hecke operator is a sum of translations by elements of the range of `ofSplitPlace hw`,
  -- which is `supportedOn n {w}`.
  refine finsum_induction _ (zero_mem _) (fun _ _ ↦ add_mem) fun q ↦ ?_
  by_cases hq : q.out ∈ s
  · -- the term is the translation by an element of the range of `ofSplitPlace hw`, a generator
    have h_gen : V.formTranslation κ (ofSplitPlace hw (θ q.out)) ∈ localGroupAlgebra w :=
      subset_adjoin ⟨_, ofSplitPlace_mem_supportedOn hw (θ q.out), rfl⟩
    simpa [hq] using h_gen
  · simp [hq]

lemma mem_eigenformsAt_iff : f ∈ eigenformsAt V κ w t ↔ ∀ hw : w.IsSplit,
    f ∈ sphericalAt (V.formTranslation κ) w ∧
      ∀ j : ℕ, heckeSplit (V.formTranslation κ) hw j f = t j • f := by
  simp only [eigenformsAt, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_eqLocus,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- A form in `eigenformsAt V κ w t`, for a split place `w`, has the Hecke polynomial
`heckePoly w.q (card n) t` at `w`. -/
lemma hasHeckePolyAt_of_mem_eigenformsAt (hf_mem : f ∈ eigenformsAt V κ w t) (hw : star w ≠ w) :
    HasHeckePolyAt f.val w hw (heckePoly w.q (card n) t) := by
  -- At the split place `w`, `hf_mem` says that `f` is spherical and that `T_{w,j} f = t j • f`.
  obtain ⟨hf_sph, hf_eig⟩ := mem_eigenformsAt_iff.mp hf_mem hw
  exact (hasHeckePolyAt_iff hw).mpr ⟨hf_sph, t, rfl, hf_eig⟩

/-- A form lies in the isotypic space `x` exactly when, at all but finitely many places `w`, it lies
in `eigenformsAt V κ w` for the chosen eigenvalues `x.heckeEigenvalues w`. -/
lemma Isotypic.mem_iff_eventually :
    f ∈ x.val ↔ ∀ᶠ w : FinPlace E in cofinite, f ∈ eigenformsAt V κ w (x.heckeEigenvalues w) :=
  x.exists_heckeEigenvalues.choose_spec f

/-- A nonzero form `f` in the isotypic space `x` is an eigenform for the Hecke polynomials
`x.heckePolyAt`. The hypothesis `HasPrimitiveRoot5040 E` (`E` contains a primitive 5040th root of
unity) makes every place of prime norm split. -/
lemma Isotypic.isEigenform [HasPrimitiveRoot5040 E] (hf : f ∈ x.val) (hf_ne : f ≠ 0) :
    IsEigenform f.val x.heckePolyAt := by
  exact ⟨by simpa using hf_ne, (mem_iff_eventually.mp hf).mono fun w hf_w hq_prime ↦
    ⟨isSplit_of_q_prime hq_prime, hasHeckePolyAt_of_mem_eigenformsAt hf_w _⟩⟩

/-- A nonzero form of maximal level off `S` that has Hecke polynomial `P w` at every split `w` with
`w, w̄ ∉ S` lies in some isotypic space. -/
lemma exists_isotypic_of_isSphericalOff {P : FinPlace E → Polynomial ℂ}
    (hf_sph : IsSphericalOff S f.val P) :
    ∃ x : Isotypic V κ, f ∈ x.val ∧ f ≠ 0 := by
  obtain ⟨hf_ne, -, h_eig⟩ := hf_sph
  -- `t w j` is the eigenvalue of `T_{w,j}` on `f`
  have h_sph_eig : ∀ (w : FinPlace E) (hw : star w ≠ w), w ∉ S → star w ∉ S →
      f ∈ sphericalAt (V.formTranslation κ) w ∧ ∃ t : ℕ → ℂ, P w = heckePoly w.q (card n) t ∧
        ∀ j : ℕ, heckeSplit (V.formTranslation κ) hw j f = t j • f :=
    fun w hw hwS hwS' ↦ (hasHeckePolyAt_iff hw).mp (h_eig w hw hwS hwS')
  choose! h_sph t h_poly h_val using h_sph_eig
  have h_ev : ∀ᶠ w in cofinite, f ∈ eigenformsAt V κ w (t w) := by
    filter_upwards [eventually_notMem_star_notMem 1 S] with w ⟨hwS, hwS', _⟩
    exact mem_eigenformsAt_iff.mpr fun hw_split ↦
      ⟨h_sph w hw_split hwS hwS', h_val w hw_split hwS hwS'⟩
  -- the forms with the eigenvalues `t w` at almost all `w` make up a subspace
  let U : Submodule ℂ (V.forms κ) :=
    .ofLinearComb {g : V.forms κ | ∀ᶠ w in cofinite, g ∈ eigenformsAt V κ w (t w)} ⟨0, by simp⟩
      fun g₁ hg₁ g₂ hg₂ c₁ c₂ ↦ (hg₁.out.and hg₂.out).mono fun _ ⟨hw₁, hw₂⟩ ↦
        add_mem (smul_mem _ c₁ hw₁) (smul_mem _ c₂ hw₂)
  exact ⟨⟨U, t, fun _ ↦ .rfl⟩, h_ev, by simpa using hf_ne⟩

/-! ### Independence and the attached Galois representation -/

/-- Let `s` be a set of isotypic subspaces of `V.forms κ`, where an isotypic subspace is one given
by a system of Hecke eigenvalues at all finite places: it consists of the forms that are eigenforms
with those eigenvalues at all but finitely many places. Then these subspaces are independent, so
their sum is direct. -/
lemma Isotypic.iSupIndep_val {s : Set (Isotypic V κ)} : iSupIndep fun x : s ↦ x.val.val := by
  -- Let a finite sum of forms `φ x ∈ x` vanish. At almost all places every `φ x` is an eigenform
  -- with the eigenvalues chosen for `x`. The joint eigenspaces of the Hecke operators at these
  -- places are independent, and the eigenvalues at these places determine `x`.
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr fun s' φ hφ_mem ↦ ?_
  let Good (w : FinPlace E) : Prop :=
    ∀ x ∈ s', φ x ∈ eigenformsAt V κ w (x.val.heckeEigenvalues w)
  have good_ev : ∀ᶠ w in cofinite, Good w :=
    s'.eventually_all.mpr fun x hx ↦ mem_iff_eventually.mp (hφ_mem x hx)
  -- `W`: the split places where every `φ x` lies in the chosen eigenspaces of `x`
  let W : Type := {w : FinPlace E // star w ≠ w ∧ Good w}
  let T (w : W) (j : ℕ) : Module.End ℂ (V.forms κ) :=
    heckeSplit (V.formTranslation κ) w.prop.left j
  have joint_indep : iSupIndep fun t : W → ℕ → ℂ ↦ ⨅ w, ⨅ j, (T w j).eigenspace (t w j) :=
    .iInf (fun (w : W) (t : ℕ → ℂ) ↦ ⨅ j, (T w j).eigenspace (t j)) fun w ↦
      .iInf (fun j ↦ (T w j).eigenspace) fun j ↦ (T w j).eigenspaces_iSupIndep
  let eigenvalues (x : s) (w : W) : ℕ → ℂ := x.val.heckeEigenvalues w.val
  -- the eigenvalues at the places of `W`, that is at almost all split places, determine `x`
  have h_inj : eigenvalues.Injective := by
    intro x y hxy
    have h_ev : ∀ᶠ w in cofinite,
        eigenformsAt V κ w (x.val.heckeEigenvalues w) =
          eigenformsAt V κ w (y.val.heckeEigenvalues w) := by
      refine good_ev.mono fun w hw ↦ iInf_congr fun hw_split ↦ ?_
      have h_eq : x.val.heckeEigenvalues w = y.val.heckeEigenvalues w :=
        congrFun hxy ⟨w, hw_split, hw⟩
      rw [h_eq]
    refine Subtype.ext (Subtype.ext (Submodule.ext fun g ↦ ?_))
    simp only [mem_iff_eventually]
    exact eventually_congr (h_ev.mono fun w hw ↦ by rw [hw])
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (joint_indep.comp h_inj) s' φ ?_
  -- each `φ x` lies in the joint eigenspace of the `T_{w,j}` for the eigenvalues of `x`
  intro x hx
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Function.comp_apply]
  rintro ⟨w, hw_split, hw_good⟩
  exact (mem_eigenformsAt_iff.mp (hw_good x hx) hw_split).right

/-- If some representation is attached to the Hecke polynomials of the isotypic space `x`, then
the chosen `x.galRep` is attached to them. -/
lemma Isotypic.attached_galRep_of_exists [Algebra E Ω]
    (h_exists : ∃ r : GalRep ℓ E n, Attached x.heckePolyAt r) :
    Attached x.heckePolyAt x.galRep :=
  Classical.epsilon_spec h_exists

end New.Patching

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.TaylorWiles
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-- The place `w j` of `Q`: the finite place of its Frobenius datum with index `j`. -/
abbrev TaylorWilesPlaces.place {E : Type} [Field E] [NumberField E] [IsCMField E]
    {m : ℕ} [Algebra E Ω] (Q : TaylorWilesPlaces E J m) (j : J) :
    FinPlace E :=
  (Q.frobData j).place

/-! ### The base level and deeper levels -/

variable {V κ m} {D : BaseLevel V κ m} (L : J → FinPlace E)

namespace BaseLevel

/-- Integral forms: the `New.Patching.EllAdicIntegers`-module of forms whose values at all points g
integral above ℓ (the components of g at the places above ℓ lie in the local level) have coordinates
that ιℓ sends to ℓ-adic integers. -/
def ellIntegralForms [ThePrime ℓ] [PadicIso ℓ] : Submodule EllAdicIntegers (V.forms κ) where
  carrier :=
    {f : ↥(V.forms κ) |
      ∀ g ∈ integralAbove n ℓ, ∀ i : WeylIndex n κ.1, ιℓ (f.1 g i) ∈ valuation.integer}
  add_mem' := by simp_all [add_mem]
  zero_mem' := by simp
  -- `ιℓ` sends the image of `c` in `ℂ` back to `c`, an `ℓ`-adic integer
  smul_mem' c f hf g hg i := by
    have h_val :
        ιℓ ((c • f).1 g i) = algebraMap EllAdicIntegers (PadicAlgCl ℓ) c * ιℓ (f.1 g i) := by
      simp [smul_def, iota_ell_algebraMap]
    rw [h_val]
    exact mul_mem c.2 (hf g hg i)

/-- For a finite place `w` not above `ℓ`, the operators generated by the translations supported at
`w` and `w̄` keep the integral forms. -/
lemma localGroupAlgebra_le_endPreserving [ThePrime ℓ] [PadicIso ℓ] {w : FinPlace E}
    (hw : ↑ℓ ∉ w.asIdeal) :
    localGroupAlgebra w ≤ endPreserving (W := V.forms κ) ellIntegralForms := by
  refine adjoin_le ?_
  rintro _ ⟨a, ha, rfl⟩ f hf g hg i
  have h_ne (v : FinPlace E) (hv : ↑ℓ ∈ v.asIdeal) : v ≠ w := by
    rintro rfl
    exact hw hv
  -- `a` has component `1` at the places above `ℓ`, which differ from `w` and `star w`.
  have h_a_one (v : FinPlace E) (hv : ↑ℓ ∈ v.asIdeal) : a.atPlace v = 1 := by
    have hv_star : ↑ℓ ∈ (star v).asIdeal := by rwa [mem_star_place, star_natCast]
    exact mem_supportedOn.mp ha v (h_ne v hv) (h_ne (star v) hv_star)
  have h_mul : g * a ∈ integralAbove n ℓ := by
    refine mem_localLevel.mpr fun v hv ↦ ?_
    rw [map_mul, h_a_one v hv, mul_one]
    exact mem_localLevel.mp hg v hv
  exact hf (g * a) h_mul i

/-- The places off the level `L`: (a) neither `w` nor its conjugate is in `D.places`, and `w` is not
above `ℓ`; (b) for each system `x` of level `L`, the forms of `x` in `D.formsOfLevel L` lie in
`eigenformsAt V κ w (t w)`, where `t = x.heckeEigenvalues` is the chosen system of eigenvalues that
defines `x`. If `w` splits, (b) says that these forms are spherical at `w` with Hecke eigenvalues
`t w`; otherwise it is no condition. -/
def IsOffLevel [ThePrime ℓ] (w : FinPlace E) : Prop :=
  -- (a) `w` and its conjugate are off `D.places`, and `w` is not above `ℓ`
  w ∉ D.places ∧
  star w ∉ D.places ∧
  ↑ℓ ∉ w.asIdeal ∧
  -- (b) the forms of level `L` in each system have its eigenvalues at `w`
  ∀ x ∈ D.Eigensystem L, x.val ⊓ D.formsOfLevel L ≤ eigenformsAt V κ w (x.heckeEigenvalues w)

/-- An element `k` with component `1` at the places of `D.places` acts through `D.repOff`, the
action through the components off `D.places` and its conjugates, as the plain translation by `k`. -/
lemma repOff_eq_of_mem_trivialOn (k : Gf E n) (hk : k ∈ trivialOn n D.places) :
    D.repOff k = V.formTranslation κ k := by
  -- Cutting off the components at `D.places` and its conjugates leaves `k` unchanged.
  have h_cut : componentOn n (.conjClosure D.places)ᶜ k = k :=
    Gf.ext fun w ↦ by simp_all [← supportedOn_compl]
  rw [repOff, MonoidHom.comp_apply, h_cut]

/-- The `New.Patching.EllAdicIntegers`-algebra of ℂ-linear endomorphisms of the space of forms
`New.Patching.BaseLevel.formsOfLevel` that preserve its integral forms. -/
abbrev integralEnd [ThePrime ℓ] [PadicIso ℓ] : Subalgebra EllAdicIntegers (D.FormEnd L) :=
  endPreserving (ellIntegralForms.comap ((formsOfLevel L).subtype.restrictScalars EllAdicIntegers))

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

namespace New.Patching.BaseLevel

open _root_.NumberField _root_.Module _root_.Filter _root_.LinearMap _root_.Submodule _root_.GRHReadable.New.Gf _root_.DFinsupp

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E : Type} [Field E] [CMType E] {n : Type} [Fintype n] [DecidableEq n]
  {V : Space E n 1} {κ : Weight E} {c : ℕ} {D : BaseLevel (n := n) V κ c} {J : Type} [Finite J]
  {L : J → FinPlace E} (t : D.Eigensystem L → PadicAlgCl ℓ)

/-- A finitely generated space `U` of forms inside an isotypic space `x` lies in
`eigenformsAt V κ w (x.heckeEigenvalues w)` for almost every finite place `w`: its forms are
eigenforms at `w` with the eigenvalues of `x`. -/
lemma _root_.GRHReadable.New.Patching.Isotypic.eventually_le_eigenformsAt_of_fg (x : Isotypic V κ)
    (U : Submodule ℂ (V.forms κ)) (hU : U.FG) :
    U ≤ x.val → ∀ᶠ w : FinPlace E in cofinite, U ≤ eigenformsAt V κ w (x.heckeEigenvalues w) := by
  -- Each generator is such an eigenform at almost every place, and so is a finite sum.
  refine fg_induction
    (motive := fun U _ ↦
      U ≤ x.val → ∀ᶠ w : FinPlace E in cofinite, U ≤ eigenformsAt V κ w (x.heckeEigenvalues w))
    ?_ ?_ U hU
  · intro f h_le
    filter_upwards [Isotypic.mem_iff_eventually.mp (h_le (mem_span_singleton_self f))] with w hw
    exact (span_singleton_le_iff_mem f _).mpr hw
  · intro U₁ U₂ hU₁ hU₂ ih₁ ih₂ h_le
    filter_upwards [ih₁ (le_sup_left.trans h_le), ih₂ (le_sup_right.trans h_le)] with w h₁ h₂
    exact sup_le h₁ h₂

/-! ### Functions on systems as operators -/

omit [Finite J] in
/-- On the isotypic space of a system `x`, the operator `diagOp t` is the scalar `ιℓ⁻¹ (t x)`. -/
lemma diagOp_apply (x : Eigensystem L) {f : ↥(V.forms κ)} (hf : f ∈ (x : Isotypic V κ).val) :
    diagOp t f = ιℓ.symm (t x) • f := by
  classical
  -- The isotypic spaces are independent, so the sum map is injective and its left inverse sends
  -- `f` to the family supported at `x`.
  have h_inv :
      (lsum ℕ fun y : D.Eigensystem L ↦ (y : Isotypic V κ).val.subtype).leftInverse f =
        .single x ⟨f, hf⟩ := by
    simpa using
      leftInverse_apply_of_inj (ker_eq_bot.mpr Isotypic.iSupIndep_val.dfinsupp_lsum_injective)
        (.single x ⟨f, hf⟩)
  simp [diagOp, h_inv]

/-! ### The Hecke algebra -/

end New.Patching.BaseLevel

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

/-- The isomorphism ∏_j GL_N(k_{w_j}) ≅ ∏_j GL_n(k_{w_j}), N = |n|, that relabels rows and
columns along a chosen ordering of the index set n. -/
abbrev reindexResidueGL {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω]
    (Q : TaylorWilesPlaces E J (ℓ ^ ν)) :
    ((j : J) → GL (Fin (card n)) (ResField (Q.place j))) ≃*
      ((j : J) → GL n (ResField (Q.place j))) :=
  MulEquiv.piCongrRight fun j ↦ (reindexGL (R := ResField (Q.place j)) (equivFin n)).symm

/-! ### Operators at one place and the action of the finite groups -/

/-- The operators at `w j`: the endomorphisms of the forms of principal level at the places
`Q.place` that keep the integral forms and agree there with an element of
`localGroupAlgebra (Q.place j)`, the `EllAdicIntegers`-combinations of translations by elements of
G_f supported at `w j` and its conjugate. -/
def localOperators : Subalgebra EllAdicIntegers (D.integralEnd Q.place) where
  carrier :=
    {a : integralEnd Q.place |
      ∃ b : localGroupAlgebra (Q.place j), ∀ y : ↥(formsOfLevel Q.place), (a.1 y).1 = b.1 y}
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, by simp [ha, hb]⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by simp [ha, hb]⟩
  algebraMap_mem' r := ⟨r • 1, by simp⟩

/-- The action of ∏_j GL_N(k_{w_j}), with k_{w_j} = `ResField (Q.place j)` and N = |n|, on forms of
principal level at the places `Q.place`: an element acts by `D.repOff` of a lift to `stdLevel E n`
(`liftResidue`), the translation by its components off `D.places` and its conjugates. It keeps the
integral forms. -/
def residueRep : (∀ j : J, GL (Fin (card n)) (ResField (Q.place j))) →* D.integralEnd Q.place :=
  -- `g` acts through its lift to `stdLevel`, as in the representation `R` on all forms of principal
  -- level
  let R := levelRep (H := ⊥) D.repOff 1 (reindexResidueGL Q).toMonoidHom (by simp)
  { toFun g :=
      ⟨(D.repOff (liftResidue ((reindexResidueGL Q).toMonoidHom g))).restrict fun y hy ↦
          -- the type `D.forms` is kept, as `D.repOff` commutes with the components at `D.places`
          ⟨D.map_mem_forms _ (fun _ ↦ Commute.map (Gf.ext (by aesop)) (V.formTranslation κ)) hy.1,
            (R g ⟨y, hy.2⟩).2⟩,
        -- integral forms are kept, as the lift is integral above `ℓ`
        fun y hy x hx ↦ hy _ (mul_mem hx (stdLevel_le_localLevel
          (componentOn_mem_stdLevel (by simp))))⟩
    map_one' := by
      ext y : 3
      exact (congrArg Subtype.val (LinearMap.congr_fun R.map_one ⟨_, y.2.2⟩) :)
    map_mul' g h := by
      ext y : 3
      exact (congrArg Subtype.val (LinearMap.congr_fun (R.map_mul g h) ⟨_, y.2.2⟩) :) }

/-! ### Auxiliary places off the level

In the results below, the hypothesis `hQ`, where it is assumed, says that every place `w j` is off
the base level: `w j` and its conjugate are not in `D.places`, `w j` is not above `ℓ`, and the forms
of base level in each system have its eigenvalues at `w j` (`New.Patching.BaseLevel.IsOffLevel`).
-/

end New.Patching.BaseLevel

end AuxPlaceOperators

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.TiedTraces
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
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

namespace New.Patching.TaylorWilesPlaces

open _root_.Valued

variable {E J : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra E Ω] {m : ℕ}

/-- A local choice at one auxiliary place `w = Q.place j`: a uniformiser `ϖ`, a unit `tameUnit` and
a logarithm `ind` on the units of the residue field, fitted to the Frobenius element `φ` and the
tame generator `γ` of the Frobenius datum `Q.frobData j`. Here `Q` is a family of places, no two
equal or conjugate, with `m ∣ q - 1` for the order `q` of each residue field. -/
structure LocalChoice (Q : TaylorWilesPlaces E J m) (j : J) where
  /-- A uniformiser that the local Artin map sends to the class of `φ`. -/
  ϖ : (LocField (Q.place j))ˣ
  /-- A unit that the local Artin map sends to the class of `γ`. -/
  tameUnit : (LocField (Q.place j))ˣ
  /-- The logarithm modulo `m` on the units of the residue field, to the base the residue of
  `tameUnit`. -/
  ind : (ResField (Q.place j))ˣ →* Multiplicative (ZMod m)
  /-- `ϖ` is a uniformiser. -/
  v_ϖ : v ϖ.1 = .exp (-1)
  /-- `tameUnit` is a unit of the ring of integers. -/
  v_tameUnit : v tameUnit.1 = 1
  /-- The Artin symbol of `ϖ` is the class of `φ`. -/
  localArtin_ϖ : localArtin Gal(Ω/E) (Q.frobData j).valuationSubring (Q.place j) ϖ =
    ⟦⟨(Q.frobData j).frob, inv_mem_iff.1 (Q.frobData j).isFrob_inv.1⟩⟧
  /-- The Artin symbol of `tameUnit` is the class of `γ`. -/
  localArtin_tameUnit : localArtin Gal(Ω/E) (Q.frobData j).valuationSubring (Q.place j) tameUnit =
    ⟦⟨(Q.frobData j).isPlaceOver.tameGenerator, (Q.frobData j).isPlaceOver.tameGenerator.2.1⟩⟧
  /-- The logarithm of the residue of `tameUnit` is `1`. -/
  ind_tameUnit : ind (residueUnit tameUnit) = .ofAdd 1

namespace LocalChoice

variable {Q : TaylorWilesPlaces E J m} {j : J} (P : Q.LocalChoice j) {N : ℕ} [NeZero N]

/-- The logarithm `ind₁ g = ind g₁₁` of the first entry, on the stabiliser in `GL_N(𝔽_w)` of the
line of the first basis vector. -/
noncomputable abbrev indLine :
    residueLineStabilizer (ResField (Q.place j)) N →* Multiplicative (ZMod m) :=
  P.ind.comp firstEntry

/-- The logarithm `indDet = ind ∘ det` on `GL_N(𝔽_w)`. -/
noncomputable abbrev indDet : GL (Fin N) (ResField (Q.place j)) →* Multiplicative (ZMod m) :=
  P.ind.comp Matrix.GeneralLinearGroup.det

/-- The element `⟨γ⟩ = diag (z, 1, …, 1)` of `GL_N(𝔽_w)`, where `z` is the residue of
`P.tameUnit`. -/
noncomputable def diamond : GL (Fin N) (ResField (Q.place j)) :=
  diagGL (Pi.mulSingle 0 (residueUnit P.tameUnit))

end LocalChoice

end New.Patching.TaylorWilesPlaces

namespace New.Patching.BaseLevel

set_option synthInstance.maxHeartbeats 200000

section BaseData

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν))

variable (D) in
/-- The action of the group `GL_n(𝔽_w)` at the auxiliary place `w = Q.place j` on the forms of
principal level. -/
noncomputable def placeRep (j : J) :
    GL (Fin (card n)) (ResField (Q.place j)) →* D.integralEnd Q.place :=
  (D.residueRep Q).comp (.mulSingle (fun i : J ↦ GL (Fin (card n)) (ResField (Q.place i))) j)

variable (D) in
/-- The action of the stabiliser of a line in `GL_n(𝔽_w)` at the auxiliary place `w = Q.place j`. -/
noncomputable def lineRep (j : J) :
    residueLineStabilizer (ResField (Q.place j)) (card n) →* D.integralEnd Q.place :=
  (D.placeRep Q j).comp (residueLineStabilizer (ResField (Q.place j)) (card n)).subtype

/-! ### The Hecke algebra: characteristic polynomials, traces and the tied relations -/
section Traces

variable {N : Isotypic V κ → GalRep ℓ E n} {L : J → FinPlace E} [V.IsStd] [WeilData E]
  {a : Gal(Ω/E) →* EllAdicIntegers}

/-- For every isotypic space `x`, the representation `N x` is the twist of the Galois representation
`x.galRep` by the character `a` with values in the ℓ-adic integers. -/
def IsGalRepTwist (N : Isotypic V κ → GalRep ℓ E n) (a : Gal(Ω/E) →* EllAdicIntegers) : Prop :=
  ∀ (x : Isotypic V κ) (g : Gal(Ω/E)),
    (N x g).val = algebraMap EllAdicIntegers (PadicAlgCl ℓ) (a g) • (x.galRep g).val

omit [Nonempty n] [V.IsStd] [WeilData E] in
lemma IsGalRepTwist.coe_apply (hN : IsGalRepTwist N a) (x : Isotypic V κ) (g : Gal(Ω/E)) :
    (N x g).val = algebraMap EllAdicIntegers (PadicAlgCl ℓ) (a g) • (x.galRep g).val :=
  hN x g

variable (N) in
/-- Two systems are congruent if the characteristic polynomials of their representations `N` agree
modulo the maximal ideal at every element of the Galois group. -/
def IsCongruent (x x' : Isotypic V κ) : Prop :=
  ∀ (g : Gal(Ω/E)) (i : ℕ), ‖(N x g).1.charpoly.coeff i - (N x' g).1.charpoly.coeff i‖ < 1

/-! ### One place: the dictionary between Galois elements and operators on forms -/

end Traces

variable (V κ) {Q} in
/-- The polynomial `p(Ũ)` in the normalised operator `Ũ = a(φ) U`, where `U` is the Hecke operator
of `diag (ϖ, 1, …, 1)` for `proIwahori` at `Q.place j`, `ϖ = P.ϖ`, and `φ` is the Frobenius
element. -/
noncomputable abbrev aevalHecke {j : J} (P : Q.LocalChoice j) (a : Gal(Ω/E) →* EllAdicIntegers)
    (p : EllAdicIntegers[X]) : Module.End ℂ (V.forms κ) :=
  aeval
    (heckeCoset (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori (diagGL (mulSingle 0 P.ϖ)))
    (p.comp (C (a (Q.frobData j).frob) * X))

end BaseData

end New.Patching.BaseLevel
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.TrianglePrimes
attribute [-instance] _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.OddPart end GRHReadable.New.OddPart
namespace GRHReadable.New.Patching end GRHReadable.New.Patching
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Taylor–Wiles places in a triangle for the even classes, with prescribed Frobenii

Auxiliary (Taylor–Wiles) places that cut down the even classes of the Tate twists, with Frobenius
data in a prescribed set.

The places are indexed by an exponent e > 0 and a test point, and are chosen one after another. Step
1 finds a new Kummer map (`New.Selmer.IsKummerMap`) and an element that the earlier maps kill and at
which the value of the new map is a given product. Step 2 gets from Chebotarev's theorem a place
whose Frobenius element has twice these values under the maps, and at which even classes take twice
their value at the test point. Step 3 applies the reciprocity law of each Kummer map at its own
place and the later ones.

Throughout, ℓ is a prime, Ω is the algebraic closure of ℚ, and E is a CM field embedded in Ω that
contains a primitive 5040-th root of unity (`New.CMFieldWithRoot5040`); F is its maximal real
subfield, and `New.Selmer.primeBelowPlus` w is the prime of F below a prime w of E.
`New.cyclotomicChar` (written cyc) is the ℓ-adic cyclotomic character; G_ν is the kernel of its
reduction `New.cyclotomicCharMod` modulo ℓ^ν, and `New.conjGal` is the conjugation of Galois
elements by complex conjugation. The letter γ denotes a Galois element that separates the exponents;
in `New.Selmer.exists_isPrimeTriangle` it generates the Galois group modulo the kernel of cyc, and
the triangle is stated for γ⁻¹.

* `New.Selmer.exists_isPrimeTriangle`: for each ν > 0 there are Taylor–Wiles places of level ℓ^ν,
  indexed by one finite ordered set, that satisfy `New.Selmer.IsPrimeTriangle` and have their
  Frobenius data in a prescribed set.

Notions from other files:
* `New.CoeffRing`: The coefficient rings: rings of integers of the finite Galois extensions of ℚ_ℓ
  inside its algebraic closure.
* `New.Selmer.evenClasses`: The even classes: cocycles c in (O/ℓ^ν)(−e), O a coefficient ring,
  unramified off ℓ and a given set of places with their conjugates, with c(`conjGal` g) = c(g), that
  vanish on the elements of trivial cyc in the decomposition groups above ℓ.
* `New.Selmer.IsNuSplitPlace`: A condition on Frobenius data (w, A, σ), which consist of w of prime
  norm, A a place of Ω above w and σ a geometric Frobenius at A: w is not above ℓ, σ fixes μ_{ℓ^ν}.
* `New.Selmer.HasKummerType`: A continuous map to ℤ/ℓ^ν, an odd homomorphism on G_ν, that
  conjugation by a multiplies by cyc(a)^(e + 1); Kummer maps of exponent e have it.
* `New.Selmer.IsKummerMap`: A Kummer map of exponent e for a finite family x of split places, off a
  finite set T of primes of F: the restriction to Gal(Ω/E) of a relation over F. It has the Kummer
  type of exponent e and is unramified off T. For a finite family w of split places above distinct
  primes of F outside T it satisfies a reciprocity law: a linear relation among the values of a
  cocycle over F at the tame generators of w, with the values of the map at the Frobenius elements
  of w as coefficients. The cocycle must satisfy local conditions at the primes above ℓ and below
  the places of x.
* `New.Selmer.IsPrimeTriangle`: Ordered places whose tame generators and Frobenius elements cut down
  the even classes one after another, up to given powers of ℓ.
* `New.mostFrobenii`: The filter of most Frobenii. A set X of data (w, A, σ) belongs to it if each
  nonempty open set of Galois elements has a nonempty open part U such that, for almost all w, X
  contains every datum with σ ∈ U.
* `New.mostFrobeniiAt`: The filter of most Frobenii near g: the same filter, refined by the
  condition that σ lies near g.

## Relation to the literature

Taylor–Wiles primes, equally many at every ℓ-power level, are chosen in triangular form by means of
a count over the real subfield, which gives reciprocity laws for even classes in Tate twists. Each
new Frobenius kills the earlier Kummer maps but not the new one, and their reciprocity laws remove
the even classes. No bound for the even classes is needed; for small ℓ congruences between the
twists cost a power of ℓ for each prime. Tame ramification governed by Frobenius in the Kummer field
of units and the inductive choice of primes at every level are known. Related work: Gras–Munnier,
Extensions cycliques T-totalement ramifiées, 1998; Hajir–Maire–Ramakrishna, Tame Z/pZ-extensions
with prescribed ramification, 2022; Taylor–Wiles, Ring-theoretic properties of certain Hecke
algebras, 1995; Darmon–Diamond–Taylor, Fermat's Last Theorem (2.19), 1995; Dotto–Thorne, Residually
reducible representations of rank 2, 2026.
-/

open _root_.GRHReadable.New _root_.GRHReadable.New.Patching _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Filter _root_.PadicInt _root_.WellFoundedLT _root_.GRHReadable.New.OddPart

/-- What is chosen at one index of the triangle: a split place of `E`, a map from `Gal(Ω/E)` to
`ℤ/ℓ^ν` (`Ω` is the algebraic closure of `ℚ`), and a finite set of primes of the real subfield that
this place and the later ones have to avoid. -/
structure New.Selmer.TriangleEntry (ℓ : ℕ) (E : Type) [ThePrime ℓ] [Field E] [CMFieldWithRoot5040 E]
    (ν : ℕ) where
  /-- The place with its Frobenius element. -/
  frobeniusDatum : FrobeniusDatum E
  /-- The place is not above `ℓ` and its Frobenius element fixes the `ℓ^ν`-th roots of unity. -/
  isNuSplitPlace : IsNuSplitPlace (ℓ := ℓ) ν frobeniusDatum
  /-- The primes to avoid. -/
  avoidedPrimes : Finset (FinPlace (NumberField.maximalRealSubfield E))
  /-- The map, a Kummer map once the entry follows earlier ones. -/
  kummerCandidate : Gal(Ω/E) → ZMod (ℓ ^ ν)
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.LocalLoss.Basic
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local loss above ℓ: main summand weights, b-places, crystalline relations and crystalline colength

This file provides the data for the bound on the loss of a lift at the places of `E` above `ℓ`
(`New.Selmer.eventually_exists_inClass_sum_dualDefect_le`). It defines the conditions on the weights
of a main summand and the unit of that bound, and studies the signs of the embeddings in a Galois
orbit that define b-places. Fix `ι : ℂ ≃ ℚ̄_ℓ` through `New.PadicIso`. For `e : E → ℚ̄_ℓ` and `g` in
`New.Gp ℓ`,
`New.Selmer.complexEmbeddingOf e g = ι⁻¹ ∘ g⁻¹ ∘ e`. `New.Selmer.cmSign σ` is `1` if `σ` belongs to
the CM type and `-1` if not.

## Main definitions and results

* `New.Selmer.crystallineLoss`, `New.Selmer.defectBound`: the crystalline loss, and the unit of the
  bound on the total loss of a lift.
* `New.Selmer.ribetCocycles.exists_graph_subrepresentation`: for an element `a` of a noetherian ring
  `O` and finitely many matrix representations `u x` of a group, a cocycle with values in `(O/aO)^d`
  that obeys every linear relation among the families `(u x g - 1)_x` comes from an equivariant map
  on a subrepresentation, given by its graph. Its domain contains the families `(u x g - 1)_x` and
  all multiples of a power of `a` (Artin–Rees).
* `New.Selmer.SummandCoordIndex`, `New.Selmer.summandRep`: the summands of a lift, namely the main
  summand and `t` powers of the inverse cyclotomic character (`New.Selmer.tateTwist`).
* `New.Selmer.crysCocyclesAt`, `New.Selmer.crysRelations`: the crystalline cocycles at `v`, and the
  union over the places `v` above `ℓ` of the linear relations that hold on them, read as relations
  on functions on the global Galois group.
* `New.Selmer.crystallineColength`: the length by which cocycles in `New.Selmer.ribetCocycles`, with
  values in `(O/ℓ^M O)^n`, can miss these relations.

Notions from other files:
* `New.Parameters`: The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a
  prime `d` with `d ≡ q₀/2 - 1 mod q₀`. For these, `P.E s = K(ζ)`, where `K = ℚ(√-d)` and `P.ζ s` is
  a root of unity of order `P.q₁ s = 3^c 2^s q₀`, `c = ⌊log₃ s⌋ + 5`. The group `P.Φ s` of infinite
  places of `P.E s` is identified with `(ℤ/q₁)ˣ`, and `P.placeClass` reduces it modulo a divisor of
  `q₁`.
* `New.Data`: The admissible data `D`. Among them are the ranks `m`, `r`, `k = r + 1 - m`, the
  length `t = 5r`, the weight `natB` and the set `D.bPlaces` of b-places of `D.E = P.E D.towerExp`,
  which lies in the cyclotomic field of order `D.cyclotomicConductor = q₁ d`.
* `New.Gp`: The absolute Galois group G_p = Gal(Q̄_p over Q_p).
* `New.Period.crysCocycles`: Z_f(T), the module of maps c: Γ → T such that some y in B⊗T, B = B_max,
  has 1⊗c(g) = gy − y for all g.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`.

## Relation to the literature

See `Lib.PadicHodge.BlochKato` and `Lib.ClassField.Places.LocalFields` for sources.
-/

noncomputable section

namespace New.Selmer

/-!
## Signs of embeddings, jump conditions of a main summand and the defect bound

* `New.Selmer.IsMainSummandWeights`: where the jumps of a main summand lie and how many are small or
  negative.

The numbers `D.k = D.r + 1 - D.m`, `D.halfGap = D.r ^ 8` (half the gap) and `D.natB` are read off
the data.
-/

section MainSummandWeights

variable {E : Type*} [Field E] {P : Parameters} (D : Data P)

/-- The complex embedding ι⁻¹ ∘ g⁻¹ ∘ e of E, for e: E → ℚ̄_ℓ and g in G_ℓ. -/
def complexEmbeddingOf {ℓ : ℕ} [Fact ℓ.Prime] [PadicIso ℓ] (e : E →+* PadicAlgCl ℓ) (g : Gp ℓ) :
    E →+* ℂ :=
  ιℓ.symm.toRingHom.comp (g⁻¹.toRingHom.comp (α := E) e)

end MainSummandWeights

/-!
## Spacing and signs of the b-places in a Galois orbit

For `e : E → ℚ̄_ℓ`, each `g` gives a complex embedding `New.Selmer.complexEmbeddingOf e g`, and so
an infinite place. The infinite places of `E` form a group identified with `(ℤ/q₁)ˣ` through the
action on the root of unity `New.Parameters.ζ`.

The results use two properties of the set `D.bPlaces` of b-places: its members have class `-1`
modulo `q₀` (`New.Data.placeClass_of_mem_bPlaces`) and it is sparse (`New.Data.sparse`).
-/

/-! ## Cocycles obeying the relations among the u(g) − 1, and summands of a lift -/

/-!
## Crystalline conditions above ℓ as relations on cocycles, and crystalline colength

* `New.Selmer.localChart`: a chosen identification of the decomposition group at `v` with a subgroup
  of `Gal(ℚ̄_ℓ / ℚ_ℓ)`.

A relation is a finitely supported matrix-valued `f`, and `c` obeys it if `∑ γ, f γ • c γ = 0`.
`New.relationsOn Z` is the set of relations that hold on `Z`, `New.obeying R B` the module of
functions with values in `Bⁿ` that obey the relations `R`, and `New.relLength S T` the length of
`S / (S ⊓ T)`.
-/

/-!
## Embeddings at a place above ℓ, local degree and Tate twists

`New.Selmer.IsCompletionGroup e j` says that `j` is an open embedding onto the elements that fix
`e E`.
-/

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Sharpness.LeastValuation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Least valuations of coefficients of theta products

The file bounds the least valuation `val_n(ν)` of a coefficient of degree `ν` in a product
`∏ (H_c Θ)(z_c)` over `n` copies of the variables.

The imported notions used in the statements are:

* `CMLattice d`: a lattice in `ℂ`, with a marked point `t` of order two and normalized at `t`, that
  is stable under the ring of integers of `ℚ(√-d)` if `d ≠ 0`. The results that need `d` to be a
  prime with `d ≡ 7 (mod 8)` assume `PrimeSevenModEight d`. Its function `C.θ` is the twisted
  translate by `t` of the sigma function with value `1` at `0`, and `C.translatedY` is an affine
  combination of `℘'(z + t)` and `℘(z + t)`.
* `PadicPlace p`: a ring homomorphism `ιₚ : ℂ →+* ℂ_[p]`. By `taylorVia ιₚ f` is meant the Taylor
  series of `f` at `0` with `ιₚ` applied to the coefficients.
* `C.thetaProd μ m`: the series `Θ = ∏ θ(μ_j z) ^ m j`, where `θ` is the Taylor series of `C.θ`
  and the `μ_j` are linear forms over `ℂ_p`.
* `C.multiSeriesRing μ`: the ring of integral power series in the series `y(μ_j z)`, where `y` is
  the Taylor series of `C.translatedY`.
* `varpiValuation d p`: the number `ρ_p`, equal to `1 / (p - 1)`, `1 / (p² - 1)`, `1 / (2 p - 2)`
  when `p` is split, inert, ramified in `ℚ(√-d)`. A scaling of valuation at least `ρ_p` makes the
  series in `y` integral.
* `gammaPrime d p`: the rate `γ_p = 1 / (p - 1) - ρ_p`.

## Main definitions and results

* `New.CMLattice.LeastValLE`: the relation `val_n(ν) ≤ r` for the least valuation of a coefficient
  of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies of the variables.
* `New.CMLattice.LeastValLE.add`, `New.CMLattice.leastValLE_of_copySubst`: the two rules, for
  products and for integral substitutions.
* `New.CMLattice.scaledThetaProd`: the product `∏ Θ(δ_c z)` of scaled copies of `Θ`.
* `New.CMLattice.exists_scaledThetaProd_mem_mul_eq_one`: six scaled copies of `Θ` multiply to a unit
  of the ring of integral series in the `y(μ_j z)`.
* `New.CMLattice.leastValLE_of_unit_coefficients`, `New.CMLattice.leastValLE_zero_of_span`: two
  bounds for `val₆` in all degrees, when one form has unit coefficients and when integral
  combinations of the forms give the coordinates up to a unit.
-/

/-!
## Least valuations of coefficients of theta products

For suitable scales in `ℤ_p` whose squares add up to zero, the product of six scaled copies of `Θ`
is a unit of the ring of integral series in the `y(μ_j z)`.
-/

section LeastValuation

open _root_.MvPowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

namespace New

section LowestTerm
variable {X R : Type} [CommRing R]

/-- `c z ^ m` is the lowest term of `f` for the weight `w`: in weight at most that of `m`, the
coefficients of `f` are those of the monomial `c z ^ m` (here `c = 0` is allowed). -/
def IsLowestTerm (w : X → ℕ) (f : MvPowerSeries X R) (m : X →₀ ℕ) (c : R) : Prop :=
  ∀ d : X →₀ ℕ, d.weight w ≤ m.weight w → coeff d f = (monomial m c).coeff d

end LowestTerm

end New

end LeastValuation
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Sharpness.Couplings
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Least valuations along couplings

Throughout, `v` is the valuation of `ℂ_[p]` with `‖x‖ = p ^ (-v x)`, a series is integral if its
coefficients lie in the valuation ring `valRingCp p`, and `seriesToCp` views an integral series as a
series over `ℂ_[p]`.

## Main definitions and results

* `New.IsCouplingFamily`: each selected coupling `z_τ ^ p ^ e τ * z_(τ⁺)` has `e τ` odd and has
  strictly the lowest exponent among such couplings of selected places with the same partner.
* `New.powerDegree`, `New.partnerDegree`: the degrees `ν'` and `ν''` of the two parts of a product
  of couplings, with their values at a place and their total degrees.
* `New.pairExponent`, `New.couplingSubst`: the exponent of `z' ^ ν' * z'' ^ ν''`, and the
  substitution `z_0 = δ_0 z' + z''`, `z_c = δ_c z'`.
* `New.IsCouplingFamily.norm_coeff_pairExponent`: the valuation of the coefficient of
  `z' ^ ν' * z'' ^ ν''` in `F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` for `F = W exp (κ Ξ)`, where `κ` is a
  scalar of negative valuation.
* `New.CMLattice.leastValLE_six_of_isCouplingFamily`: at an inert prime `p > 2` the least valuation
  `val₆` on six copies satisfies `val₆(ν) ≤ -|j|` and `v(ν'! ν''!) + val₆(ν) ≤ γ_p |ν| - |j|`, where
  `ν = ν' + ν''` and `γ_p = gammaPrime d p = 1 / (p - 1) - varpiValuation d p`.

The variable `z'` that is raised to the power `p ^ e` is separated from the variable `z''` that
occurs linearly; the term in which every derivative in `z''` brings down `κ` dominates.

Notions from other files:
* `couplingSum S pr l` is the series `Ξ = ∑ l a b • Γ_a ^ p ^ b` over `a ∈ S` and `b : ℕ`, where
  `Γ_a` is the sum of the couplings `z_τ ^ p ^ a * z_(pr a τ)` over all `τ`.
* `copySubst a` substitutes `z ↦ ∑ a_k z_k` in copies `z_k` of the variables.
* `C : CMLattice d` is a lattice with multiplication by the integers of `ℚ(√-d)` and a chosen point
  `t` of order two; `C.θ` is the twisted translate by `t` of its sigma function, normalized to `1`
  at `0`, and `C.thetaProd μ m = ∏ θ(μ_i z) ^ m i`, read over `ℂ_[p]` through the embedding of `ℂ`
  that `PadicPlace p` fixes.
* `C.LeastValLE μ m n ν r` says `val_n(ν) ≤ r` for the least valuation `val_n(ν)` of a coefficient
  of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies, where `Θ = C.thetaProd μ m` and the
  `H_c` run through the ring `C.multiSeriesRing μ`.
-/

/-! ## Families of couplings -/

namespace New

section families

variable {Φ : Type}

/-- The couplings `z_τ ^ p ^ e τ * z_(τ⁺)`, `τ ∈ Φ₀`, `τ⁺ = pr (e τ) τ`, have `e τ` odd, and each
has strictly the lowest exponent among the couplings `z_τ₁ ^ p ^ e' * z_(τ⁺)` with `τ₁ ∈ Φ₀`,
`e'` odd and `pr e' τ₁ = τ⁺`. Here `pr e τ` is the partner of the place `τ` for the exponent `e`. -/
structure IsCouplingFamily (pr : ℕ → Φ → Φ) (Φ₀ : Finset Φ) (e : Φ → ℕ) : Prop where
  /-- The exponents are odd. -/
  odd : ∀ τ ∈ Φ₀, Odd (e τ)
  /-- For `τ, τ₁ ∈ Φ₀` and odd `e' ≤ e τ`, the equation `pr e' τ₁ = τ⁺` holds only for `τ₁ = τ`,
  `e' = e τ`. -/
  eq_of_partner_eq : ∀ τ ∈ Φ₀, ∀ τ₁ ∈ Φ₀, ∀ e' ≤ e τ, Odd e' →
    pr e' τ₁ = pr (e τ) τ → τ₁ = τ ∧ e' = e τ

end families

end New

/-! ## The coefficient of a product of couplings in a product of copies -/

open _root_.MvPowerSeries _root_.GRHReadable.Finset _root_.Finset _root_.MvPowerSeries.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Derivatives.Vacuum.ShortVectors
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tight frames in `𝔞₀`

A tight frame of length `h` is a finite family of vectors `y` of the lattice `𝔞₀`, counted with
multiplicities, such that `∑ y, (y† z) y = h z` for all `z`: a resolution of `h`.

* `New.Parameters.exists_isTightFrame_coprime`: a tight frame in `𝔞₀` of a length `h` prime to `q₁`,
  namely `New.Parameters.dualResolutionFactor`.
* `New.Parameters.exists_isTightFrame_of_coprime`: this frame and the powers of `ζ` give tight
  frames of every length `m ≥ q₁ h + R (q₁ + h)` with multiplicities at least `R`.
* `New.Data.exists_short_isTightFrame_coprime`: the length `h` is at most the weight `b`, and the
  two frames contain a vector `y` with `HasUnitLinearForm`.
* `New.Data.exists_isTightFrame`: a tight frame of length `p₀ p₁ = D.M` with large multiplicities,
  where `p₀` and `p₁` are the two primes `D.levelPrime 0` and `D.levelPrime 1` of the data.

The powers of `ζ` are a tight frame of length `q₁`. The frame of length `h` comes from the powers of
`ζ⁻¹` and the orbits `ζ ^ k * τ(e i)` of a multiple `e i` in `𝔞₀` of their dual basis for the
Hermitian form `y'† y`, by replacing some pairs of members by their sums; the cross terms add
`β ^ j + conj β ^ j` to the length, which makes it prime to `q₁`.

Notions from other files:
* `P.E s` is the field `E = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity
  of order `q₁ = P.q₁ s = P.q₀ * towerDeg s`; here `q₀ = P.q₀` is the fixed modulus of the
  parameters and `towerDeg s = 3 ^ (log₃ s + 5) * 2 ^ s`. `P.zetaInt s` is `ζ` as an element of
  `𝓞 E`. For admissible data `D` the exponent `s` is `D.towerExp`, so that `D.E = P.E D.towerExp`.
* `P.Φ s` is the set of infinite places of `E`, a group isomorphic to `Gal(E/K)` by
  `P.galOfPlace s`; `Φ τ` is the complex embedding of `E` chosen at the infinite place `τ`.
* `finiteImage id y ∈ Ô E` says that `y` lies in the lattice `𝔞₀ = E ∩ α Ô`, where `α` is the idele
  of the Weil data and `Ô` is the ring of integral finite adeles.
* `P.periodFactor s` is a complex number; by `norm_iota_periodFactor` its absolute value at an
  embedding `ιₚ : ℂ →+* ℂ_[p]` is given by the idele `α`.
* `β = (1 + √-d) / 2` is `quadGen d` in `ℂ`, `QuadField.betaK d` in `𝓞 K` and `P.betaKInE s` in
  `𝓞 E`.

In comments `P'(ζ)` is `P.relDifferentGen s`, the value at `ζ` of the derivative of the cyclotomic
polynomial of order `q₁`; `φ(q₁)` is the totient of `q₁`, `j` is the least integer with
`2 ^ j ≥ q₁`, and `y'† y = ∑ τ, τ(y) conj τ(y')`.
-/

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.ComplexConjugate _root_.NumberField

namespace New

namespace Parameters

variable {P : Parameters} {s : ℕ}

/-- `periodFactor * conj (Φ τ y)` has absolute value 1 at the embedding `ιₚ : ℂ →+* ℂ_[p]` (the
instance `PadicPlace p`) for all `τ` in the CM type. These numbers are the coefficients of the
linear form `z ↦ periodFactor * ∑ τ, conj (Φ τ y) * Φ τ z`. -/
def HasUnitLinearForm (P : Parameters) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.E s) :
    Prop :=
  ∀ τ : InfinitePlace (P.E s), ‖(ιₚ (P.periodFactor s * conj (Φ τ y)) : ℂ_[p])‖ = 1

end Parameters

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.TestedForms
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCharPQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivialQuotientSubtypePadicComplexMemSubringValRingCpIdealSpanSingletonSetPiPrimeInt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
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

/-- The element `k` of the integral level `New.stdLevel` has component 1 at every finite place
other than those of M and Q (the set `O.places`) and their conjugates, its reductions at the chosen
places `O.placeAt (Sum.inl i)` have the columns `Y i` at the indices `O.incl`, and its reductions at
the places `O.placeAt (Sum.inr i)` of the twist have unit vectors in the rows `e`. Columns are
selected by `inclMatrix R u`, the matrix whose columns are the unit vectors at the indices `u`. -/
structure IsPointLift (Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i))))
    (e : r ↪ n) (k : stdLevel E n) : Prop where
  /-- `k` is supported on the places of `O` and their conjugates. -/
  mem_supportedOn : (k : Gf E n) ∈ Gf.supportedOn n O.places
  /-- At a place of `O.ChosenIndex` the columns `O.incl` of the reduction of `k` form `Y i`. -/
  columns_eq (i : O.ChosenIndex) :
    (stdLevel.reduceAt (O.placeAt (Sum.inl i)) k).val *
      inclMatrix (ResField (O.placeAt (Sum.inl i))) O.incl = Y i
  /-- At a place of `O.TwistIndex` the row `e j` of the reduction of `k` is the unit vector
  `O.incl j`. -/
  rows_eq (i : O.TwistIndex) :
    (stdLevel.reduceAt (O.placeAt (Sum.inr i)) k).valᵀ * inclMatrix
      (ResField (O.placeAt (Sum.inr i))) e =
      inclMatrix (ResField (O.placeAt (Sum.inr i))) O.incl

/-- Given matrices `Y i` of full column rank over the residue fields at the places of
`O.ChosenIndex` and `r` distinct rows `e`, there is an element `k` of the integral level
`New.stdLevel` with `IsPointLift Y e k`: it is supported on the places of `O`, has the columns `Y i`
at `O.ChosenIndex`, and has unit vectors in the rows `e` at `O.TwistIndex`. -/
lemma exists_isPointLift {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n) :
    ∃ k : stdLevel E n, IsPointLift Y e k := by
  -- At the places of `O.ChosenIndex` extend `Y i` to an invertible matrix `A i`; at those of
  -- `O.TwistIndex` take `B i` whose columns `e` are the unit vectors `O.incl`. Lift the family
  -- `(A, Bᵀ)` to one element of `stdLevel`.
  have h_chosen (i : O.ChosenIndex) : ∃ A : GL n (ResField (O.placeAt (.inl i))),
      A.val * inclMatrix _ O.incl = Y i :=
    exists_GL_mul_inclMatrix O.incl (hY i)
  choose A hA using h_chosen
  have h_twist (i : O.TwistIndex) : ∃ B : GL n (ResField (O.placeAt (.inr i))),
      B.val * inclMatrix _ e = inclMatrix _ O.incl :=
    exists_GL_mul_inclMatrix e (inclMatrix_mulVecLin_injective O.incl _)
  choose B hB using h_twist
  obtain ⟨k, hk_supp, h_red⟩ : ∃ k : stdLevel E n, k.val ∈ Gf.supportedOn n O.places ∧
      stdLevel.reduceFamily O.placeAt k = Sum.rec A fun i ↦ transposeGL (B i) :=
    exists_reduceFamily_eq _
  refine ⟨k, hk_supp, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [show stdLevel.reduceAt (O.placeAt (.inl i)) k = A i from congrFun h_red (.inl i)]
    exact hA i
  · rw [show stdLevel.reduceAt (O.placeAt (.inr i)) k = transposeGL (B i)
      from congrFun h_red (.inr i)]
    exact hB i

/-- For matrices `Y i` of full column rank and `r` distinct rows `e`, a chosen element of the
integral level `New.stdLevel` as in `exists_isPointLift`. Its properties are stated in
`isPointLift_pointLift`. -/
noncomputable def pointLift
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n) : stdLevel E n :=
  (exists_isPointLift hY e).choose

open scoped _root_.Classical in
/-- The finite datum of the descent of a point form, as a function of families `X` of matrices over
the residue fields at the places of `O`. If `X` equals `Y` at every place of `O.ChosenIndex`, it is
the product over the places `w` of `O.TwistIndex` of `O.tamePart w` of the determinant of the rows
`e` of `X` at `w`; otherwise it is `0`. Here `O.tamePart w` is the character of the residue field at
`w` given by `O`. -/
noncomputable def pointFormDatum
    (Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))) (e : r ↪ n)
    (X : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt i))) : ℂ :=
  if ∀ i : O.ChosenIndex, X (Sum.inl i) = Y i then
    ∏ i : O.TwistIndex, O.tamePart (O.placeAt (Sum.inr i)) ((X (Sum.inr i)).submatrix e id).det
  else
    0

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

/-- The `ℓ`-adic place of `ℂ` given by an isomorphism `ι : ℂ ≃ ℚ̄_ℓ`, followed by `ℚ̄_ℓ ⊆ ℂ_ℓ`. -/
noncomputable abbrev _root_.GRHReadable.New.PadicPlace.ofIso {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) :
    PadicPlace ℓ :=
  ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩

end DescentPair

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.GluedLattices
attribute [-instance] _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Gluing: residue rings, divided lattices, the congruence group and glued lattices

This file sets up the change of lattice at the chosen places for a divided splitting
`V : New.Rows.DividedSplitting N m a O z` of `V = V″ ⊕ V°`. It introduces the residue rings
modulo `ϖ²` and `ϖ²Q`, the conjugate kernel vector and the kernel summed over classes. It then
defines divided lattices, the congruence group of matrices that are `1` modulo `ϖ`, and product
forms. It constructs, for every matrix `s` modulo `ϖ²`, a lattice glued for `s`, and writes the
datum of the lift at `γ⁻¹ x` as a sum over the congruence group.

Here `O` is a descent pair with the space `W = O.W` of rank `r`. `N` indexes `V″`, `m` indexes
`V°`, `z : r ↪ m` marks `r` basis vectors of `V°`, and `a` indexes the rows of a matrix `s` modulo
`ϖ²`, the linear forms on `V″` on which a finer congruence is imposed. The idele `ϖ = O.genIdele`
generates the product of the chosen places `O.chosenPlace i`, and `Q` is the product of the places
`O.twistPlace i`. We write `(1; 0)` for an inclusion matrix `New.inclMatrix` with `r` columns.
The datum of the theta lift from `W` to `V` asks for `x ≡ (1; 0)` modulo `ϖ`. A product datum asks
for conditions modulo `ϖ²` on the two blocks of `x`. The lattice that connects them is spanned by
the columns of the matrix that is `(1; 0)` on both summands, by `L″_s = {u | s u ≡ 0 modulo ϖ}` in
`V″` and by `ϖ` times the standard lattice of `V°`. The matrix of a basis is called `γ`, and it is
handled through the integral matrix `ϖ γ⁻¹`.

## Main definitions and results

* `New.Rows.DividedLattice`, `New.Rows.DividedLattice.reducedInverse`: a point `γ` of G_f supported
  at the chosen places such that `ϖ γ⁻¹` is integral, and the reduction of `ϖ γ⁻¹` modulo `ϖ²`.
* `New.Rows.DividedSplitting.congruenceGroup`: the invertible `r × r` matrices modulo `ϖ²` that are
  `1` modulo `ϖ`.
* `New.Rows.DividedSplitting.productForm`: the form supported on the class of `(h, h°) γ` with the
  product of two vectors as its value. The product of vectors is `New.Rows.cartanProduct`.
* The datum. `New.Rows.DividedSplitting.exists_isGlued`: for every `s` there is a lattice glued for
  `s`. `New.Rows.DividedSplitting.IsGlued.indicator_eq_sum`: the datum of the lift at `γ⁻¹ x` is the
  sum of the translates of the product datum under the congruence group.

Notions from other files:
* `New.DescentPair`: A descent pair: chosen places and twist places, a space W of rank r with
  numbered basis vectors, an embedding of indices into n > r, two diagrams given by their numbers of
  columns of each height, and a character μ whose tame part, a character `O.tamePart w` of the
  residue field at each place w, is trivial off these places.
* `New.LevelPlaces.levelModulus`: `levelModulus c` is the modulus ϖ^c·Q, and `levelModulus c false`
  is ϖ^c.
* `New.inclMatrix`: For a map u: m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.
* `New.Rows.liftMod`: A chosen lift of an invertible matrix modulo an ideal to an integral point of
  G_f that is 1 outside the places dividing the ideal and their conjugates.
-/

noncomputable section

namespace New.Rows

/-!
## Residue rings modulo ϖ² and ϖ²Q and the divided splitting

* `New.Rows.DividedSplitting.genResidue_smul_eq_inclMatrix_iff`: a matrix agrees with an inclusion
  matrix modulo `ϖ²` after multiplication by `ϖ` exactly when they agree at every chosen place.
-/

/-!
## The conjugate kernel vector and the kernel summed over classes

The theta kernels (`New.modKernelStdSpace`) of the space `O.W` of a descent pair `O`
(`New.DescentPair`) with the standard definite space `I_m` on the indices `m` are packaged in two
ways.

* `New.Rows.kernelVector`: the vector of conjugate kernels for a basis of polynomials in the columns
  of sign `-1`. It is used for `V°`.
* `New.Rows.kernelClassSum`: the kernel with the polynomial of a vector `y h` in the columns of sign
  `1`, summed over the classes `h` of level `New.Rows.rowFixingLevel`. It is used for `V″`.

`New.fockLetters` and `New.letterPoly` substitute for each variable the sum of the variables at the
basis vectors of `O.W` of a given sign and number.
-/

section MemberKernels

variable {E r n m : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n] [Fintype m]
  [DecidableEq m] [WeilData E] (O : DescentPair E r n) (b : AutChar E)

/-- The vector whose i-th coordinate is the conjugate theta kernel of (W, I_m) at (g, h), with
datum Ψ modulo 𝔪 and the basis polynomial `nablaBasis ℂ _ κ i` of weight κ put into the columns of
sign `-1`. The characters `O.charW` and `b` of U(1)(𝔸) are those that the kernel takes for W and for
I_m. -/
def kernelVector (𝔪 : Modulus E) (Ψ : Matrix m r 𝔪.ResidueRing → ℂ)
    (κ : NumberField.InfinitePlace E → ℕ → ℕ) (g : G E O.signs) (h : Gf E m)
    (i : WeylIndex m κ) : ℂ :=
  star (modKernelStdSpace O.W O.charW b 𝔪 Ψ
    (fockLetters O.signs O.numbering (-1) (nablaBasis ℂ _ κ i))
    g h)

end MemberKernels

/-! ## Divided lattice points, the congruence group and product forms -/

end New.Rows

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.FalseLifts.BottomOfTower
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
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

section Covered

variable {E r n : Type} [Field E] [NumberField E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] {w : FinPlace E} {ι : r ↪ n} {chosen : Prop} {x : Matrix n r (LocField w)}

/-- Let `x'` be the square block of the rows `ι` of `x`, and `x''` the block of the other rows. The
matrix `x` has an integral block ratio if `x'` is invertible and `x'' x'⁻¹` is integral, and also
`≡ 0` modulo `w` if the proposition `chosen` holds. In the applications `chosen` says that `w` is a
chosen place. Here `v` is the valuation at `w`. -/
structure HasIntegralBlockRatio (ι : r ↪ n) (chosen : Prop) (x : Matrix n r (LocField w)) :
  Prop where
  /-- The block `x'` is invertible. -/
  isUnit_det : IsUnit (x.submatrix ι id).det
  /-- The matrix `x'' x'⁻¹` is integral. -/
  valuation_le_one : ∀ a : n, a ∉ Set.range ι → ∀ b : r, v ((x * (x.submatrix ι id)⁻¹) a b) ≤ 1
  /-- At a chosen place `x'' x'⁻¹` is `≡ 0` modulo `w`. -/
  valuation_lt_one : chosen → ∀ a : n, a ∉ Set.range ι → ∀ b : r,
    v ((x * (x.submatrix ι id)⁻¹) a b) < 1

/-- An integral row `l = (λ, λ')` with `λ x' + λ' x'' = 0`, with `λ ≢ 0` modulo `w`, and with
`λ' ≡ 0` modulo `w` unless `chosen` holds. Here `λ` and `x'` are the entries of `l` and the rows of
`x` indexed by `ι`, and `λ'` and `x''` are the others. -/
structure IsAnnihilatingRow (ι : r ↪ n) (chosen : Prop) (x : Matrix n r (LocField w))
    (l : n → LocInt w) : Prop where
  /-- The row annihilates `x`. -/
  vecMul_eq_zero : (fun a : n ↦ (l a).val) ᵥ* x = 0
  /-- The part `λ` of the row is not zero modulo `w`. -/
  residue_ne_zero : (fun b : r ↦ residue (LocInt w) (l (ι b))) ≠ 0
  /-- At a place that is not chosen the part `λ'` of the row is zero modulo `w`. -/
  residue_eq_zero : ¬chosen → ∀ a : n, a ∉ Set.range ι → residue (LocInt w) (l a) = 0

end Covered

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Data.Existence
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.hasLogBound_add _root_.GRHReadable.New.Data.hasLogBound_mul _root_.GRHReadable.New.Data.hasLogBound_natCast _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instHasLogBoundCastRealHAddNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHMulNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHPowNat _root_.GRHReadable.New.Data.instHasLogBoundCastRealHalfGapHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealKHAddHMulOfNatLogXIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundCastRealMHAddHDivLogXOfNatIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealRHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundCastRealTHAddHMulOfNatLogXIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogBoundExp _root_.GRHReadable.New.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHReadable.New.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHReadable.New.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Admissible data exist at every large x

For every large integer `x`, this file constructs the data `New.Data`. It builds the ranks and the
field, the places, the scales and the primes in turn.

## Main definitions and results

* `New.Parameters.IsAdmissibleData`: admissible data, with explicit values of the ranks and scales
  and any `b`-places and primes that have the required properties.
* `New.eventually_exists_data_of_isAdmissibleData`: at every large `x` such data are the fields
  (`New.Data.HasFields`) of the data `New.Data`.
* `New.eventually_exists_data`: admissible data exist at every large `x`.

Notions from other files:
* `P : Parameters` fixes `q₀` and the prime `d` with `K = ℚ(√-d)`; at the exponent `s` it gives
  `P.q₁ s = q₀ * towerDeg s`, where `towerDeg s = 3 l₀ 2 ^ s` and `l₀ = 3 ^ (⌊log₃ s⌋ + 4)` is, for
  `s ≥ 1`, the least power of `3` above `27 s`.
* `P.Φ s` is the set of infinite places of the field `E = P.E s`, a group identified with `(ℤ/q₁)ˣ`;
  `P.placeOfInt s ν` is the place of the class of `ν`, and `P.placeClass` reduces this class modulo
  a divisor of `q₁`.
* `P.IsSparse s L T`: no places `σ, τ, ρ` in `T` have `τ / σ ≡ ± ℓ ^ i` and `ρ / σ ≡ ± ℓ ^ j` modulo
  the part of `q₁` prime to `ℓ`, for a prime `ℓ ≤ L` and `0 < i < j < l₀`.
* `P.q₂ s = (q₀ d) ^ (s + 6)`; its square, written `q₂²`, is the modulus of the primes to be found.
* `P.logLevelMin s m κ M L` is `log N₋`, where `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`,
  `κ̄` being the geometric mean of the weights `κ`, `rd_E` the root discriminant and `L = log b`.

## Relation to the literature

Known result: Behrend's construction for several equations at once. Source: Shapira, Behrend-type
constructions for sets of linear equations, Acta Arith. 2006 (after Behrend, PNAS 32, 1946); compare
Alon–Shapira, A characterization of easily testable induced subgraphs (2006), Lemma 4.1 (preprint
numbering). Form here: all weights up to a given bound are avoided at once, modulo an
integer, with a fixed number of digits and the explicit count of points on a sphere. This concerns
`exists_three_term_free`.
-/

/-!
## Existence of admissible data at every large integer x

The ranks `m`, `r`, the exponent `s`, the field and the scales `x₁`, `b` come from `x`. The places
of weight `b` are `-g ^ e` with `g = 1 + 3 l₀ q₀` and `e` in a set of Behrend's type. The primes
`p₀`, `p₁` and `N` come from windows for primes in progressions, the element of norm `p₀ p₁` from
a pigeonhole argument in the class group of `K`, and the element of norm `N` from a sum of two
squares. The windows are those of `exists_prime_modEq_one_log_mem`, a consequence of the
Siegel–Walfisz theorem. That lemma needs an upper bound for the start of a window, so the upper
bound for `log N₋` is used as well.
-/

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.Behrend _root_.Real _root_.Filter _root_.NumberField _root_.ClassGroup _root_.NeZero _root_.GRHReadable.New.QuadField

/-- The conditions on each of the two primes `p₀`, `p₁` of admissible data, whose product
`M = p₀ p₁` is called the principal level: `p` is a prime `≡ 1` modulo `q₂² = P.q₂ s ^ 2` in
`[b ^ 10, b ^ 11]`, where `b = exp L`. -/
structure Parameters.IsPrincipalLevelPrime (P : Parameters) (s : ℕ) (L : ℝ) (p : ℕ) : Prop where
  /-- `p` is prime. -/
  prime : p.Prime
  /-- `p ≡ 1` modulo `q₂²`. -/
  modEq_one : p ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `p` lies in `[b ^ 10, b ^ 11]`. -/
  mem_Icc : (p : ℝ) ∈ Set.Icc (exp L ^ 10) (exp L ^ 11)

/-! ### Admissible data -/

/-- The admissible data at the integer `x` and the real `W`. The ranks `m`, `r`, the exponent `s`
and the scales `x₁ = ⌊exp W⌋` and `b` are determined by `x` and `W`; the set `T` of `b`-places (the
infinite places of `P.E s` that get the weight `b`), the
primes `p₀ = g 0`, `p₁ = g 1`, `N` and the elements `α`, `β` with `α ᾱ = p₀ p₁` and `β β̄ = N` are
any with the listed properties. -/
structure Parameters.IsAdmissibleData (P : Parameters) (x : ℕ) (W : ℝ) (m r s b : ℕ)
    (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)) : Prop where
  /-- `m` is the least power of `2` with `m ≥ √x`. -/
  isLeast_m : IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} m
  /-- `r` is the least power of `3` with `r ≥ x⁵`. -/
  isLeast_r : IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ n} r
  /-- `s = 22 log₂ m`. -/
  two_pow_eq : 2 ^ s = m ^ 22
  /-- `b` is the least multiple of `q₁ x₁` that exceeds `exp (W ^ 6)`. -/
  isLeast_b : IsLeast {c : ℕ | P.q₁ s * ⌊exp W⌋₊ ∣ c ∧ exp (W ^ 6) < c} b
  /-- The `b`-places are `≡ -1` modulo `q₀`. -/
  placeClass_eq_neg_one : ∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1
  /-- There are at least `towerDeg s / log b` of them. -/
  towerDeg_le : towerDeg s ≤ #T * log b
  /-- The `b`-places are sparse for the primes up to `k t`, where `k = r + 1 - m` and `t = 5 r`. -/
  sparse : P.IsSparse s ((r + 1 - m) * (5 * r)) T
  /-- `p₀` and `p₁` are prime. -/
  levelPrime_prime (i : Fin 2) : (g i).Prime
  /-- `p₀, p₁ ≡ 1` modulo `q₂²`. -/
  levelPrime_modEq_one (i : Fin 2) : g i ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `p₀ ≠ p₁`. -/
  levelPrime_injective : g.Injective
  /-- `p₀` and `p₁` lie in `[b¹⁰, b¹¹]`. -/
  levelPrime_mem (i : Fin 2) : (g i : ℝ) ∈ Set.Icc ((b : ℝ) ^ 10) ((b : ℝ) ^ 11)
  /-- The norm of `α` is `p₀ p₁`. -/
  α_mul_star : α * star α = g 0 * g 1
  /-- The level `N` is prime. -/
  N_prime : N.Prime
  /-- `N ≡ 1` modulo `q₂²`. -/
  N_modEq_one : N ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `log N₋ ≤ log N ≤ log N₋ + √(log b)`, for the weights `b` on `T` and `x b / x₁` elsewhere. -/
  log_N_mem :
    let κ (τ : P.Φ s) : ℕ := if τ ∈ T then b else x * b / ⌊exp W⌋₊
    log N ∈ Set.Icc (P.logLevelMin s m κ (g 0 * g 1) (log b))
      (P.logLevelMin s m κ (g 0 * g 1) (log b) + √(log b))
  /-- `β` times its complex conjugate is `N`. -/
  β_mul_star : β * star β = N

/-- `W` is a large scale for `y` with exponent `n`: `W` is small against `x = exp y` and large
against the parameters, `n` and the multiples of `y` and `y ^ n` listed below; `n` is so large that
`q₂² ≤ W ^ n` for `s ≤ 32 y` (`Parameters.q₂_sq_le`). -/
structure Parameters.IsLargeScale (P : Parameters) (n : ℕ) (y W : ℝ) : Prop where
  /-- `(e W ^ 6) ^ 100 ≤ x`. -/
  log_W_le : 100 * (6 * log W + 1) ≤ y
  /-- `log W` is large against `P.constantBound`, a bound for the constants that depend on `q₀` and
  `d` only. -/
  const_le : 1e12 * P.constantBound ≤ log W
  /-- `W` is large against `y`. -/
  mul_y_le_W : 2e6 * y ≤ W
  /-- `W` is large against the class number of `K`. -/
  classNumber_le : 2 * classNumber P.K + 2 ≤ W
  /-- `n` is positive. -/
  n_pos : 0 < n
  /-- `n` is small against `W`. -/
  add_one_le : n + 1 ≤ W
  /-- `n log W` is large against `log q₂²`. -/
  le_mul_log_W : 99 * P.q₀ * P.d * y ≤ n * log W
  /-- Room for a set of Behrend's type. -/
  pow_le : (5184 * y) ^ n ≤ W
  /-- The loss in the size of that set. -/
  mul_two_pow_le : 7776 * y * n * 2 ^ n ≤ W

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Reduction.Lattices.TwistedLattice
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Twisted lattices

A twisted lattice on a complex vector space `V` is a family of linear maps `Θ_ξ` from `V` to inner
product spaces, one for each twist `ξ`, with a module of integral vectors at every `ι ∣ l` in each
of these spaces, and coordinates on the space for the trivial twist in which the inner product
has a rational matrix. A twist is a member of an index type `T`, the trivial twist is `1`, and for
each prime `l` some twists are called allowed at `l` (`IsAllowed`). A vector of `V` is integral at
`ι ∣ l` if its images for all twists allowed at `l` are (`integralVectors`), while the covolume
refers to the trivial twist alone. An inner product on `V` and its finite dimension are assumed only
from the definition of the number `Z(ξ)` on.

* `New.TwistedLattice.IndexLe`, `New.TwistedLattice.CovolumeLe`, `New.TwistedLattice.volume`: index
  and covolume of a family in `V`, and the number `Z(ξ) = det (Θ_ξ* Θ_ξ)`.
* `New.TwistedLattice.CovolumeLe.norm_map_det_gram_le`, `New.TwistedLattice.CovolumeLe.sumElim`,
  `New.TwistedLattice.norm_det_mul_det_gram_le_one`: conjugates of Gram determinants, adjoining
  vectors, and valuations of Gram determinants.
* `New.TwistedLattice.covolume_add_index_nonneg`: given an allowed twist `ξ_ι` for each `ι`, a
  lower bound for the covolume of a family in terms of its index, the height of `Z(1) / Z(ξ_ι)`,
  and the sizes and denominators of vectors that complete the family to a basis.

Notions from other files:
* `New.PrimePadicIso`: pairs `ι` of a prime `l = ι.prime` and an isomorphism `ι.iso : ℂ ≃ ℚ̄_l`,
  written `ι ∣ l`. A number `x` is integral at `ι` if `‖ι.iso x‖ ≤ 1`.
* `New.HeightLe c y`: the family `y`, with one complex number for each `ι`, has height at most `c`:
  for some `H ≠ 0`, bounds for all `log |σ H|` and for `log ‖ι (H y_ι)‖` at each prime add up to at
  most `c`.
* `New.formGram G v`: the matrix of the products `v_i* G v_k`.

## Relation to the literature

Size-versus-divisibility bounds for a determinant are known in the literature. Related work: Bost,
Algebraic leaves of algebraic foliations over number fields, 2001; Laurent, Linear forms in two
logarithms and interpolation determinants, 1994.
-/

noncomputable section

namespace New

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Real _root_.Submodule _root_.InnerProductSpace _root_.ComplexOrder

namespace PrimePadicIso

variable (ι : PrimePadicIso)

/-- The square matrix `u` over `𝒪_ι` carries the family `y` into `M` with loss `a`: the combinations
`∑ u_ik y_k` lie in `M`, and the valuation of `det u` at `ι` is at most `a`. -/
structure Carries {S W : Type} [Fintype S] [DecidableEq S] [AddCommGroup W] [Module ι.integers W]
    (u : Matrix S S ι.integers) (y : S → W) (M : Submodule ι.integers W) (a : ℝ) : Prop where
  /-- `‖ι (det u)‖ ≥ l ^ (-a)`: the valuation of `det u` at `ι ∣ l` is at most `a`. -/
  le_norm_det : ((ι.prime : ℕ) : ℝ) ^ (-a) ≤ ‖ι.iso (u.det : ℂ)‖
  /-- The combinations `∑ u_ik y_k` lie in `M`. -/
  sum_smul_mem (i : S) : ∑ k : S, u i k • y k ∈ M

end PrimePadicIso

namespace TwistedLattice

end TwistedLattice

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.RemainingTerms.OneRealPlace
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The weight of Schur's test at one real place

`New.Shape.G₁` is the unitary group of the form `New.Shape.J₁`, which consists of `ϱ` hyperbolic
planes, a positive part `X₀` indexed by `κ` and one negative vector `z`. The frame is
`f = (e₁, …, e_ϱ, z)`, `A` is the span of the `e_a`, and `V₋` is the `-1` eigenspace of `J₁`. The
weight is a power `ν(y) ^ (-(k + i))`, `k = dim X₀`, of the ratio of the volumes of the projections
of the frames `γ f` and `f` to the negative space `y V₋`. Let norm-one pairs occur for `γ` from
level `j` and put `i = min ϱ j`. Then `ν(y)` can be computed modulo `I = A ∩ γ A`, on the subframe
`e₁, …, e_i, z`. It is bounded from below by a multiple of `det (1 + v vᴴ)`, where the columns of
`v` lie in `X₀` and move affinely when `y` is moved by a unipotent element `g` that fixes the frame.
Since `ν` for `γ` at `g y` is `ν` for `g⁻¹ γ` at `y`, the point `y` stays fixed here and `γ` is
replaced by `g⁻¹ γ`.

Notions from other files:
* `New.Shape.frameCols`, `New.Shape.definiteCols`: the matrices with the vectors of the frame,
  respectively the basis of `X₀`, as columns.
* `New.realFrameGram γ`: the matrix of the products of `f` with `γ f`.
* `New.NormOnePairOccursFrom j γ`: at each index from `j` on, the flags of `f` and `γ f` share a
  vector, with leading coefficients `c` and `1` for one fixed `c` of modulus `1`.

## Main definitions and results

* `New.volumeRatio`: the ratio `ν(y)` of the two volumes.
* `New.RealPlace.IsNegativeBasis.volumeRatio_eq`: `ν(y)` in a basis of `y V₋ ∩ I^⊥`.
* `New.RealPlace.IsTriangularBasis.norm_det_mul_le_volumeRatio`: the lower bound for `ν(y)`.
* `New.RealPlace.differenceX₀_eq_add`: the dependence of `v` on the unipotent element.
* `New.RealPlace.exists_majorant_volumeRatio_inv_pow`: an integrable majorant of `ν ^ (-(k + i))`.
-/

noncomputable section

namespace New

open _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Real _root_.ComplexOrder _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.RealPlace _root_.Fin _root_.Matrix.Fin _root_.GRHReadable.New.IsHermitianInvolution

variable {𝔰 : Shape}

section Subframe

variable {γ : 𝔰.G₁} {i j : ℕ} (hi : i ≤ 𝔰.ϱ) {y : 𝔰.G₁}

/-- The products of the frame with the basis of the span of `γ e₁, …, γ e_i, γ z` that is dual to
the subframe `e₁, …, e_i, z`, in terms of the matrix `Z` of the products of the two frames. -/
def RealPlace.dualProducts (Z : 𝔰.FrameMatrix) : Matrix (Fin 𝔰.n) (Fin (i + 1)) ℂ :=
  Z * inclMatrix ℂ (subframeIndex hi) * (subframeBlock hi Z)⁻¹

variable {Z : 𝔰.FrameMatrix}

/-- The columns of `ω` are a basis with Gram matrix `-1` of a subspace of the negative space at `y`.
Their products with the subframe `e₁, …, e_i, z` form the lower triangular matrix `L`, and those
with the whole frame are the ones that orthogonality to `I = A ∩ γ A` dictates when the frames `f`
and `γ f` have the products `Z`. -/
structure RealPlace.IsTriangularBasis (y : 𝔰.G₁) (Z : 𝔰.FrameMatrix)
    (ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ) (L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ) :
    Prop where
  /-- The columns of `y⁻¹ ω` lie in `V₋`. -/
  J₁_mul : 𝔰.J₁ * (y⁻¹.val.val * ω) = -(y⁻¹.val.val * ω)
  /-- The Gram matrix of `ω` is `-1`. -/
  gram_eq_neg_one : ωᴴ * 𝔰.J₁ * ω = -1
  /-- The products of the frame with `ω` are those with the basis of the span of the image of the
  subframe whose products with the subframe form `L`. -/
  products_eq : 𝔰.frameColsᴴ * 𝔰.J₁ * ω = dualProducts hi Z * L
  /-- `L` is lower triangular. -/
  triangular : ∀ a b : Fin (i + 1), a < b → L a b = 0
  /-- `L` is invertible. -/
  det_ne_zero : L.det ≠ 0

end Subframe

section TriangularBasis

variable {γ : 𝔰.G₁} {i j : ℕ} (hi : i ≤ 𝔰.ϱ) {y : 𝔰.G₁} {Z : 𝔰.FrameMatrix}
  {ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ} {L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ}

/-- If `Z` is the matrix of products of the frames `f` and `γ f`, with invertible block at the
subframe `e₁, …, e_i, z`, and `L` is invertible: the basis of the span of `γ e₁, …, γ e_i, γ z`
whose products with the subframe form `L`. -/
def RealPlace.imageBasis (γ : 𝔰.G₁) (Z : 𝔰.FrameMatrix) (L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ) :
    Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ :=
  (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) * subframeCols hi * (subframeBlock hi Z)⁻¹ * L

/-- The classes `v_l` in `X₀`, that is the coordinates in `X₀`, of the differences between
`imageBasis` and `ω`. -/
def RealPlace.differenceX₀ (γ : 𝔰.G₁) (Z : 𝔰.FrameMatrix) (ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ)
    (L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ) : Matrix 𝔰.κ (Fin (i + 1)) ℂ :=
  𝔰.definiteColsᴴ * (imageBasis hi γ Z L - ω)

end TriangularBasis

end New

end
end GRHReadable
end


