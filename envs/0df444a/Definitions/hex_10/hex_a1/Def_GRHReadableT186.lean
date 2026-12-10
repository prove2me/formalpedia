-- Prove2me | Definitions.hex_10.hex_a1.Def_GRHReadableT186
-- name    : GRHReadableT186
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T01:08:22.781469+00:00
-- url     : https://prove2.me/theorems/10a11017-77f2-5360-9a58-ae22ae71a336
-- title:
--   Definitions bundle GRHReadableT186 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 33 declarations of that development: 10 definitions, 1 inductive type or structure and 22 theorems. The definitions and types are `GRHReadable.New.Data.IsComparisonOperator`, `GRHReadable.New.Data.TightFrameIndex`, `GRHReadable.New.Data.besselForm`, `GRHReadable.New.Data.besselPoint`, `GRHReadable.New.Data.comparisonOp`, `GRHReadable.New.Data.exchangePair`, `GRHReadable.New.Data.heckeValueProd`, `GRHReadable.New.Seesaw.DoubleLiftData.finEval`, `GRHReadable.New.Seesaw.DoubleLiftData.liftVector`, `GRHReadable.New.Seesaw.DoubleLiftData.neighbourLift`, `GRHReadable.New.Seesaw.DoubleLiftData.splitting`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `New.OneLift.ComparisonOperator.ThreeExchanges`, `New.OneLift.LiftVolumeHeight`, `New.Spanning.Unfolding.SeriesPeriod`, `New.UpperBound.Divisibility.ChainDatumExpansion`, `New.UpperBound.Divisibility.LocalDivisibility`, `New.UpperBound.Divisibility.SetupAtLevel`, `New.UpperBound.Divisibility.ValuationAtLevel`, `New.UpperBound.Kernels.ThetaLiftGauge`, `New.UpperBound.Seesaw.AdmissibleEvaluation`, `New.UpperBound.Seesaw.Cut`, `New.UpperBound.Seesaw.EdgePairEvaluation`, `New.UpperBound.Seesaw.UnfoldingStages`, `New.UpperBound.Size.ShortColumns`.
--
--   **Imports.** It imports the bundles `GRHReadableT177`, `GRHReadableT178`, `GRHReadableT179`, `GRHReadableT180`, `GRHReadableT181` and `GRHReadableT182` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT189`, `GRHReadableT190`, `GRHReadableT209`, `GRHReadableT210`, `GRHReadableT211`, `GRHReadableT212`, `GRHReadableT223`, `GRHReadableT224`, `GRHReadableT225`, `GRHReadableT235` and `GRHReadableT255`; the statements `GRHReadable.New.Data.IsComparisonOperator.norm_map_det_liftCompression_le`, `GRHReadable.New.Data.isOrthogonalToFalseLifts_comparisonOp`, `GRHReadable.New.Data.normSqAt_comparisonOp_le`, `GRHReadable_New_Filling_Fits_amplitudeSum_apply_eq_integral_tsum`, `GRHReadable_New_Filling_amplitudeSum_besselS_apply`, `GRHReadable_New_Filling_amplitudeSum_besselS_inv` and `GRHReadable_New_Filling_amplitudeSum_besselS_one_eq_ite`; the proofs of `GRHReadable.New.Data.IsComparisonOperator.norm_map_det_liftCompression_le`, `GRHReadable.New.Data.exists_isTestForm_inner_kernelForm_eq`, `GRHReadable.New.Data.exists_lowerChain_integral_and_weylNormSq_le`, `GRHReadable.New.Data.heightLe_inv_ratio`, `GRHReadable.New.Data.isTestForm_trivialLiftClassSum_pointForm`, `GRHReadable.New.Data.normSqAt_comparisonOp_le`, `GRHReadable_New_Filling_amplitudeSum_besselS_inv` and `GRHReadable.New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_ca.hex_57.Def_GRHReadableT177
import Definitions.hex_bb.hex_7d.Def_GRHReadableT178
import Definitions.hex_7b.hex_15.Def_GRHReadableT179
import Definitions.hex_3b.hex_d7.Def_GRHReadableT180
import Definitions.hex_95.hex_dd.Def_GRHReadableT181
import Definitions.hex_a3.hex_96.Def_GRHReadableT182

section
-- module Solutions.GRHReadable.New.UpperBound.Kernels.ThetaLiftGauge
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeMFoldTwistTwist _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundBigOmegaTowerExpIteRealEqBoolTrueOfNatHMulNegLogX _root_.GRHReadable.New.Data.instHasLogBoundCastRealCardRowIndexOfR _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instHasLogUpperCastRealLiftWeightOfNatNatHAddLogB _root_.GRHReadable.New.Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.instOneMFoldTwist _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Data.piN_ne_zero _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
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

/-- Take the theta kernel (`New.thetaKernel`) of scale `c * P.jetScale s`, at any level `K`, of the
standard definite spaces of ranks `n`, `n'` over the CM field `P.E s`, with characters `a`, `b` of
exponents `ea`, `eb` and weight `(κ, e)` (`IsLiftWeight`). Here `P.jetScale s` is the scale at
which Taylor series of theta functions are taken and `P.d` is the prime with `P.K = ℚ(√(-P.d))`.
For an integer `δ ≠ 0` of `P.K`, a standard datum `Φ` for `δ` is a combination, with coefficients
integral under `ιₚ`, of translates of the integral vacuum by the vectors that `δ` makes integral
above `p`. Such a `Φ` lies in `raises 1 1` of `(‖ιₚ c‖ / ‖ιₚ (star δ * P.d)‖) ^ L`, where
`L = boxes κ (card n')` counts the boxes in columns of height below `card n'`: for all finite points
`g`, `h`, its kernel translated by `(g, h)` multiplies the `p`-adic gauge (`New.weylGauge`) from
`g` to `h` by at most this factor. -/
lemma mem_raises_of_standardData {c : ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {Φ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    {δ : NumberField.RingOfIntegers P.K} (hδ : δ ≠ 0)
    (hΦ : Φ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ) :
    Φ ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises 1 1
        ((‖ιₚ c‖ / ‖ιₚ (star (δ : ℂ) * P.d)‖) ^ boxes κ (card n')) := by
  -- Apply `omega_mem_raises_of_schurJet_le` with `x = d = y = 1`; the entrywise bound is
  -- `norm_jet_jetSeries_le_pow`.
  have h_one : (thetaKernel hκ (c * P.jetScale s) ha hb K).ω (1, 1 * 1 * 1) Φ = Φ := by
    simp [Prod.mk_one_one]
  rw [← h_one]
  refine omega_mem_raises_of_schurJet_le hΦ (one_mem _) (one_mem _) (u := 1) (by simp)
    fun f hf i' i ↦ ?_
  -- The entries of the Schur matrix are homogeneous polynomials with integral coefficients.
  let Q : MvPolynomial (P.Φ s × n' × n) embValRing :=
    schur κ (fun τ ↦ of fun (row : n') (col : n) ↦ MvPolynomial.X (τ, row, col)) i' i
  have h_map : Q.map embValRing.subtype =
      schur κ (fun τ ↦ of fun (row : n') (col : n) ↦ MvPolynomial.X (τ, row, col)) i' i := by
    simp [Q, map_schur hκ.1]
  have hQ : Q.IsHomogeneous (boxes κ (card n')) :=
    .of_map embValRing.subtype_injective (by simpa only [h_map] using isHomogeneous_schur hκ.1 i' i)
  have h_entry (F : MvPowerSeries (P.Φ s × n' × n) ℂ) :
      schurJet κ F i' i = jet ℂ (Q.map embValRing.subtype) F := by simp [h_map, schurJet]
  rw [h_entry, diagonalWeight_one, one_mul]
  simpa only [map_div₀, norm_div] using norm_jet_jetSeries_le_pow hδ hf c hQ

end New.Parameters

end OneLift

/-! ## Functions modulo an ideal on the vacuum as combinations of translates -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Size.ShortColumns
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Representation end GRHReadable.Representation
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Prime-by-prime divisibility measures; short forms span the ramified source forms

This file defines numbers that measure, prime by prime, how divisible the chain of theta lifts on
source forms must be, and shows that short algebraic forms span. `New.AlgForm` is the space of
algebraic forms of weight (κ, e) on the definite unitary group of `New.stdSpace`, with right
translation `New.algFormRep`. The source forms `New.Data.SourceForm` form its subspace fixed by
`New.Data.levelX` 0. `New.Data.piNPlaces` is the set of the f primes dividing π, where ππ̄ = N and f
is the number of infinite places of E. Short forms span at a free level.

## Main definitions and results

* `New.Data.localPrimeSum`: the exponent asked at p for a height y at an infinite place σ.
* `New.Data.localPrimeSumTotal`, `New.Data.gain`: the sum of these exponents over all infinite
  places, and the total exponent asked of the m lifts.
* `New.IsShort`: the values of a form are p-adically integral, and their conjugates under Aut(ℂ)
  have squared norm at most B.
* `New.span_isShort_eq_top`: at a free level K ≤ `New.stdLevel` the short forms span, for an
  explicit B.
* `New.Data.scalingGenerator`: for w ∣ π a scaling z_w at w (`New.Data.IsScalingAt`) of order N − 1
  modulo w.
* `New.Data.ramifiedSourceForms`: the source forms whose translates by the powers of each z_w have
  mean 0; `New.Data.ramifiedSourceForms_eq_range`: they are the image of ∏_{w∣π} (1 − z_w).
* `New.Data.span_isShort_ramifiedSourceForms_eq_top`: the short ramified source forms span the
  ramified source forms.

Notions from other files:
* `New.Parameters`: The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a
  prime `d` with `d ≡ q₀/2 - 1 mod q₀`.
* `New.weylGauge`: The gauge of ξ at g: the largest p-adic absolute value of a coordinate of
  g⁻¹·ι(ξ), with g⁻¹ acting in weight (κ, e).
* `New.weylNormSq`: The squared norm ξ* G ξ for the integer Gram matrix G = `New.weylGram`.
* `New.Data.chosenLevel`: The principal congruence subgroup of level `New.Data.piM`, whose prime
  divisors are the chosen places.

## Role in the proof

The exponents are used in `New.UpperBound.Divisibility.LocalDivisibility`, the short forms in
`New.Reduction.ShortAndEnough` and `New.Determinant.AuxiliaryForms.SpanningForms`.
-/

noncomputable section

/-!
## Prime-by-prime measures of the divisibility asked of the lifted map

The infinite places of E form the group (ℤ/q₁)^×, where q₁ = `New.Data.q₁` is a multiple of q₀. The
a-places (`New.Data.aPlaces`) are the places whose class is 1 modulo q₀; the b-places
(`New.Data.bPlaces`) are a set of places of class −1 modulo q₀, part of the data. The numbers m (of
lifts), k, x, x₁, b and the long order a = xb (`New.Data.a`) are those of `New.Data`.

* `New.Data.IsSmallNonsplit`, `New.Data.IsPlusMinusOneModLifts`, `New.Data.IsExceptional`: the
  classes of primes in the local proof; `New.Data.ceilLogLifts`: the base-p logarithm of m, rounded
  up.
-/

/-!
## Short forms and the ramified source forms

* `New.Data.finrank_ker_ramifyingOp_le`: the kernel of ∏_{w∈s} (1 − z_w) has dimension at most
  #s/(N − 1) times the dimension of the source forms.
* `New.Data.isShort_ramifyingOp`: ∏_{w∈s} (1 − z_w) keeps integrality and at most multiplies the
  squared-norm bound by 4^#s.
-/

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.Submodule _root_.GRHReadable.New.Space _root_.GRHReadable.New.Rows _root_.Matrix.Norms.L2Operator _root_.MvPolynomial

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-! ### Short forms -/

namespace Data

open _root_.GRHReadable.Representation _root_.Representation _root_.Module _root_.Matrix.Module _root_.Valued _root_.GRHReadable.Subgroup _root_.Subgroup

/-! ### The levels and the scaling generators at the primes dividing `D.piN` -/

/-! ### Ramified source forms -/

/-- For admissible data `D`, let `π = D.piN` be the integer of `E` with `π π̄ = N`, the prime `D.N`.
The source forms `D.SourceForm` are the algebraic forms on the unitary group of `X_0`, of the weight
of `X_0`, fixed by the level `D.levelX 0`. For a prime `u` dividing `π` the chosen scaling
`z_u = D.scalingGenerator u` acts on them by right translation by its scalar matrix. Let `φ` be a
ramified source form: for each `u` its translates by `z_u ^ i`, `0 ≤ i < N - 1`, have sum `0`. Then
for each prime `w` dividing `π` there is a source form `ψ` with `φ = ψ - z_w ψ`. -/
lemma exists_eq_sub_scalingGenerator {P : Parameters} (D : Data P) (w : D.piNPlaces)
    {φ : D.SourceForm} (hφ : φ ∈ D.ramifiedSourceForms) :
    ∃ ψ : D.SourceForm,
      φ.val = ψ.val - algFormRep D.columnCount (D.lastEntry 0)
        (scalarFin (D.X 0) (D.scalingGenerator w)) ψ.val := by
  have h_sum : (∑ i ∈ range (D.N - 1), D.centralRep (D.scalingGenerator w) ^ i) φ = 0 :=
    (Submodule.mem_iInf _).1 hφ w
  refine (D.sum_scalingGenerator_pow_eq_zero_iff_exists_eq_sub w φ).1 ?_
  simpa only [Subtype.ext_iff, LinearMap.sum_apply, Submodule.coe_sum, Submodule.coe_zero,
    ← map_pow, coe_centralRep_apply] using h_sum

end Data

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ThreeExchanges
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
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

/-- The pairs of the three exchanges, indexed by `Option ℤˣ`: the sign `-1` belongs to the first,
the sign `1` to the second and `none` to the third exchange. Here `j` is a lift index
(`1 ≤ j ≤ m`), `w j v = D.liftWeight j v` is the weight and `μ_j⁰ = D.untwistedLiftChar j` the
untwisted part of the character of the `j`-th lift, `υ = upsilonU1`, `t = 5 r`, and `ω` is the tame
part of `χ`. For `none`: `ν_j = μ_j⁰ υ ^ n` with `n = j + (t - 11 m - 1) / 2`, of weight
`-(w j v - n)` at `v` and tame part `ω ^ j`, at the point `z_* = D.mainPairPoint`.
For a sign `s = ±1`: `ν_± = υ ^ (-z_±) χ ^ (± j)`, of weight `-z_±` at every place and tame part
`ω ^ (± j)`, at the point `z_± = D.signPoint s`. -/
noncomputable def exchangePair : Option ℤˣ → D.CriticalPair
  | none =>
    let n : ℕ := j + (D.t - 11 * D.m - 1) / 2
    have h_le (v : D.Φ) : n + D.mainPairPoint ≤ D.liftWeight j v :=
      exponent_add_mainPairPoint_le_liftWeight j v
    { character := D.untwistedLiftChar j * upsilonU1 ^ n
      negWeight v := D.liftWeight j v - n
      tamePart := D.chiMLocal ^ (j : ℤ)
      z := D.mainPairPoint
      -- `n ≤ w j v`, so the subtraction in `negWeight` is not truncated
      hasWeight := ((D.untwistedLiftChar_hasWeight j).mul_upsilonU1_pow n).of_weight_eq <|
        funext fun v ↦ by
        have hn_le : n ≤ D.liftWeight j v := le_self_add.trans (h_le v)
        omega
      tamePart_eq_one := chiMLocal_zpow_eq_one_of_not_isChosen j
      z_mem := D.mainPairPoint_mem_Icc
      le_negWeight v := Nat.le_sub_of_add_le' (h_le v)
      negWeight_le v := (Nat.mono_cast (Nat.sub_le _ n)).trans (liftWeight_le_four_mul_b j v) }
  | some s =>
    { character := (upsilonU1 ^ D.signPoint s)⁻¹ * D.chiM ^ ((s : ℤ) * j)
      negWeight _ := D.signPoint s
      tamePart := D.chiMLocal ^ ((s : ℤ) * j)
      z := D.signPoint s
      hasWeight := by simpa using!
        (hasWeight_upsilonU1_pow (D.signPoint s)).inv.mul (D.chiM_hasWeight.zpow (s * j))
      tamePart_eq_one := chiMLocal_zpow_eq_one_of_not_isChosen ((s : ℤ) * j)
      z_mem := D.signPoint_mem_Icc s
      le_negWeight _ := le_rfl
      negWeight_le v := by
                have h_le : D.signPoint s ≤ D.liftWeight j v := by
                  grind [D.signPoint_mem_Icc s, D.k_add_t_add_one_le_liftWeight j v]
                exact (Nat.mono_cast h_le).trans (liftWeight_le_four_mul_b j v) }

/-- The product of the Hecke values for the three pairs `(ν, z)` of `exchangePair j`,
twisted by `ϑ`. A twist consists of a character `ϑ.toAutChar` of U(1)(𝔸) with a tame part that is
non-trivial at every place of its finite set of places `ϑ.Q`. The factor of a pair is the real
number `Exchange.lValueProd` for the set of the chosen places and the places of `ϑ.Q`, the
character `(ν χ')⁻¹` and the integer `z`. Here `χ'` is `ϑ.toAutChar` for the pair `none` and
`ϑ.toAutChar ^ s` for the pair of sign `s`. -/
noncomputable def heckeValueProd (ϑ : D.Twist) : ℂ :=
  ∏ i : Option ℤˣ, (Exchange.lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q)
    ((exchangePair j i).character * ϑ.toAutChar ^ ((i.getD 1 : ℤˣ) : ℤ))⁻¹ (exchangePair j i).z : ℝ)

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.EdgePairEvaluation
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Grading end GRHReadable.New.Grading
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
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

/-!
## Grade zero parts and equivariant splittings of the seesaw

Three hermitian spaces `V, V', V''` are each presented (`New.Grading`) as a definite part `X`, `X'`,
`X₀` plus a string of basis vectors. They are graded by `New.Grading.gradeOf`, which is zero on the
definite part. The three unitary groups act on data on `Hom (V', V⁻ ⊕ V'')` by
`New.Seesaw.tripleWeil`. For a splitting `D` of a space (`New.Space.Splitting`), `D.zeroTerm` is the
constant term along its isotropic frame, and `New.Seesaw.zeroTermFin D` is its finite part.
-/

section EdgePair

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.GRHReadable.New.Space _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Grading _root_.GRHReadable.New.Space.Splitting

variable {E ι ι' ι'' X X' X'' X₀ q : Type} [Field E] [CMType E] [WeilData E] [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι''] [Fintype X]
  [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] [Fintype X₀]
  [DecidableEq X₀] [Fintype q] [DecidableEq q] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
  {s s' s'' : ℕ} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} {N p : E}
  (Y : Grading V N X s) (Y' : Grading V' N X' s') (Y'' : Grading V'' N X₀ s'')

variable {w : ι → ℤ} (X'' q)

/-! ### Pairs of consecutive edges -/

variable {X'' q Y Y' Y''}

namespace DoubleLiftData

/-! ### The finite evaluation and its equivariance -/

/-- The splitting of Hom(V', V⁻ ⊕ V'') that removes first the maps of nonzero degree, then the
maps into the hyperbolic planes, leaving Hom(X', X⁻ ⊕ X''). -/
def splitting (D : DoubleLiftData X'' q Y Y' Y'') : (V'.hom (flipSum V V'')).Splitting
    ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))
    ({i : (ι ⊕ ι'') × ι' // 0 < (Y.gradeOf ⊕ᵥ Y''.gradeOf) i.1 - Y'.gradeOf i.2} ⊕ q × X') :=
  D.homZeroPart.splitting.comp ((removePlanes q _).homTarget (stdSpace E X'))

open scoped _root_.GRHReadable.TensorProduct _root_.TensorProduct in
/-- The linear map on joined finite data for `Hom(V, V')` and `Hom(V', V'')`. It translates by (T*,
T'), takes the finite constant term along `New.Seesaw.DoubleLiftData.splitting`, and splits the
result by a left inverse of `arrowTensor` into data for `Hom(X, X')` and `Hom(X', X'')`. -/
def finEval (D : DoubleLiftData X'' q Y Y' Y'') : 𝒮 (V'.hom (flipSum V V'')) →ₗ[ℂ]
    ((stdSpace E X).hom (stdSpace E X')).finitePart ⊗[ℂ]
      ((stdSpace E X').hom (stdSpace E X'')).finitePart :=
  arrowTensor.leftInverse ∘ₗ
    (zeroTermFin D.splitting ∘L finHeisenbergOp _ (stackedStringMapFin Y Y' Y'')).toLinearMap

end DoubleLiftData

/-! ### The two kinds of pairs -/

end EdgePair

end New.Seesaw

/-! ## Gradings of the Y_k and evaluation of consecutive pairs of edges -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.SeriesPeriod
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Poincaré map as a Poincaré series of the Bessel function

There are a real point `g₀` and a linear form `t` for which the form `D.poincareAt g₀ t φ`, which
represents the Bessel period of `φ`, is the Poincaré series of the Bessel function; the map
`D.poincare` is defined by such a choice. Pair the series with a form `y` of the conjugate type.
Unfolding gives a sum over the classes `c` of integrals over `U_c \ G(F_∞)`. Insert the integral
formula of the Bessel function, an integral over `R(F_∞)`, and move the quotient by `U_c` to that
variable; the conjugate kernel reproduces `y`, and the sum
`∑_c ∫_{U_c \ R(F_∞)} 𝒲 (s, h_c) y (s g₀, h_c) ds` remains. The period is a multiple of the same
sum, because `[R] / J'` is the disjoint union of the `U_c \ R(F_∞)`.

Notions from other files:
* `S.Fits V l kw Y η`: the space `V` with the grading `Y` and the central element `η` fits the
  filling data `S`; it identifies the adelic group of `V` with that of `S`.
* `h.poincareSeries φ`: the series `g ↦ ∑_a φ_a ∑_{γ ∈ G(F)} h.cutBessel a (γ g)`, where `a` runs
  over the pairs `(c, i)` of a class and a coordinate, and `h.cutBessel (c, i)` is `β_c` times the
  `i`-th coordinate of the Bessel function on `G(F_∞) × h_c J` and zero elsewhere.
* `Y.besselGroup`, `Y.unipotent`, `Y.inclX`: the group `R(𝔸)`, its unipotent radical and the
  inclusion of `H(𝔸)`, the unitary group of the form on the part `𝔰.κ` of the basis;
  `Y.ratBessel` is `R(F)`, `Y.besselReal` is `R(F_∞)`, `Y.besselFin` is `R(𝔸_fin)`, and
  `Y.besselMeasure` computes integrals over `[R] = R(F) \ R(𝔸)`.
* `J = S.stdPrincipalLevel` is the principal level, and `J' = R(𝔸_fin) ∩ J`.
* `h_c = h.classPoint c`, `U_c = S.classUnipotent c`, `β_c = S.classCutoff c`: the image in
  `R(𝔸_fin)` of `c.out * η⁻¹`, with `c.out` the representative of the class `c`; the group of
  rational unipotents `u` with `h_c⁻¹ u h_c ∈ J`; and a weight at the infinite places whose
  translates under `U_c` add up to one. An integral over a quotient by `U_c` is written as an
  integral against `β_c`.
* `h.besselChar`: the character of `R(𝔸)` given by the entries at the simple roots. The hypothesis
  `hj_genericConst` is `ȷ Y.genericConst = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`, `M = S.M`,
  `ϖ = S.deltaE` and `Y.genericConst` the constant of `ψ_U = Y.unipotentChar`; it makes
  `h.besselChar` equal to `ψ_U` on `U(𝔸)`.
* `Y.sourceFn t φ`: the function `𝒲 (u a) = ψ_U (u) t (ǎ_∞⁻¹ φ (a_fin))` on `R(𝔸)`, where `ǎ_∞`
  is the action `conjWeylRep` of the real component `a_∞` of `a`.

## Relation to the literature

Unfolding a Poincaré series against an automorphic form is standard.
-/

noncomputable section

section Fits

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.AddChar _root_.AddChar _root_.GRHReadable.Function _root_.Function _root_.Fin _root_.Matrix.Fin

namespace New.Filling.Fits

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {ε : 𝔰.BesselIndex → ℤˣ} {l : NumberField.InfinitePlace E → HCParam ε}
  {kw : NumberField.InfinitePlace E → ℕ → ℕ} {V : Space E 𝔰.BesselIndex ε}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ} [DiscreteSeries.UnitarySignFrame 𝔰 ε]

/-! ### Rational points and the character of `R(𝔸)` -/

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ComplexConjugate

/-! ### The points `h_c` and the groups `U_c` -/

/-- An element `u` of `U_c` moves `(x, h_c)` to `(u_∞ x, h_c)` up to a right factor in the principal
level, namely `h_c⁻¹ u_fin h_c`. -/
lemma exists_ratEquiv_mul_classPoint (h : S.Fits V l kw Y η) {c : S.Classes}
    (u : S.classUnipotent c) :
    ∃ k : Y.besselFin, (k : Gf E 𝔰.BesselIndex) ∈ S.stdPrincipalLevel ∧ ∀ x : GInf E ε,
      (h.ratEquiv u : New.G E ε) * (x, h.classPoint c) =
        (h.classUnipotentToReal c u * x, h.classPoint c) * (1, (k : Gf E 𝔰.BesselIndex)) := by
  obtain ⟨-, hu_level⟩ := mem_inf.mp u.2
  have hu : (h.ratEquiv u : New.G E ε).2 ∈ Y.besselFin :=
    Y.snd_mem_besselFin (h.ratEquiv_classUnipotent_mem_besselGroup u)
  have hc : h.classPoint c ∈ Y.besselFin := h.classPoint_mem_besselFin c
  refine ⟨⟨(h.classPoint c)⁻¹ * ((h.ratEquiv u : New.G E ε).2 * h.classPoint c),
    mul_mem (inv_mem hc) (mul_mem hu hc)⟩, ?_, fun x ↦ by simp [classUnipotentToReal, Prod.mul_def]⟩
  rw [inv_classPoint_mul_mem_iff, map_mul, finiteEquiv_eq_conj_adelicToFin, adelicEquiv_ratEquiv]
  simpa [classPoint, ratToFin, mul_assoc] using hu_level

/-! ### The Bessel function as an integral over `R(F_∞)` -/

/-- **Moving the quotient by `U_c` from `G(F_∞)` to `R(F_∞)`.** Suppose `V` fits the admissible
filling data `S`, and let `G(F_∞) = GInf E ε` and `R(F_∞) = Y.besselReal`. Let `y` be a form of type
`e` (`V.IsForm e y`), for an integrable continuous `e`, and of level `S.stdPrincipalLevel`. Let `W`
on `R(F_∞)` be measurable, left invariant under `U_c` and integrable over `U_c \ R(F_∞)`. Then
`∫_{U_c \ G(F_∞)} (∫_{R(F_∞)} e (g₀⁻¹ s⁻¹ x) W (s) ds) y (x, h_c) dx` equals
`∫_{U_c \ R(F_∞)} W (s) y (s g₀, h_c) ds`. -/
lemma integral_classCutoff_integral_mul [WeilData E]
    (h : S.Fits V l kw Y η) [S.IsAdmissible] (c : S.Classes)
    {e : GInf E ε → ℂ} (he_cont : Continuous e) (he : Integrable e) (g₀ : GInf E ε)
    {y : New.G E ε → ℂ} (hy : V.IsForm e y)
    (hy_level : HasLevel y S.stdPrincipalLevel.toSubgroup)
    {W : Y.besselReal → ℂ} (hW : Measurable W)
    (hW_inv : ∀ (u : S.classUnipotent c) (s : Y.besselReal),
      W (h.classUnipotentToReal c u * s) = W s)
    (hW_int : Integrable
      (fun s : Y.besselReal ↦ (S.classCutoff c (h.realHomeomorph s)).toReal • W s) haar) :
    ∫ x : GInf E ε, (S.classCutoff c (h.realHomeomorph x)).toReal •
        (∫ s : Y.besselReal, e (g₀⁻¹ * s.1⁻¹ * x) * W s ∂haar) * y (x, h.classPoint c) =
      ∫ s : Y.besselReal, (S.classCutoff c (h.realHomeomorph s)).toReal •
        (W s * y (s * g₀, h.classPoint c)) ∂haar := by
  let F (p : Y.besselReal × GInf E ε) : ℂ :=
    W p.1 * (e (g₀⁻¹ * p.1.1⁻¹ * p.2) * y (p.2, h.classPoint c))
  have hy_cont : Continuous y := hy.continuous
  have hF_inv (u : S.classUnipotent c) (s : Y.besselReal) (x : GInf E ε) :
      F (h.classUnipotentToReal c u * s, h.classUnipotentToReal c u * x) = F (s, x) := by
    obtain ⟨k, hk, h_eq⟩ := h.exists_ratEquiv_mul_classPoint u
    have hy_inv : y (h.classUnipotentToReal c u * x, h.classPoint c) = y (x, h.classPoint c) := by
      rw [← hy_level k hk, ← h_eq, hy.rat_mul _ (h.ratEquiv u).2]
    simp [F, hW_inv, hy_inv, mul_assoc]
  -- All converges: `y` is bounded, `e` is integrable, and `W` is integrable over `U_c \ R(F_∞)`.
  have hF_int : Integrable (fun p ↦
      (S.classCutoff c (h.realHomeomorph p.1)).toReal • F p) (haar.prod volume) := by
    obtain ⟨C, hC⟩ := hy.bounded
    have hy_meas : AEStronglyMeasurable
        (fun p : Y.besselReal × GInf E ε ↦ y (p.2, h.classPoint c)) (haar.prod volume) := by
      fun_prop
    simpa only [F, smul_mul_assoc, mul_assoc] using
      (integrable_mul_comp_inv_mul hW_int he g₀⁻¹).mul_bdd hy_meas (.of_forall fun p ↦ hC _)
  -- The kernel `e` reproduces `y`.
  have h_fix (s : Y.besselReal) : ∫ x : GInf E ε, F (s, x) = W s * y (s * g₀, h.classPoint c) := by
    rw [← congrFun (hy.realConv_eq he) (s * g₀, h.classPoint c), realConv, ← integral_const_mul,
      ← integral_mul_left_eq_self _ (s * g₀ : GInf E ε)]
    simp [F, mul_assoc]
  calc _ = ∫ x, (S.classCutoff c (h.realHomeomorph x)).toReal • ∫ s, F (s, x) ∂haar := by
        simp only [F, smul_mul_assoc, ← integral_mul_const, mul_assoc, mul_left_comm (W _)]
    _ = ∫ s, (S.classCutoff c (h.realHomeomorph s.1)).toReal • (∫ x, F (s, x)) ∂haar :=
        integral_cutoff_swap volume haar (h.classUnipotentToReal c) (by fun_prop)
          (h.tsum_classCutoff_realHomeomorph c) (by fun_prop) hF_inv hF_int
    _ = _ := by simp only [h_fix]

/-! ### The period, class by class -/

/-- Suppose `V` fits `S` (`h`). Let `k` be a point of `Y.besselFin` that lies in the principal level
`S.stdPrincipalLevel`. Then `(1, k) = u * Y.inclX (1, a)` for some `a` in the level `S.sourceLevel`
and some `u` in the unipotent subgroup `Y.unipotent` of the grading with `h.besselChar u = 1`. -/
lemma exists_eq_unipotent_mul_inclX (h : S.Fits V l kw Y η) [S.IsAdmissible]
    {k : Gf E 𝔰.BesselIndex} (hk : k ∈ Y.besselFin) (hk_level : k ∈ S.stdPrincipalLevel) :
    ∃ u ∈ Y.unipotent, ∃ a ∈ S.sourceLevel,
      h.besselChar u = 1 ∧ ((1, k) : New.G E ε) = u * Y.inclX (1, a) := by
  -- Take the finite parts of the two factors of `(1, k)` in `R = U ⋊ H`.
  let a : Gf E 𝔰.κ := (Y.leviPart ⟨(1, k), hk⟩).2
  let u : New.G E ε := (1, k * (Y.inclXFin a)⁻¹)
  have hu : u ∈ Y.unipotent := by
    have h_snd : (Y.inclX (Y.leviPart ⟨(1, k), hk⟩)).2 = Y.inclXFin a :=
      (congrArg Prod.snd (Y.inclX_mk_one_snd _)).symm
    simpa [h_snd] using Y.mk_one_snd_mem_unipotent (Y.mul_inv_inclX_leviPart_mem ⟨(1, k), hk⟩)
  have hu_conj : h.finiteEquiv u.2 ∈ besselU := by
    rw [finiteEquiv_eq_conj_adelicToFin]
    -- The group `besselS`, which contains the image of `η⁻¹`, normalizes `besselU`.
    simpa using (besselS_le_normalizer_besselU (mem_partialUnitriangularGroup_of_mem_floorGroup
      (inclHFin_mem_besselH η⁻¹)) _).1 (h.adelicToFin_adelicEquiv_mem_besselU hu)
  have hk' : h.finiteEquiv u.2 * S.inclHFin a ∈ S.principalLevel := by
    simpa [u, finiteEquiv_inclXFin] using h.mem_stdPrincipalLevel_iff.mp hk_level
  -- The factor in `H` of an element of the level lies in the level, and then so does `u`.
  have ha : S.inclHFin a ∈ S.principalLevel := by
    rw [principalLevel_eq_unitaryLevel] at hk' ⊢
    exact mem_unitaryLevel_of_besselU_mul hu_conj (inclHFin_mem_besselH a) hk'
  have h_char : S.unipotentChar (S.adelicToFin (h.adelicEquiv u)) = S.unipotentChar 1 :=
    unipotentChar_eq_of_mem_principalLevel (one_mem _)
      (h.adelicToFin_adelicEquiv_mem_besselU hu) η <| by
      rw [← finiteEquiv_eq_conj_adelicToFin]
      simpa using mul_mem hk' (inv_mem ha)
  refine ⟨u, hu, a, IsAdmissible.sourceLevel_eq.ge ha, ?_, by simp [u, Y.inclX_inr]⟩
  -- The real part of `u` is trivial, so the adelic character at `u` is the finite character.
  have h_real : S.adelicToInf (h.adelicEquiv u) = 1 := by
    simpa [u] using (h.realHomeomorph_mul u 1).symm
  have h_quot : h.besselChar u / S.unipotentChar (S.adelicToFin (h.adelicEquiv u)) = 1 := by
    rw [besselChar, ← S.prod_wave_simpleRootSum_adelicToInf, h_real]
    simp [simpleRootSum_eq_zero_of_mem_besselH (one_mem _), wave]
  rwa [h_char, unipotentChar_one, div_one] at h_quot

/-- Suppose `V` fits `S` (`h`), `S` is admissible and `ȷ c = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`,
`c = Y.genericConst`, `M = S.M`, `ϖ = S.deltaE`. Let `t` be a linear functional and `ψ` an algebraic
form fixed by `S.sourceLevel`. Let `𝒲 = Y.sourceFn t (algFormRep kw 0 η ψ)`, built from the
translate of `ψ` by `η`. Then `𝒲 (r * Y.besselProdEquiv (1, k)) = 𝒲 (r)` for `r` in `Y.besselGroup`
and `k` in `Y.besselFin` lying in the principal level `S.stdPrincipalLevel`. -/
lemma sourceFn_mul_of_mem_stdPrincipalLevel [WeilData E] (h : S.Fits V l kw Y η) [S.IsAdmissible]
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹)
    (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ)
    (ψ : levelSpace (algFormRep kw 0) S.sourceLevel) (r : Y.besselGroup) {k : Y.besselFin}
    (hk : (k : Gf E 𝔰.BesselIndex) ∈ S.stdPrincipalLevel) :
    Y.sourceFn t (algFormRep kw 0 η ψ.1) (r * Y.besselProdEquiv (1, k)) =
      Y.sourceFn t (algFormRep kw 0 η ψ.1) r := by
  obtain ⟨u, hu, a, ha, h_char, h_eq⟩ := h.exists_eq_unipotent_mul_inclX k.2 hk
  let u' : Y.besselGroup := ⟨u, Y.unipotent_le_besselGroup hu⟩
  have h_split : Y.besselProdEquiv (1, k) = u' * ⟨_, Y.inclX_mem_besselGroup (1, a)⟩ :=
    Subtype.ext h_eq
  have h_fix : algFormRep kw 0 a (algFormRep kw 0 η ψ.1) = algFormRep kw 0 η ψ.1 := by
    have h_level : algFormRep kw 0 a ψ.1 = ψ.1 := by simpa using ψ.2 ⟨a, ha⟩
    rw [← Module.End.mul_apply, ← map_mul, ← (h.central a).eq, map_mul, Module.End.mul_apply,
      h_level]
  rw [h_split, ← mul_assoc, Y.sourceFn_mul_inclX, h_fix,
    h.sourceFn_eq_besselChar_mul hj_genericConst, h.sourceFn_eq_besselChar_mul hj_genericConst,
    map_mul, (Y.leviPart_eq_one_iff (r := u')).mpr hu, mul_one,
    Subgroup.coe_mul, h.besselChar_mul r.2 u'.2, h_char, mul_one]

variable [WeilData E]

/-- Suppose `V` fits `S` (`h`). The sum over classes `c` of `h.classWeight c r` is a cutoff for the
action of `R(F) = Y.ratBessel` on `R(𝔸) = Y.besselGroup`: it is measurable and sums to 1 over each
`R(F)`-orbit. -/
lemma isCutoff_sum_classWeight (h : S.Fits V l kw Y η) [S.IsAdmissible] :
    IsCutoff (count : Measure (Y.ratBessel.subgroupOf Y.besselGroup))
      fun r : Y.besselGroup ↦ ∑ c : S.Classes, h.classWeight c r := by
  refine ⟨by fun_prop, fun r ↦ ?_⟩
  rw [lintegral_count]
  -- Move `r` into `G(F_∞) × h_d J`.
  wlog hr : ∃ d : S.Classes, (h.classPoint d)⁻¹ * (r : New.G E ε).2 ∈ S.stdPrincipalLevel
    generalizing r with h_moved
  · obtain ⟨γ, hγ, hγr⟩ := h.exists_ratBessel_mul_mem_coset r
    let γ' : Y.ratBessel.subgroupOf Y.besselGroup := ⟨⟨γ, (mem_inf.mp hγ).2⟩, hγ⟩
    rw [← (Equiv.mulRight γ').tsum_eq]
    simpa only [Equiv.coe_mulRight, mul_smul] using h_moved (γ' • r) hγr
  obtain ⟨d, hd⟩ := hr
  -- Only the class `d` and the elements of `U_d` contribute, and they give `∑_u β_d (u r_∞) = 1`.
  let ι (u : S.classUnipotent d) : Y.ratBessel.subgroupOf Y.besselGroup :=
    have hu := h.ratEquiv_classUnipotent_mem_besselGroup u
    ⟨⟨h.ratEquiv u, hu⟩, (h.ratEquiv u).2, hu⟩
  have hι : Injective ι := fun u u' h_eq ↦ Subtype.ext <| h.ratEquiv.injective <|
    Subtype.ext (congrArg (fun γ ↦ (γ.1 : New.G E ε)) h_eq)
  have h_ne (γ) (c : S.Classes) (hc : h.classWeight c (γ • r) ≠ 0) : c = d ∧ γ ∈ Set.range ι := by
    obtain ⟨rfl, u, hu⟩ := h.eq_and_exists_classUnipotent_of_mem_coset hd γ.2
      (by_contra fun h_not ↦ hc (ite_eq_right h_not))
    exact ⟨rfl, u, Subtype.ext (Subtype.ext hu)⟩
  have h_term (u : S.classUnipotent d) : h.classWeight d (ι u • r) =
      S.classCutoff d (h.realHomeomorph (h.classUnipotentToReal d u * (r : New.G E ε).1)) := by
    obtain ⟨k, hk, h_eq⟩ := h.exists_ratEquiv_mul_classPoint u
    have h_fin : (h.ratEquiv u : New.G E ε).2 * h.classPoint d = h.classPoint d * k :=
      congrArg Prod.snd (h_eq 1)
    have h_mem : (h.classPoint d)⁻¹ * ((h.ratEquiv u : New.G E ε).2 * (r : New.G E ε).2) ∈
        S.stdPrincipalLevel := by
      simpa [eq_mul_inv_of_mul_eq h_fin, mul_assoc] using mul_mem hk hd
    exact ite_eq_left h_mem
  calc ∑' γ : Y.ratBessel.subgroupOf Y.besselGroup, ∑ c, h.classWeight c (γ • r)
      = ∑' γ : Y.ratBessel.subgroupOf Y.besselGroup, h.classWeight d (γ • r) :=
        tsum_congr fun γ ↦ sum_eq_single d fun c hc ↦
          by_contra fun h_nonzero ↦ hc (h_ne γ c h_nonzero).1
    _ = ∑' u : S.classUnipotent d, h.classWeight d (ι u • r) :=
        (hι.tsum_eq fun γ hγ ↦ (h_ne γ d hγ).2).symm
    _ = 1 := by simp only [h_term, tsum_classCutoff_realHomeomorph]

/-- **The quotient `[R] / J'` is the disjoint union of the `U_c \ R(F_∞)`.** Suppose `V` fits the
admissible filling data `S`.

There is a constant `volJ' ≠ 0` such that, with `J' = R(𝔸_fin) ∩ J` and `R(𝔸_fin) = Y.besselFin`,
the following holds for every measurable function `F` on `R(𝔸)` that is left invariant under `R(F)`,
right invariant under `J'` and integrable over `[R]`. Each function `s ↦ F (s, h_c)` is integrable
over `U_c \ R(F_∞)`, and `∫_{[R]} F = volJ' ∑_c ∫_{U_c \ R(F_∞)} F (s, h_c) ds`. -/
theorem exists_integral_besselMeasure_eq_sum (h : S.Fits V l kw Y η) [S.IsAdmissible] :
    ∃ volJ' : ℝ, volJ' ≠ 0 ∧ ∀ {F : Y.besselGroup → ℂ}, Measurable F →
      (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft F →
      (∀ (r : Y.besselGroup) (k : Y.besselFin), (k : Gf E 𝔰.BesselIndex) ∈ S.stdPrincipalLevel →
        F (r * Y.besselProdEquiv (1, k)) = F r) →
      Integrable F Y.besselMeasure →
        (∀ c : S.Classes, Integrable (fun s : Y.besselReal ↦
          (S.classCutoff c (h.realHomeomorph s)).toReal • F (h.classSection c s)) haar) ∧
        ∫ r : Y.besselGroup, F r ∂Y.besselMeasure =
          volJ' * ∑ c : S.Classes, ∫ s : Y.besselReal,
            (S.classCutoff c (h.realHomeomorph s)).toReal • F (h.classSection c s) ∂haar := by
  -- Compute the integral over `[R]` with the cutoff `∑_c classWeight c`. The term of `c` lives on
  -- `R(F_∞) × h_c J'`, where `F` depends only on the real point.
  have : IsLevel S.stdPrincipalLevel.toSubgroup := ⟨levelOf_le_stdLevel, S.stdPrincipalLevel.isOpen⟩
  obtain ⟨volJ', h_vol, h_coset⟩ :=
    Y.exists_integral_eq_mul_integral_besselReal S.stdPrincipalLevel.toSubgroup
  refine ⟨volJ', h_vol, fun {F} hF hF_rat hF_level hF_int ↦ ?_⟩
  let Φ (c : S.Classes) (s : Y.besselReal) : ℂ :=
    (S.classCutoff c (h.realHomeomorph s)).toReal • F (h.classSection c s)
  have h_cut : IsCutoff (count : Measure (Y.ratBessel.subgroupOf Y.besselGroup))
      fun r : Y.besselGroup ↦ ∑ c : S.Classes, h.classWeight c r := h.isCutoff_sum_classWeight
  have h_inv (γ : Y.ratBessel.subgroupOf Y.besselGroup) (r : Y.besselGroup) : F (γ • r) = F r :=
    hF_rat γ γ.2 r
  have h_fin : ∀ᵐ r : Y.besselGroup ∂haar, ∑ c, h.classWeight c r < ⊤ := h_cut.ae_cutoff_lt_top
  have h_int (c : S.Classes) : Integrable (fun r ↦ (h.classWeight c r).toReal • F r) haar := by
    have h_sum : Integrable (fun r ↦ (∑ c, h.classWeight c r).toReal • F r) haar :=
      (h_cut.integrable_orbitMeasure_iff h_inv hF).mp hF_int
    refine h_sum.mono (by fun_prop) (h_fin.mono fun r hr ↦ ?_)
    simp only [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    gcongr
    exacts [hr.ne, Finset.single_le_sum (f := fun c ↦ h.classWeight c r) (by simp) (by simp)]
  have h_prod (c : S.Classes) (s : Y.besselReal) (k : Y.besselFin) :
      (h.classWeight c (h.classSection c s * Y.besselProdEquiv (1, k))).toReal •
          F (h.classSection c s * Y.besselProdEquiv (1, k)) =
        Φ c s * (S.stdPrincipalLevel.toSubgroup : Set (Gf E 𝔰.BesselIndex)).indicator 1 k.1 := by
    by_cases hk : k.1 ∈ S.stdPrincipalLevel
    · rw [hF_level _ k hk]
      simp [Φ, classWeight, classSection, Grading.besselProdEquiv, hk]
    · simp [classWeight, classSection, Grading.besselProdEquiv, hk]
  have h_class (c : S.Classes) : Integrable (Φ c) haar ∧
      ∫ r, (h.classWeight c r).toReal • F r ∂haar = volJ' * ∫ s, Φ c s ∂haar :=
    h_coset ⟨h.classPoint c, h.classPoint_mem_besselFin c⟩ (fun s k ↦ by
      simpa only [classSection, ← map_mul, Prod.mk_mul_mk, mul_one] using h_prod c s k) (h_int c)
  refine ⟨fun c ↦ (h_class c).1, ?_⟩
  calc ∫ r, F r ∂Y.besselMeasure
      = ∫ r, (∑ c, h.classWeight c r).toReal • F r ∂haar := h_cut.integral_orbitMeasure h_inv
    _ = ∫ r, ∑ c, (h.classWeight c r).toReal • F r ∂haar := by
        refine integral_congr_ae (h_fin.mono fun r hr ↦ ?_)
        simp only [ENNReal.toReal_sum fun c hc ↦ (ENNReal.sum_lt_top.mp hr c hc).ne,
          Finset.sum_smul]
    _ = ∑ c, ∫ r, (h.classWeight c r).toReal • F r ∂haar :=
        integral_finsetSum _ fun c _ ↦ h_int c
    _ = _ := by simp only [fun c ↦ (h_class c).2, Finset.mul_sum, Φ]

/-! ### The series represents the period -/

/-- **The Poincaré series represents a Bessel period.** Suppose `V` with the grading `Y` fits the
admissible filling data `S`: the type, the indexing and the lattice of `V` agree with those of `S`,
up to the central element `η` of `H(𝔸_fin)`. Let `ȷ Y.genericConst = -(M ϖ)⁻¹`, with
`ȷ = WeilData.j`, `M = S.M` and `ϖ = S.deltaE`, so that the character of the filling data is `ψ_U`.
There are a real point `g₀` and a linear form `t` with `∫_{[G]} y · 𝒫 ψ = ∫_{[R]} 𝒲 (r) y (r g₀) dr`
for every source form `ψ` and every form `y` of the conjugate type and principal level. Here `𝒫 ψ`
is the series over `G(F)` of the Bessel function, with coefficients the values
`h.sourceFormCoords ψ` of `ψ` at the class representatives, and `𝒲` is `sourceFn t` of the translate
of `ψ` by `η`. -/
theorem exists_integral_poincareSeries_eq_period (h : S.Fits V l kw Y η) [S.IsAdmissible]
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹) :
    ∃ (g₀ : GInf E ε) (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ),
      ∀ (ψ : levelSpace (algFormRep kw 0) S.sourceLevel) {y : New.G E ε → ℂ},
        V.IsForm (star (typeKernel l ε)) y → HasLevel y S.stdPrincipalLevel.toSubgroup →
        ∫ x : New.G E ε, (y * h.poincareSeries (h.sourceFormCoords ψ)) x ∂V.Γ.quotMeasure =
          ∫ r : Y.besselGroup, Y.sourceFn t (algFormRep kw 0 η ψ.1) r *
            y (r.1 * (g₀, 1)) ∂Y.besselMeasure := by
  -- Both sides are multiples of `∑_c ∫_{U_c \ R(F_∞)} 𝒲 (s, h_c) y (s g₀, h_c) ds`; the ratio of
  -- the two factors goes into the linear form.
  obtain ⟨g₀, t, h_bessel⟩ := h.exists_dotProduct_besselFn_eq_integral hj_genericConst
  obtain ⟨volJ', h_vol, h_classes⟩ := h.exists_integral_besselMeasure_eq_sum
  let volJ : ℝ := volume.real S.stdPrincipalLevel.carrier
  refine ⟨g₀, (volJ / volJ' : ℂ) • t, fun ψ y hy hy_level ↦ ?_⟩
  let W : Y.besselGroup → ℂ := Y.sourceFn t (algFormRep kw 0 η ψ.1)
  have hW : Y.IsEquivariant W := Y.isEquivariant_sourceFn (odd_two_mul_add_one _) _ _
  have hW_cont : Continuous W := hW.continuous
  have hy_cont : Continuous y := hy.continuous
  have hW_rat : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft W :=
    fun γ hγ ↦ hW.rat_mul γ (mem_subgroupOf.mp hγ).1
  have hW_level (r) (k : Y.besselFin) (hk : k.1 ∈ S.stdPrincipalLevel) :
      W (r * Y.besselProdEquiv (1, k)) = W r :=
    h.sourceFn_mul_of_mem_stdPrincipalLevel hj_genericConst t ψ r hk
  -- The function `𝒲` is integrable over each `U_c \ R(F_∞)`, since `[R]` is compact.
  obtain ⟨hW_int, -⟩ := h_classes hW_cont.measurable hW_rat hW_level
    (integrable_of_isCocompact Y.isCocompact_ratBessel hW_cont hW_rat)
  have hW_inv (c : S.Classes) (u : S.classUnipotent c) (s : Y.besselReal) :
      W (h.classSection c (h.classUnipotentToReal c u * s)) = W (h.classSection c s) := by
    obtain ⟨k, hk, h_eq⟩ := h.exists_ratEquiv_mul_classPoint u
    let γ : Y.besselGroup := ⟨h.ratEquiv u, h.ratEquiv_classUnipotent_mem_besselGroup u⟩
    have h_move : γ * h.classSection c s = h.classSection c (h.classUnipotentToReal c u * s) *
        Y.besselProdEquiv (1, k) := Subtype.ext (h_eq s)
    rw [← hW_level _ k hk, ← h_move, hW.rat_mul γ (h.ratEquiv u).2]
  -- The period integrates a function `F` on `[R]` that is right invariant under `J'`.
  let F (r : Y.besselGroup) : ℂ := W r * y (r.1 * (g₀, 1))
  have hF_rat : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft F := fun γ hγ r ↦ by
    simp [F, hW_rat γ hγ r, mul_assoc, hy.rat_mul _ (mem_subgroupOf.mp hγ).1]
  have hF_level (r) (k : Y.besselFin) (hk : k.1 ∈ S.stdPrincipalLevel) :
      F (r * Y.besselProdEquiv (1, k)) = F r := by
    simp only [F, hW_level r k hk, ← hy_level k hk (r.1 * (g₀, 1))]
    simp [Grading.besselProdEquiv, mul_assoc]
  obtain ⟨-, h_period⟩ :=
    h_classes (by fun_prop) hF_rat hF_level (hW.integrable_mul hy.toIsAutomorphic (g₀, 1))
  calc _ = (volJ : ℂ) * ∑ c, ∫ x, (S.classCutoff c (h.realHomeomorph x)).toReal •
          (∫ s : Y.besselReal, conj (typeKernel l ε (g₀⁻¹ * s.1⁻¹ * x)) *
            W (h.classSection c s) ∂haar) * y (x, h.classPoint c) := by
        simpa only [W, ← h_bessel, dotProduct, sourceFormCoords_apply, Pi.mul_apply] using
          integral_mul_poincareSeries_eq_sum_classes (X := h) (h.sourceFormCoords ψ) hy hy_level
    _ = (volJ : ℂ) * ∑ c, ∫ s : Y.besselReal, (S.classCutoff c (h.realHomeomorph s)).toReal •
          (W (h.classSection c s) * y (s * g₀, h.classPoint c)) ∂haar := by
        congr 2 with c
        exact h.integral_classCutoff_integral_mul c h.isIdempotentKernel.continuous.star
          ((starL' ℝ).integrable_comp_iff.2 h.isIdempotentKernel.integrable) g₀ hy hy_level
          (by unfold classSection; fun_prop) (hW_inv c) (hW_int c)
    _ = (volJ / volJ' : ℂ) * ∫ r : Y.besselGroup, F r ∂Y.besselMeasure := by
        simp [h_period, ← mul_assoc, h_vol, F, classSection, Grading.besselProdEquiv]
    _ = _ := by simp only [F, W, Grading.sourceFn_smul_left, mul_assoc, integral_const_mul]

end New.Filling.Fits

end Fits

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- Let `D` be admissible data for the parameters `P`. They give the CM field `D.E`, the hermitian
spaces `X₀` and `Y₀`, the source forms and the filling data `D.filling` with their Bessel function.
For a real point `g` of the unitary group of `Y₀` and a linear form `t` on the space of values of
the source forms, `D.poincareAt g t φ` is the form on `Y₀` of the chosen type and level whose
Petersson product with every such form is the Bessel period of the source form `φ` (Riesz
representation). There are `g` and `t` such that, for every `φ`, it is the Poincaré series of the
Bessel function with the coefficients `D.sourceFormCoords φ`: the values at the class
representatives of the translate of `φ` by the central element `D.latticeScale 0`, in the
coordinates of the Bessel function. -/
theorem exists_poincareAt_eq_poincareMap_comp :
    ∃ (g : GInf D.E (D.signsY 0)) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ),
      D.poincareAt g t = D.filling_fits.poincareMap ∘ₗ D.sourceFormCoords.toLinearMap := by
  -- Both forms have the same inner product, the Bessel period, with every form `y`.
  have hj_genericConst : WeilData.j * (D.gradingY 0).genericConst =
      -(D.filling.M * D.filling.deltaE : D.E)⁻¹ := by
    have hj_ne_zero : (WeilData.j : D.E) ≠ 0 := WeilData.j_ne_zero
    simp [gradingY, filling, M, field]
  obtain ⟨g, t, h_period⟩ :=
    D.filling_fits.exists_integral_poincareSeries_eq_period hj_genericConst
  refine ⟨g, t, LinearMap.ext fun φ ↦ ext_inner_left ℂ fun y ↦ ?_⟩
  -- `D.sourceFormCoords φ` are the coordinates of the translate `ψ` of `φ` by the central element
  -- `D.latticeScale 0`; translating back by its inverse gives `φ`.
  let ψ : D.SourceForm := D.centralRep (D.latticeScale 0) φ
  have h_back : algFormRep D.columnCount 0 (scalarFin (D.X 0) (D.latticeScale 0))⁻¹ ψ.1 = φ.1 :=
    (algFormRep D.columnCount 0).inv_self_apply _ φ.1
  let f : New.G D.E (D.signsY 0) → ℂ := y.1
  have hf_form : (D.spaceY 0).IsForm (typeKernel D.paramW (D.signsY 0)) f := y.1.2
  have hf_level : HasLevel (star f) D.filling.stdPrincipalLevel.toSubgroup := by
    intro k hk x
    have h_fix : f (x * (1, k)) = f x :=
      (congrFun (congrArg Subtype.val (y.2 ⟨k, hk⟩)) x).trans (by simp [f])
    exact congrArg star h_fix
  calc inner ℂ y (D.poincareAt g t φ)
      = ∫ r : (D.gradingY 0).besselGroup, (D.gradingY 0).sourceFn t φ.1 r *
          star f (r.1 * (g, 1)) ∂(D.gradingY 0).besselMeasure := D.inner_poincareAt g t φ y
    _ = ∫ x : New.G D.E (D.signsY 0), (star f *
          D.filling_fits.poincareSeries (D.sourceFormCoords φ)) x
          ∂(D.spaceY 0).Γ.quotMeasure := by
        rw [← h_back]
        exact (h_period ψ hf_form.conj hf_level).symm
    _ = inner ℂ y (D.filling_fits.poincareMap (D.sourceFormCoords φ)) := by
        rw [← D.filling_fits.coe_poincareMap]
        rfl

/-- A chosen real point `g` at which, for a suitable linear form `t`, the form `D.poincareAt g t φ`
that represents the Bessel period of every source form `φ` is the Poincaré series of the Bessel
function. -/
def besselPoint : GInf D.E (D.signsY 0) := D.exists_poincareAt_eq_poincareMap_comp.choose

/-- A chosen linear form for which, at the point `D.besselPoint`, the Bessel period is represented
by the Poincaré series. -/
def besselForm : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ :=
  D.exists_poincareAt_eq_poincareMap_comp.choose_spec.choose

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.LiftVolumeHeight
attribute [-instance] _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.DescentPair end GRHReadable.New.DescentPair
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The cost of one lift: a height bound for Z_j(1)/Z_j(ξ^j)

The comparison operators `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` take lifts to forms orthogonal to the
false lifts. A tight frame of integral tuples writes them as sums of operators of rank one, so they
keep integrality away from `Q` and `U_1` is short (`IsComparisonOperator`). The product
`Z_j (ϑ) det (pr U_ϑ)` depends on the twist `ϑ` only through Hecke values. Eigenvalue bounds control
the denominator of `det (pr U_ϑ)` at `ι` and the conjugates of `det (pr U_1)`; this bounds the
height of `Z_j (1) / Z_j (ξ_ι ^ j)`, for m-fold twists `ξ_ι`.

Notions from other files:
* `D : Data P` fixes a CM field `E = D.E`, weights at its infinite places, a level, and the ranks:
  `m = D.m` lifts, from hermitian spaces `W_j = D.spaceW j` (`1 ≤ j ≤ m`) of rank `r = D.r` to the
  standard definite space `V_j` of rank `r + t`, where `t = D.t = 5 r`. The datum of the lift at a
  twist `ϑ` is `D.descentPair ϑ j`, and its `FormV` is the space of forms on `V_j`.
* `D.goodLift ϑ j` is the lift at the twist `ϑ` on the good forms on `W_j` (the range of the
  idempotent `D.e₀`), with values in the forms on `V_j`. `D.liftDeterminant ξ j`, written
  `Z_j (ξ ^ j)` for an m-fold twist `ξ`, is, at `ϑ = ξ ^ j`, the Gram determinant of this lift.
* `IsOrthogonalToFalseLifts O D.e₀ Z φ` says that the form `φ` is orthogonal to the false lifts: the
  forms that satisfy the conditions on a lift from `D.e₀` and lie in `Z`, here the complement of the
  lifts.
* `glue j ϑ` is the gluing map `glue_ϑ` from tuples of forms on `V°` (`FormTuples j`) to forms on
  `V_j`; `periodLift j` is `twistFactor j 1` times its adjoint after the lift, at the trivial twist.
  Here `V°` is the standard definite space with basis `D.SecondFactorIndex`.
* `heckeValueProd j ϑ` is a product of three real numbers `Exchange.lValueProd` (norms of places
  times squared moduli of partial Hecke `L`-values at integers), for the three characters of
  `exchangePair j` twisted by `ϑ` or its inverse.

## Relation to the literature

Bounding the norm of a lift by an integral form and a congruence denominator is known in the
literature for one eigenform.

Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; X. Zhang,
Special L-values and Selmer groups of Siegel modular forms of genus 2, 2018; Hida, Congruences of
cusp forms and special values of their zeta functions, 1981.
-/

namespace New.Data

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.ComplexConjugate _root_.IsAlgClosed _root_.Module _root_.Matrix.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DescentPair _root_.GRHReadable.New.Rows
open _root_.LinearMap _root_.GRHReadable.New.Space _root_.GRHReadable.New.«GL» _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.GRHReadable.New.Selmer _root_.IsUltrametricDist
open scoped _root_.ComplexOrder

section Operator

variable {P : Parameters} {D : Data P}

/-- A comparison operator for the lift from `W_j`: a family of operators `U_ϑ` on the forms on `V_j`
through which the lifts `Θ_ϑ = D.goodLift ϑ j` at the twists `ϑ` are compared with the untwisted
one. In the bound, `f = D.f` is the number of infinite places, `m = D.m` the number of lifts in the
chain and `b = D.b`, with `log b = D.logB`, the weight at the infinite places in `D.bPlaces`. -/
structure IsComparisonOperator (j : D.LiftIndex)
    (U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV) : Prop where
  /-- The ratio of the twisted to the untwisted Hecke values of the lift is not `0`. -/
  ratio_ne_zero (ϑ : D.Twist) : heckeValueProd j ϑ / heckeValueProd j 1 ≠ 0
  /-- `⟨Θ_ϑ y', U_ϑ Θ_ϑ y⟩` is this ratio times `⟨y', U° y⟩`, for a positive definite operator `U°`
  on the good forms that does not depend on `ϑ`. The shape of the ratio is given by
  `exists_heckeValueProd_eq_mul_prod_ratio`. -/
  exists_inner_eq : ∃ U₀ : End ℂ (D.goodForms (D.spaceW j)),
    (∀ y : D.goodForms (D.spaceW j), y ≠ 0 → 0 < inner ℂ y (U₀ y)) ∧
    ∀ (ϑ : D.Twist) (y' y : D.goodForms (D.spaceW j)),
      inner ℂ (D.goodLift ϑ j y') (U ϑ (D.goodLift ϑ j y)) =
        heckeValueProd j ϑ / heckeValueProd j 1 * inner ℂ y' (U₀ y)
  /-- `U_ϑ` takes lifts to forms that are orthogonal to the false lifts
  (`IsOrthogonalToFalseLifts`). -/
  isOrthogonalToFalseLifts (ϑ : D.Twist) (z : (D.goodLift ϑ j).range) :
    IsOrthogonalToFalseLifts (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).rangeᗮ (U ϑ z)
  /-- `U_ϑ` keeps integrality above every prime that does not divide `ϑ.normQ`, the product
  of the norms of the places in the set `Q` of `ϑ`. -/
  mem_integralForms (ϑ : D.Twist) (l : ℕ) [Fact l.Prime] (ι : PadicPlace l)
    (hl : l.Coprime ϑ.normQ) : ∀ φ ∈ integralForms ι, U ϑ φ ∈ integralForms ι
  /-- `U_1` multiplies norms at every `σ` by at most `exp (3 f m b log² b)`. -/
  normSqAt_le (φ : (D.descentPair (1 : D.Twist) j).FormV) (σ : ℂ ≃+* ℂ) :
    (U 1 φ).normSqAt σ ≤ exp (3 * (D.f * D.m * D.b * D.logB ^ 2)) ^ 2 * φ.normSqAt σ

/-- The operator `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`. Here `glue_ϑ = glue j ϑ`
is the linear map that builds a form on `V_j` from a tuple of forms on `V°`,
`hk = hookNumberMinus j` is the hook number of the diagram `μ⁻` (the weight of the forms on `V°`),
and `n_Aut = D.chosenGroupOrder` is a multiple of the orders of all stabilisers. -/
noncomputable def comparisonOp (j : D.LiftIndex) (ϑ : D.Twist) : End ℂ (D.descentPair ϑ j).FormV :=
  (D.chosenGroupOrder * hookNumberMinus j ^ 2 : ℂ) •
    glue j ϑ ∘ₗ (glue j ϑ).adjoint

end Operator

variable {P : Parameters} {D : Data P}

section Gluing

/-- The index set of the frame of tuples of forms on `V°`: an index `ChoiceIndex j` of a component
of the tuple (a matrix modulo `D.piM ^ 2` with a row choice), a class of `U(V°)` at principal level
`D.piM ^ 2`, and a basis tensor of the shape `μ⁻ = (untwistedDescentPair j).colsMinus`, the column
counts of the negative sign for the descent pair at the trivial twist. -/
abbrev TightFrameIndex (j : D.LiftIndex) : Type :=
  (ChoiceIndex j × D.SecondFactorClasses) ×
    ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus

end Gluing

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.ChainDatumExpansion
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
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

variable {D}

/-- Let `ϑ` be a twist and `Ψ` a chain datum for `ϑ`: coefficients on tuples `x` of translation
matrices whose glued tensor is invariant. Then the plain tensor
`φ♭ = ∑ x, Ψ x • ⊗ⱼ translateDatum x j` of the translated integral vacua is invariant too: under the
Weil actions of the theta kernels `D.liftKernel ϑ`, every tuple `b j ∈ D.levelX j` with `b m = 1`
fixes it. -/
lemma IsChainDatum.isInvariant_plainTensor {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (hΨ : IsChainDatum ϑ Ψ) : (plainTensor Ψ).IsInvariant ϑ := by
  let pr : D.ChainTensor →ₗ[ℂ] D.ChainTensor := TensorChain.map
    (fun i ↦ map (vacuumProjFinPart (D.homX (2 * i)) D.piNPlaces)
      (vacuumProjFinPart (D.homX (2 * i + 1)) D.piNPlaces)) (D.ϱ + 1)
  have h_pr : pr (gluedTensor Ψ) = plainTensor Ψ := by
    simp +contextual [pr, gluedTensor, plainTensor, gluedVacuum, Finsupp.sum,
      hΨ.mem_admissibleTranslations, D.vacuumProjFinPart_gluedDoubleLiftDatum ϑ]
  -- The levels are integral, so they commute with the projection.
  have h_comm (j : ℕ) (a : D.levelX j) (b : D.levelX (j + 1)) :
      (D.liftKernel ϑ j).ω (a, b) ∘ₗ vacuumProjFinPart (D.homX j) D.piNPlaces =
        vacuumProjFinPart (D.homX j) D.piNPlaces ∘ₗ (D.liftKernel ϑ j).ω (a, b) := by
    ext v : 2
    simp [liftKernel_ω, pairWeil_apply, omega_projOn,
      mem_stdLevel_iff.1 (D.isLevel_levelX.le a.property),
      mem_stdLevel_iff.1 (D.isLevel_levelX.le b.property)]
  intro b hb
  calc TensorChain.map (twoKernelAction (D.liftKernel ϑ) fun j ↦ b j) (D.ϱ + 1) (plainTensor Ψ)
    _ = pr (TensorChain.map (twoKernelAction (D.liftKernel ϑ) fun j ↦ b j) (D.ϱ + 1)
          (gluedTensor Ψ)) := by
      simp only [← h_pr, pr, gluedTensor, gluedVacuum, Finsupp.sum, map_sum, map_smul,
        TensorChain.map_pure, twoKernelAction, TensorProduct.map_map, h_comm]
    _ = plainTensor Ψ := by rw [hΨ.isInvariant b hb, h_pr]

/-- Here `D` is admissible data with scale `x = D.x` and prime level `N`. `ϑ` is a twist: a
weight-`0` character whose tame part is non-trivial exactly at the places of the finite set `ϑ.Q`.
Also `q = ϑ.normQ`, the product of their norms. A chain datum `Ψ` for `ϑ` is a weak chain datum.
That is: the tuples of translations in its support are admissible for `q N`, its values are integral
away from `q`, their conjugates have `ℓ¹`-norm at most `exp (x ^ 60)` if `ϑ.Q` is empty, and its
plain tensor `∑ x, Ψ x • ⊗ⱼ translateDatum x j`, with no gluing, is invariant under all the levels
`D.levelX j` at once. -/
lemma IsChainDatum.isWeakChainDatum {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (hΨ : IsChainDatum ϑ Ψ) :
    IsWeakChainDatum ϑ Ψ where
  support_subset x hx j k w hw :=
    -- A place prime to `q N` is prime to `q`.
    hΨ.mem_admissibleTranslations hx j k w fun h_mem ↦
      hw (by simpa using w.asIdeal.mul_mem_right _ h_mem)
  integral := hΨ.integral
  sum_norm_le hQ σ := by
    have h_log : Real.log (D.M ^ (3 * D.f * D.m * D.n D.m ^ 2)) ≤ D.x ^ 60 := by
      simpa using D.le_of_hasLogBound
    exact (hΨ.sum_norm_le hQ σ).trans (Real.le_exp_of_log_le h_log)
  isJointlyInvariant := isJointlyInvariant_of_plainTensor hΨ.isInvariant_plainTensor

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.SetupAtLevel
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.hasGap_paramW _root_.GRHReadable.New.Data.hasGap_signsY_paramW _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instHasLogBoundCastRealϱHAddHDivLogXOfNatIteEqBoolTrueNeg _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyGridIndex _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.IsSplitLevel end GRHReadable.New.IsSplitLevel
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The places `Σ_N` above N and the set-up at p = N

This file sets up the case `p = N`. It defines the set `Σ_N` of the conjugates of the places above
`N` that `ιₚ` induces, and shows that it is a split level for `N`. Levels, forms and the operator
`Up` are described at the places of `Σ_N`, in bases of the lattices `L_j` (see
`New.Data.diagPointN`). The file ends with the module `𝒜'` of forms that `Up ^ (ϱ + 1)` sends to
source forms with values integral for `L_0`.

## Main definitions and results

* `New.Data.nonInducedPlaces`, `New.Data.upIntegralForms`: the places `Σ_N` and the module `𝒜'`.
* `New.Data.upOperator_mem_sourceForm`: the operator `Up = upOperator (D.formRepAtN 0)` preserves
  the source forms `D.SourceForm`, the forms on `X_0` fixed by its level.

Notions from other files:
* `New.Data.piNPlaces`: the set of primes dividing `π`, where `π π̄ = N`.
-/

noncomputable section

section PlacesAtLevel

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Valued _root_.WithZero _root_.GRHReadable.New _root_.GRHReadable.New.IsSplitLevel _root_.GRHReadable.New.Gf

namespace New.Data

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

/-- The representation `ρ = D.formRepAtN 0` is the action of matrices at `Σ_N` on algebraic
automorphic forms for the unitary group of the hermitian space `X_0`, by right translation after
conjugation by `D.diagPointN 0`. Let `φ` be a source form, one fixed by the level subgroup
`D.levelX 0`, and let it be ramified: at each prime `u` dividing `π = D.piN` (where `π π̄ = N`), its
mean over the powers of the scaling `D.scalingGenerator u` is `0`. Then `φ` is a ramified vector of
`ρ`: for each `w` in `Σ_N` it has the form `ψ - ρ x ψ`, with `x` an integral unit scalar matrix that
is `1` modulo `N` at the other places of `Σ_N`. -/
lemma mem_ramified_of_mem_ramifiedSourceForms {φ : D.SourceForm} (hφ : φ ∈ D.ramifiedSourceForms) :
    φ.val ∈ ramified (D.formRepAtN 0) := by
  intro w
  -- One of `w`, `w̄` is a place `u ∣ π`, and the scaling at `u` is an integral unit scalar at `w`.
  obtain ⟨u, hu⟩ : ∃ u : D.piNPlaces, w.val = u ∨ star w.val = u := by
    simpa [and_or_left, exists_or] using
      (D.isSplitLevel_piNPlaces.natCast_mem_iff _).1 (natCast_level_mem _ w.prop)
  obtain ⟨h_int, h_supp⟩ := D.isScalingAt_scalingGenerator u
  have h_supp_w : ∀ u' ≠ w.val, star u' ≠ w → (D.scalingGenerator u).val u' = 1 := by aesop
  obtain ⟨x, hx_one, hx⟩ := exists_embedGL_scalar_eq_scalarFin (n := D.X 0) w h_int h_supp_w
  -- A scalar is not changed by the passage to a basis of `L_0`.
  have h_conj : D.conjEmbedGL 0 (inclGL (GeneralLinearGroup.scalar (D.X 0) x)) =
      scalarFin (D.X 0) (D.scalingGenerator u) := by
    simp [conjEmbedGL, hx, ← (Seesaw.commute_scalarFin _).eq]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.SourceForm, φ.val = ψ.val -
      algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) (D.scalingGenerator u)) ψ :=
    D.exists_eq_sub_scalingGenerator u hφ
  exact ⟨x, hx_one, ψ, by simp [h_conj, hψ]⟩

end New.Data

end PlacesAtLevel

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.ValuationAtLevel
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.IsSplitLevel end GRHReadable.New.IsSplitLevel
namespace GRHReadable.New.Kernel end GRHReadable.New.Kernel
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
namespace GRHReadable.New.QuadField end GRHReadable.New.QuadField
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# N-adic valuation of the lifts between the X_j at the level prime N

This file bounds how many powers of `N` the lifts between the `X_j` lose at the level prime `p = N`.
It first bounds the values of the lift characters at `N` and the loss of the direct datum on the
standard lattices. The lifts with data at `Σ_N` obey the rules of `IsSplitLevel.LiftLaw`. So on
ramified source forms the chain of glued double lifts is a scalar of bounded valuation times the
chain of direct lifts after `Up ^ (m / 2)`. Each direct lift loses at most `f b` powers of `N`. The
main result is that on ramified source forms `φ` with `Up ^ (m / 2) φ` integral for `L_0`, the
composite lift loses at most `2 m f b` powers of `N`.

Notions from other files:
* `Σ_N` is `D.nonInducedPlaces`, the places above `N` conjugate to the induced places;
* `diagN n S` is `diag (1, …, 1, N)` at the places in `S` and `1` at the others, and
  `δ_j = D.diagPointN j` is this matrix on `X_j` for `S` the set `D.piNPlaces` of places dividing
  `π`. It takes the standard lattice to `L_j` at `Σ_N`: if `e` is the last standard basis vector,
  the last vector of the basis of `L_j` is `N e` or `e` at each place, a unit times `π e`. The unit
  is the same for all `j`, and the direct datum and `Up` do not depend on it;
* `ιₚ` is the chosen embedding of `ℂ` into `ℂ_N`, and `D.chainChar ϑ i` is the character of lift
  `i`, from `X_{i-1}` to `X_i`;
* `schrodingerOpAt Ψ v` puts the function `Ψ` of matrices at `Σ_N` on the finite datum `v` of a
  lift;
* `directDatum` is the indicator of the integral matrices whose last column is the last basis vector
  modulo `N`, and `Up` is the operator `upOperator`;
* the data in `k.raises d d' C` give lifts that raise gauges from `d` to `d'` by a factor at most
  `C`.

## Relation to the literature

Denominators at the level prime N are traded for the operator `Up`. Related work: Z. Liu, Test
Schwartz functions at p for theta lifts of Hida families, arXiv 2510.21644, 2025; S. Rallis,
Langlands' functoriality and the Weil representation, 1982.
-/

namespace New.Data

/-! ## Values of the lift characters, and the direct datum on the standard lattices -/

section DirectDatum

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.Seesaw _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.GRHReadable.New.Space _root_.GRHReadable.New.Kernel _root_.GRHReadable.New.QuadField _root_.Real _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.IsSplitLevel

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) [PadicPlace D.N]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
open scoped _root_.Classical in
/-- Let `E` be the CM field, `N` the level prime, `b` the weight and `m` the number of lifts of the
admissible data `D`, and let `ιₚ : ℂ →+* ℂ_[N]` be the chosen embedding. Each infinite place
`τ : D.Φ` of `E` induces through `ιₚ` a prime `D.inducedPlace τ` above `N`; their complex conjugates
form `Σ_N = D.nonInducedPlaces`. Let `χ` be the base change to `E` of the character
`D.chainChar ϑ i` of `U(1)`, the `i`-th character attached to the tame character `ϑ`, with
`i ≤ 2 m`. Let `g` be the matrix of size `n_j` that is `diag (1, …, 1, N)` at the places of `Σ_N` in
`S` and `1` at the other places of `Σ_N`. Then the `N`-adic absolute value of
`χ (det g) |det g| ^ (-k / 2)` is at most the product of one factor `N ^ (2 b)` for each `τ` whose
conjugate induced prime lies in `S`. -/
lemma norm_detCharAt_diagN_le {i : ℕ} (hi : i ≤ 2 * D.m) (k j : ℕ) (S : Finset (FinPlace D.E)) :
    ‖ιₚ (detCharAt (D.chainChar ϑ i).baseChange k
      (diagN (P := D.nonInducedPlaces) (D.InitIndex j) S))‖ ≤
      ∏ τ : D.Φ, if star (D.inducedPlace τ) ∈ S then (D.N : ℝ) ^ (2 * D.b) else 1 := by
  -- For `k = 0` the norm is a product over the infinite places `τ` of
  -- `‖(det g)_τ‖ ^ D.liftWeight i τ`, where `g = diagPoint j S`, `(det g)_τ` is `N⁻¹` or `1`, and
  -- `D.liftWeight i τ ≤ 2 b`.
  have h_place (τ : D.Φ) :
      ‖adeleExtension (ιₚ.comp (Φ τ)) (G.det (s := 1) (1, D.diagPoint j S)).1.2‖ ^
        (D.liftWeight i τ : ℤ) ≤
        if star (D.inducedPlace τ) ∈ S then (D.N : ℝ) ^ (2 * D.b) else 1 := by
    have h_det : adeleExtension (ιₚ.comp (Φ τ)) (G.det (s := 1) (1, D.diagPoint j S)).1.2 =
        ((diagGL fun l : D.X j ↦ if l.isLeft then 1
          else if star (D.inducedPlace τ) ∈ S then .mk0 ↑D.N NeZero.out else 1)⁻¹).1.det := by
      -- `g` is unitary, so `det g` at `τ` is `det g⁻¹` at the conjugate embedding. The rewriting is
      -- up to the definitions of `G` and of the unitary group, hence `erw`.
      erw [G.det_snd, ← star_star (det _), adeleExtension_star, ← det_conjTranspose,
        ← U.inv_val_eq_conjTranspose, RingHom.map_det]
      exact congrArg (fun g : GL (D.X j) ℂ_[D.N] ↦ g⁻¹.1.det) (D.map_adeleExtension_diagPoint j S τ)
    rw [h_det]
    split
    · grw [← D.liftWeight_le_two_mul_b hi τ] <;> simp [norm_p_eq_inv, NeZero.one_le]
    · simp
  -- It suffices to take `k = 0`, where the character is `χ` at the determinant of the finite point.
  -- As `χ` has weight `D.liftWeight i`, its norm there is the product of the factors bounded in
  -- `h_place`.
  grw [norm_detCharAt_diagN_anti (n' := D.InitIndex j) bot_le, ← atPlaces_embedGL (diagN ..)]
  suffices ‖ιₚ ((D.chainChar ϑ i).baseChange.1 (detOn D.nonInducedPlaces (D.diagPoint j S).1))‖ ≤
      ∏ τ : D.Φ, if star (D.inducedPlace τ) ∈ S then (D.N : ℝ) ^ (2 * D.b) else 1 by
    simpa [detCharAt, -atPlaces_embedGL, -prod_ite_mem] using this
  erw [D.hasWeight_liftChar.norm_padic_eq_prod ιₚ _ (unitary _).one_mem.2,
    ← G.detFin_of_mem_supportedOn (s := 1) isConjDisjoint (embedGL_mem_supportedOn _)]
  exact prod_le_prod₀ (by simp) fun τ _ ↦ by simpa using h_place τ

end DirectDatum

/-! ## Reduction of all lifts to direct lifts at N -/

section ChainAtLevel

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.GRHReadable.New.IsSplitLevel _root_.GRHReadable.New.SemilocalField

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) [PadicPlace D.N]

attribute [local instance] GRHReadable.New.Data.smulCommClass_formX
/-- For `i ≤ ϱ`, where `m = 2 (ϱ + 1)`, each place of `Σ_N` contributes one character value to
`gluedFactor`, so this factor loses at most `2 f b` powers of `N`. -/
lemma norm_gluedFactor_le {i : ℕ} (hi : i ≤ D.ϱ) :
    ‖ιₚ (D.gluedFactor ϑ i)‖ ≤ D.N ^ (2 * D.f * D.b) := by
  classical
  have hm := D.m_eq_two_mul_varrho_add_two
  grw [gluedFactor, Units.val_mul, map_mul, norm_mul, D.norm_detCharAt_diagN_le ϑ (by lia),
    D.norm_detCharAt_diagN_le ϑ (by lia), ← prod_mul_distrib]
  calc _ = ∏ _τ : D.Φ, (D.N : ℝ) ^ (2 * D.b) := prod_congr rfl fun τ _ ↦ by
        by_cases hτ : star (D.inducedPlace τ) ∈ D.piNPlaces <;> simp [nonInducedPlaces, hτ]
    _ ≤ (D.N : ℝ) ^ (2 * D.f * D.b) := by
      rw [mul_right_comm, rpow_mul_natCast (Nat.cast_nonneg _), prod_const, card_univ]

attribute [local irreducible] IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- **All lifts become direct.** Let `m = 2 (ϱ + 1)` be the number of lifts, `f` the number of
infinite places of `E` and `b` the weight of the data `D`. There is a scalar `c` with
`‖ιₚ c‖ ≤ N ^ (m f b)` such that the following holds for all finite data `v j` of
`Hom (X_j, X_{j+1})` and all forms `φ` on `X_0` of level `levelX 0` that are ramified. The composite
`doubleLiftChain` of the `ϱ + 1` double lifts, whose data are glued from the projections of the
`v j` on the vacuum above `N`, sends `φ` to `c` times the image of `Up ^ (ϱ + 1) φ` under the
composite `chain` of the `m` direct lifts. -/
lemma doubleLiftChain_gluedDoubleLiftDatum_eq_smul_chain : ∃ c : ℂ,
    ‖ιₚ c‖ ≤ D.N ^ (D.m * D.f * D.b) ∧
    ∀ (v : ∀ j : ℕ, (D.homX j).finitePart) (φ : D.SourceForm), φ ∈ D.ramifiedSourceForms →
      doubleLiftChain (D.liftKernel ϑ)
          (D.gluedDoubleLiftDatum fun j : ℕ ↦ Space.vacuumProjFinPart (homX j) D.piNPlaces (v j))
            (D.ϱ + 1) φ =
        c • chain (D.liftKernel ϑ) (fun j : ℕ ↦ D.schrodingerOpAtN ϑ j directDatum (v j))
          (2 * (D.ϱ + 1))
          ((upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ) := by
  refine ⟨∏ i ∈ range (D.ϱ + 1), D.gluedFactor ϑ i *
    #(primitiveVectors (P := D.nonInducedPlaces) (N := D.N) (D.X (2 * i + 1))) •
      ∏ l ∈ range (2 * i + 2), (D.upCommutationFactor ϑ l : ℂ), ?_, fun v φ h_ram ↦ ?_⟩
  · -- Only the numbers `gluedFactor` can have negative valuation.
    have h_upCommutationFactor_le (j : ℕ) : ‖ιₚ (D.upCommutationFactor ϑ j)‖ ≤ 1 := by
      simpa [upCommutationFactor, div_le_one₀, field] using
        norm_detCharAt_diagN_anti (D.n_mono j.le_succ)
    have h_gluedFactor_le (i : ℕ) (hi : i ∈ range (D.ϱ + 1)) :
        ‖ιₚ (D.gluedFactor ϑ i)‖ ≤ D.N ^ (2 * D.f * D.b) :=
      D.norm_gluedFactor_le ϑ (mem_range_succ_iff.1 hi)
    have h_exp : (D.m : ℝ) * D.f * D.b = 2 * D.f * D.b * (D.ϱ + 1) := by
      push_cast [D.m_eq_two_mul_varrho_add_two]
      ring
    simp only [map_prod, map_mul, norm_prod, norm_mul, nsmul_eq_mul, map_natCast]
    grw [h_gluedFactor_le _ (by assumption), IsUltrametricDist.norm_natCast_le_one,
      h_upCommutationFactor_le]
    simp [h_exp, ← rpow_mul_natCast]
  · rw [doubleLiftChain, funext (D.liftInPairs_gluedDoubleLiftDatum ϑ v)]
    -- The direct lifts are the lifts `D.liftAtN ϑ j (v j) directDatum` by definition.
    exact compUpTo_gluedLift_eq_smul D.formRepAtN (fun j ↦ D.liftLaw_liftAtN ϑ j (v j))
      (D.mem_ramified_of_mem_ramifiedSourceForms h_ram) (D.ϱ + 1)

end ChainAtLevel

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Divisibility.LocalDivisibility
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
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
invariance conditions, of tuples of translations. Let `p` be a prime prime to the norm of the level
of `ϑ` and different from the level `N` and from `d`, the prime parameter that defines the quadratic
character `χ_K`. Then `restrictedChain ϑ Ψ`, the combination with coefficients `Ψ` of chains of `m`
theta lifts, sends an integral source form `v` to an integral form: in `GaugeLe 1 1`, the first `1`
is the base point, the second the bound on the `p`-adic gauge. -/
lemma IsWeakChainDatum.gaugeLe_restrictedChain_one (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) {v : D.SourceForm}
    (hv : v ∈ D.integralSourceForms) (hN : p ≠ D.N) (hd : p ≠ P.d) :
    GaugeLe 1 1 (restrictedChain ϑ Ψ v) := by
  -- The data are standard for `δ = piMBar` and the scale is `star δ`, so each lift multiplies
  -- gauges by at most a power of `‖ιₚ d‖⁻¹ = 1`.
  have h_norm_d : ‖(P.d : PadicComplex p)‖ = 1 :=
    ((p.coprime_primes hp.1 P.d_prime).2 hd).norm_natCast_eq_one _
  have h_ratio : ‖ιₚ (star (D.piMBar : ℂ))‖ / ‖ιₚ (star (D.piMBar : ℂ) * P.d)‖ = 1 := by
    simp [h_norm_d]
  have h_raises (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) :
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ (0 : ℝ)) := by
    have h_standard : D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1
        ((‖ιₚ (star (D.piMBar : ℂ))‖ / ‖ιₚ (star (D.piMBar : ℂ) * P.d)‖) ^
          boxes D.columnCount (Fintype.card (D.X (j + 1)))) :=
      P.mem_raises_of_standardData (c := star D.piMBar) D.piMBar_ne_zero
        (hΨ.translateDatum_mem_standardData hQ hN hx j (.inl rfl))
    rwa [h_ratio, one_pow, ← rpow_zero p] at h_standard
  have h_chain : GaugeLe 1 (p ^ ∑ _j ∈ range D.m, (0 : ℝ)) (restrictedChain ϑ Ψ v) :=
    hΨ.gaugeLe_restrictedChain_of_mem_raises hQ hN h_raises hv
  simpa using h_chain

/-! ## The index of the image of the scaled Hecke operators -/

end FixedPrime

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.AdmissibleEvaluation
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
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
variable {Y'' : Grading V'' N μ m''} (D : DoubleLiftData (X'' ⊕ Unit) q Y Y' Y'')
  (P : Finset (FinPlace E)) (π : (𝔸f E)ˣ) (u : unitary (𝔸f E)) (κ : PairIndex X X'' → 𝔸f E)

/-- The vector of grade zero in `V⁻ ⊕ V''`, in rational coordinates, with the component `κ x` in
`X⁻ ⊕ X''` and the coefficient `u c` at the second basis vector of each plane; this coefficient
and the component in `X⁻` are multiplied by `flipScale E`. -/
def liftVector (c : 𝔸f E) (x : PairIndex X X'' → 𝔸f E) : ι ⊕ ι'' → 𝔸f E :=
  D.zeroPart.incl.map (algebraMap E (𝔸f E)) *ᵥ
    ((0 ⊕ᵥ fun _ ↦ flipScale E * u * c) ⊕ᵥ
      ((fun _ : X ⊕ Unit ↦ (flipScale E : 𝔸f E)) ⊕ᵥ (1 : X'' ⊕ Unit → 𝔸f E)) * κ * x)

/-- The matrix whose columns are the lifts of the columns of `neighbourMatrix`, in the coordinates
of the lattice of `V⁻ ⊕ V''`. -/
def neighbourLift : Matrix (ι ⊕ ι'') (PairIndex X X'') (𝔸f E) :=
  (of fun j ↦ (flipSum V V'').xFin⁻¹.val *ᵥ
    D.liftVector u κ (neighbourCoeff X X'' P π j) ((neighbourMatrix X X'' P π).col j))ᵀ

end DoubleLiftData

end Lift

end AdmissibleEvaluation

end New.Seesaw

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.UnfoldingStages
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isProper_pi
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

section

variable (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) {X : Type} [Fintype X] [DecidableEq X]
  (Y' : Grading (D.spaceY (k + 1)) D.N X (2 * D.ϱ + 1 - (k + 1)))

/-- The function `𝒲_{k+1}` is invariant on the left under the rational points of `R_{k+1}`, the
Bessel group of `Y'`. -/
lemma fixesLeft_ratBessel_unfoldStage : Y'.ratBessel.FixesLeft (unfoldStage ϑ t φ ξ y k hk Y') :=
  unfoldStep_rat_mul

end

end Stages

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.Cut
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.Data.CriticalPair.algPart _root_.GRHReadable.New.Data.CriticalPair.rowLengthSum _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The outer variables: finitely many classes, with weights

Let `G_j = Gf D.E (D.Y j)` be the finite adelic unitary group of the hermitian space `Y_j` over the
CM field `D.E`. For each `j ≤ 2ϱ + 1` and each tame character `ϑ` we choose a finite set `Ω_j` of
classes of `G_j` modulo the level `levelY ϑ j`, with multiplicities that divide a power of
`q = ϑ.normQ`. The file defines the weighted sum of a function over `Ω_0 × ⋯ × Ω_{k-1}` and proves
that it is invariant under the levels `D.levelX j` and has coefficients integral away from `q`.

Notions from other files:
* A tame character `ϑ` is an automorphic character of `U(1)` of weight `0` with a finite set `ϑ.Q`
  of places as modulus, and `ϑ.normQ` is the product of the norms of these places.
* The chosen places are the prime divisors of `D.piM`; they lie above the primes `p₀` and `p₁` of
  the data `D`.
* `stdLevel D.E (D.Y j)` is the stabiliser in `G_j` of the standard lattice, and `levelY ϑ j` its
  subgroup of elements that reduce to `1` at the chosen places and at the places of `ϑ.Q`.
* `localLevel n S` is the group of points that are integral at every place in `S`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.MulAction
noncomputable section
namespace New.Data
open _root_.GRHReadable.New.Gf _root_.GRHReadable.New.Seesaw _root_.IsTopologicalGroup
variable {P : Parameters} {D : Data P} (ϑ : D.TameChar)

/-! ### The cuts -/

/-- Let `X_j` be the space that `D.gradingY j` embeds in the hermitian space `Y_j`, and let
`cutPoints ϑ j` be the finite set of classes of the finite adelic unitary group of `Y_j` modulo
`levelY ϑ j` over which the `j`-th variable is summed. If `b` lies in the level `D.levelX j` of
`U(X_j)`, then a class `c` lies in `cutPoints ϑ j` if and only if its translate by the image of `b`
in `U(Y_j)` does. -/
lemma smul_mem_cutPoints_iff {j : ℕ} {hj : j ≤ 2 * D.ϱ + 1} {b : Gf D.E (D.X j)}
    (hb : b ∈ D.levelX j) (c : Gf D.E (D.Y j) ⧸ levelY ϑ j) :
    c ∈ cutPoints ϑ j hj ↔ (D.gradingY j hj).inclXFin b • c ∈ cutPoints ϑ j hj := by
  cases j with
  | zero =>
    induction c using QuotientGroup.induction_on with | H x =>
    rw [Quotient.smul_mk, mk_mem_cutPoints_zero, mk_mem_cutPoints_zero]
    exact (mul_mem_cancel_left (inclXFin_mem_chosenLevel hb)).symm
  | succ k =>
    have hb_stdLevel : (D.gradingY (k + 1) hj).inclXFin b ∈ stdLevel D.E (D.Y (k + 1)) :=
      (D.gradingY (k + 1) hj).inclXFin_mem_stdLevel (D.spansLattice_gradingY (k + 1) hj)
        D.isSplitSquarefree_piNIdele (Subgroup.mem_inf.1 hb).2
    exact (isStageCut_cutPoints ϑ k hj).mem_iff_smul_mem ⟨_, inclXFin_gradingY_mem_besselFin hj b⟩
      hb_stdLevel c

/-- For a finite point `b` of `U(X_j)` and a class `c` modulo `levelY ϑ j`, moving `c` by the image
`(D.gradingY j hj).inclXFin b` of `b` in `U(Y_j)` does not change `cutMultiplicity ϑ j hj c`. -/
lemma cutMultiplicity_smul {j : ℕ} {hj : j ≤ 2 * D.ϱ + 1} (b : Gf D.E (D.X j))
    (c : Gf D.E (D.Y j) ⧸ levelY ϑ j) :
    cutMultiplicity ϑ j hj ((D.gradingY j hj).inclXFin b • c) = cutMultiplicity ϑ j hj c := by
  cases j with
  | zero => rfl
  | succ k => exact coverMultiplicity_smul _ ⟨_, inclXFin_gradingY_mem_besselFin hj b⟩ c

/-! ### Sums over the cuts -/

section CutSum
variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']

/-- Let `S` be a function on tuples of classes modulo the levels `levelY ϑ i` with values in a
complex vector space `M`, and `h` a tuple of group elements whose `k`-th entry is the image of an
element `b` of the level `D.levelX k` of `U(X_k)`. Then `h k` drops out of `cutSumAt ϑ k`, the sum
over the `k`-th coordinate in `cutPoints ϑ k` weighted by the inverses of the multiplicities: this
sum of `S` translated by `h` at `c` is the same sum of `S` at the translate of `c` by `h` with
`k`-th entry replaced by `1`. -/
lemma cutSumAt_smul {k : ℕ} (hk : k ≤ 2 * D.ϱ + 1)
    (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M) {h : ∀ i : ℕ, Gf D.E (D.Y i)}
    {b : Gf D.E (D.X k)} (hb : b ∈ D.levelX k) (h_eq : h k = (D.gradingY k hk).inclXFin b)
    (c : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) :
    cutSumAt ϑ k hk (fun c' : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i ↦ S fun i : ℕ ↦ h i • c' i) c =
      cutSumAt ϑ k hk S fun i : ℕ ↦ update h k 1 i • c i := by
  -- `h k` permutes `cutPoints ϑ k` and keeps the multiplicities.
  refine sum_equiv (toPerm (h k)) (fun x ↦ ?_) fun x _ ↦ ?_
  · simpa [h_eq] using smul_mem_cutPoints_iff ϑ hb x
  · have h_update : (fun i : ℕ ↦ h i • update c k x i) =
        update (fun i : ℕ ↦ update h k 1 i • c i) k (h k • x) := by
      ext i
      obtain rfl | hi := eq_or_ne i k <;> simp [*]
    simp only [toPerm_apply, h_update, h_eq, cutMultiplicity_smul]

/-- Let `S` be a function on tuples of classes modulo the levels `levelY ϑ i` with values in a
complex vector space `M`. The sum `cutSum` of `S` over `Ω_0 × ⋯ × Ω_{k-1}`, `Ω_i = cutPoints ϑ i`,
weighted by the inverses of the multiplicities of the coordinates, is invariant under translation
of `S` by a tuple `h` of group elements such that `h i` is the image of an element of the level
`D.levelX i` of `U(X_i)` for `i < k` and `h i = 1` for `i ≥ k`. -/
lemma cutSum_comp_smul (k : ℕ) (hk : k ≤ 2 * D.ϱ + 2)
    (S : (∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M) {h : ∀ i : ℕ, Gf D.E (D.Y i)}
    (h_low : ∀ (i : ℕ) (hi : i < k),
      ∃ b ∈ D.levelX i, h i = (D.gradingY i (by omega)).inclXFin b)
    (h_high : ∀ i : ℕ, k ≤ i → h i = 1) :
    (cutSum ϑ k hk fun c : ∀ i : ℕ, Gf D.E (D.Y i) ⧸ levelY ϑ i ↦ S fun i : ℕ ↦ h i • c i) =
      cutSum ϑ k hk S := by
  induction k generalizing S h with
  | zero => simp [h_high]
  | succ k ih =>
    obtain ⟨b, hb, h_eq⟩ := h_low k k.lt_succ_self
    -- `h k` drops out of the last sum; the induction hypothesis applies to `update h k 1`.
    rw [cutSum, cutSum, funext (cutSumAt_smul ϑ (by omega) S hb h_eq)]
    have h_high' (i : ℕ) (hi : k ≤ i) : update h k 1 i = 1 := by
      obtain rfl | hi' := hi.eq_or_lt
      · simp
      · simpa [hi'.ne'] using h_high i hi'
    exact ih _ _ (fun i hi ↦ by simpa [hi.ne] using h_low i (by omega)) h_high'

end CutSum

end New.Data

end
end GRHReadable
end


