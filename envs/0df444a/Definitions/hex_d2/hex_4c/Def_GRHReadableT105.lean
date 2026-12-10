-- Prove2me | Definitions.hex_d2.hex_4c.Def_GRHReadableT105
-- name    : GRHReadableT105
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:33:25.194107+00:00
-- url     : https://prove2.me/theorems/d24c6053-8b2d-5a92-837e-1027a24458a4
-- title:
--   Definitions bundle GRHReadableT105 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 72 declarations of that development: 22 definitions, 5 inductive types or structures, 1 instance and 44 theorems. The definitions and types are `GRHReadable.New.IsAuxPrimeDataAt`, `GRHReadable.New.Lift.FitsWindows`, `GRHReadable.New.Lift.IsTameType`, `GRHReadable.New.Lift.KummerChart.CutSizes`, `GRHReadable.New.Lift.KummerChart.IsDepthStep`, `GRHReadable.New.Lift.KummerChart.JumpLattice.Frame`, `GRHReadable.New.Lift.KummerChart.JumpLattice.Frame.comb`, `GRHReadable.New.Lift.KummerChart.JumpLattice.FrameProperties`, `GRHReadable.New.Lift.KummerChart.JumpLattice.IsEquivariantPairing`, `GRHReadable.New.Lift.KummerChart.JumpLattice.RespectsGaloisAction`, `GRHReadable.New.Lift.KummerChart.JumpLattice.ShiftsHodgeFil`, `GRHReadable.New.Lift.KummerChart.JumpLattice.ainfLattice`, `GRHReadable.New.Lift.KummerChart.JumpLattice.basisValues`, `GRHReadable.New.Lift.KummerChart.JumpLattice.crysForms`, `GRHReadable.New.Lift.KummerChart.JumpLattice.forms`, `GRHReadable.New.Lift.KummerChart.JumpLattice.fracSpan`, `GRHReadable.New.Lift.KummerChart.JumpLattice.frobKisinAinf`, `GRHReadable.New.Lift.KummerChart.JumpLattice.frobPowToBdR`, `GRHReadable.New.Lift.KummerChart.JumpLattice.jumpBound`, `GRHReadable.New.Lift.KummerChart.JumpLattice.kisinAinf`, `GRHReadable.New.Lift.KummerChart.JumpLattice.kisinModule`, `GRHReadable.New.Lift.KummerChart.JumpLattice.latticeVec`, `GRHReadable.New.Lift.KummerChart.JumpLattice.valueFieldPoints`, `GRHReadable.New.Lift.KummerChart.cost`, `GRHReadable.New.Lift.KummerChart.valueField`, `GRHReadable.New.Variety.AnalyticFamily.heckeTranslate`, `GRHReadable.New.localRep`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.TraceFormula.LevelCut`, `Lib.ClassField.LocalDuality.CrystallineDuality`, `Lib.PadicHodge.Crystalline.Regularity`, `Lib.PadicHodge.Kisin.FrameTheorem`, `Lib.PadicHodge.Kisin.KummerChartDeRham`, `Lib.PadicHodge.Kisin.Modules`, `Lib.PadicHodge.RadiusLemma`, `Lib.Shimura.ThetaModuli.FamilyFromPoints`, `Lib.Shimura.Uniformisation.BallModel`, `Lib.Shimura.Uniformisation.TorusModel`, `New.Congruences.Lifting.CupOrthogonalityBounds`, `New.Congruences.Lifting.CutExponentBounds`, `New.Congruences.Lifting.ExponentLattices`, `New.Congruences.Lifting.HodgeExpansion`, `New.Congruences.Lifting.SidePoints`, `New.Congruences.Selmer.AuxiliaryPrimes`.
--
--   **Imports.** It imports the bundles `GRHReadableT077`, `GRHReadableT080`, `GRHReadableT081`, `GRHReadableT083`, `GRHReadableT084`, `GRHReadableT087`, `GRHReadableT088` and `GRHReadableT089` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT122`, `GRHReadableT124` and `GRHReadableT125`; the statement `GRHReadable.New.Lift.KummerChart.hasCupExponent_sparse_thick`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_fb.hex_1a.Def_GRHReadableT077
import Definitions.hex_f6.hex_7f.Def_GRHReadableT080
import Definitions.hex_9f.hex_cc.Def_GRHReadableT081
import Definitions.hex_35.hex_71.Def_GRHReadableT083
import Definitions.hex_7a.hex_66.Def_GRHReadableT084
import Definitions.hex_08.hex_9d.Def_GRHReadableT087
import Definitions.hex_17.hex_55.Def_GRHReadableT088
import Definitions.hex_46.hex_88.Def_GRHReadableT089

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.LevelCut
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The action of the group at `w`. -/
abbrev localRep : Representation ℂ (GL n (LocField w)) M := ρ.comp (ofSplitPlace hw)

end Algebraic

end New


end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Regularity
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period.Bmax end GRHReadable.New.Period.Bmax
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Regularity of B_max, closure of admissibility, and crystalline descent from inertia

This file proves the regularity of the period ring `B = New.Period.Bmax` and shows that
representations admissible along a filter have bases of fixed elements. It proves closure
properties of crystalline and potentially crystalline representations under subobjects, quotients
of tensor products and twisted duals. It also shows that a potentially crystalline representation
is crystalline when the linear Frobenius operators are trivial on inertia.

## Main definitions and results

* `New.Period.fontaine_regularity`, `New.Period.IsAdmissible.exists_basis`: regularity of `B`; bases
  of fixed elements.
* `New.Period.IsAdmissible.of_jointly_injective`, `New.Period.IsKilledBy.of_jointly_injective`:
  subobjects of finite sums.
* `New.Period.linearFrob_apply`, `New.Period.linearFrob_mul`,
  `New.Period.linearFrob_twist_cyclotomicGp`,
  `New.Period.IsPotentiallyCrystalline.eventually_linearFrob_eq_one`: the operators are
  multiplicative and change by a power of `p` under Tate twists. They are trivial on inertia near
  `1` if `T` is finite free.
* `New.Period.IsAdmissible.of_bilinear`, `New.Period.linearFrob_baseChangePairing`: quotients of
  tensor products.
* `New.Period.IsAdmissible.of_pairing`: twisted duals.
* `New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: descent from inertia.

Notions from other files:
* `New.Period.BPlus`, `New.Period.Bmax`: B⁺ = A_max[1/p] and B = B⁺[1/μ], μ = [ε] − 1.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along j: Γ → G_p of the filter of
  neighbourhoods of the identity.
* `New.Period.IsWeilPair`: (s, m) is a Weil pair if s acts on the residue field of the integers of
  Q̄_p as x ↦ x^(1/p^m); m = 0 means that s is in inertia.

## Relation to the literature

Known result: Potentially crystalline representations, Hodge–Tate weights and Weil–Deligne
Frobenius. Here the representations are abstract modules over any p-adic coefficient ring, with
Colmez's B_max as period ring and "crystalline" defined by the invariants spanning. Polynomials
killing one linear Frobenius replace the Weil–Deligne representation. Source: J.-M. Fontaine,
Représentations p-adiques semi-stables (Exp. III §1, §5) and Représentations l-adiques
potentiellement semi-stables (Exp. VIII 2.3), Astérisque 223 (1994); O. Brinon, B. Conrad, CMI
Summer School notes on p-adic Hodge theory (2009), 2.3.1, 5.2.1, 6.3, 9.1–9.3.

See also `Lib.PadicHodge.PeriodRings.DeRhamPeriods` and `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

/-!
## Closure properties of admissible representations

Closure properties of admissible representations for the period ring `B = New.Period.Bmax`. The
group `Γ` comes with a map `toGp` to `G_p` with open image (`New.Period.OverGp`).
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by `g` along the filter `F`.
`New.Period.IsAdmissible` says that these elements span: this is crystalline for `F = ⊤` and
potentially crystalline (`New.Period.IsPotentiallyCrystalline`) for `F = nearOne Γ`. For a Weil pair
`(s, m)` (`New.Period.IsWeilPair`), `New.Period.linearFrob` is the operator `β` that extends
`φ ^ m s` linearly. `New.Period.IsKilledBy` says that `T` is potentially crystalline and `P(β) = 0`.
-/

namespace New.Period

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Filter _root_.Submodule _root_.Finsupp _root_.Module _root_.LinearMap _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Lift _root_.Module.Free _root_.GRHReadable.New.Period.Bmax _root_.Multiplicative _root_.Submodule.IsPrincipal _root_.Module.IsPrincipal _root_.Multiset

attribute [local instance low] Fintype.ofFinite

variable {p : ℕ} [ThePrime p]
  {Γ R' : Type*} [Group Γ] [CommRing R'] [Algebra ℤ_[p] R'] [𝒥 : OverGp Γ p]
  {F : Filter Γ} (hF : nearOne Γ ≤ F) {s t : Γ} {m k : ℕ} {R T T' : Type _}
  {T'' : Type} [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [Module ℤ_[p] T]
  [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [Module R' T'] [Module ℤ_[p] T']
  [IsScalarTower ℤ_[p] R' T']
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {ι κ : Type*}
  (h : IsPotentiallyCrystalline ρ) (hs : IsWeilPair (𝒥.toGp s) m) [Finite κ]
  {S : κ → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)]
  {τ : ∀ i : κ, Representation R Γ (S i)} {P : R[X]} (hA : ∀ i : κ, IsAdmissible (τ i) F)
  (f : ∀ i : κ, T' →ₗ[ℤ_[p]] S i)
  (hf : ∀ i : κ, ∀ᶠ g : Γ in F, ∀ x : T', f i (ρ' g x) = τ i g (f i x))
  (hi : ∀ x : T', (∀ i : κ, f i x = 0) → x = 0)

variable [AddCommGroup T''] [Module R T''] [Module ℤ_[p] T''] [IsScalarTower ℤ_[p] R T''] (c : ℤ)
  {σ : Representation R Γ T''}
  (v : IsPotentiallyCrystalline σ) (B : (T'' →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] T' : Type))
  (hB_equiv : ∀ (g : Γ) (x : T'') (y : T), B (σ g x) (ρ g y) = ρ' g (B x y))

include hB_equiv

omit hB_equiv

include hF
/-- Let `toGp` have open image and `nearOne Γ ≤ F`. Let `T` be finite free over `R` and admissible
along `F`, meaning the elements of `Bmax ⊗ T` fixed by `toGp g ⊗ ρ g` for `F`-almost all `g` span
`Bmax ⊗ T` over `Bmax`. Let the pairing `b` identify `T''` equivariantly with `Hom_R(T, R(c))`,
where `R(c)` is `R` with `Γ` acting through the power `χ ^ c` of the cyclotomic character. Then
`T''` is admissible along `F`. Moreover, for `s` in inertia (`(toGp s, 0)` a Weil pair), a
polynomial that kills `s` on `T` (its value at `linearFrob ρ s 0` vanishes on `Bmax ⊗ T`) kills
`s⁻¹` on `T''`.

Proves the form of Fontaine's stability of admissible representations under twisted duals that is
used here, and, for inertia only, of the compatibility of Weil–Deligne representations with duals
and Tate twists. -/
lemma IsAdmissible.of_pairing [Module.Finite R T] [Free.{0} R T]
    (h_adm : IsAdmissible ρ F) (b : T'' ≃ₗ[R] T →ₗ[R] R)
    (h_equiv : ∀ (g : Γ) (x : T'') (y : T), b (σ g x) (ρ g y) = (χ g ^ c).val • b x y) :
    IsAdmissible σ F ∧
    ∀ (s : Γ) (Q : R[X]), IsWeilPair (toGp s) 0 → IsKilledBy ρ s 0 Q → IsKilledBy σ s⁻¹ 0 Q := by
  let B : T'' →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] R := b.restrictScalars₁₂ ℤ_[p] ℤ_[p]
  let v : Basis (ChooseBasisIndex R T) R T := chooseBasis R T
  have adm_char {F : Filter Γ} : IsAdmissible (charRep R (χ ^ c)) F :=
    isAdmissible_of_cyclotomicGp_zpow c fun _ _ ↦ rfl
  -- Pairing with the basis vectors `v l` of `T` is jointly injective on `T''`, so has a retraction.
  obtain ⟨Ψ, hΨ⟩ :=
    exists_leftInverse_baseChange (fun l ↦ B.flip (v l)) fun x hx ↦ b.map_eq_zero_iff.1 (v.ext hx)
  have h_coef (a : R) (y : T) (x : Bmax ⊗[ℤ_[p]] T'') :
      (B.flip y).baseChange _ (coeffEnd R _ a x) = baseChangePairing B x (1 ⊗ₜ (a • y)) := by
    induction x with
    | tmul z y' => simp [B, baseChangePairing, smul_tmul']
    | add x x' hx hx' => simp [hx, hx']
  -- Write `1 ⊗ v l = ∑ k, a l k • d l k` with `d l k` invariant; pairing with the `d l k` maps
  -- equivariantly to copies of the character `χ ^ c` and also has a retraction.
  have h_span (l : ChooseBasisIndex R T) : ∃ (n : ℕ) (a : Fin n → Bmax)
      (d : Fin n → fixedPeriods ρ Bmax F), ∑ i, a i • (d i : Bmax ⊗[ℤ_[p]] T) = 1 ⊗ₜ v l :=
    mem_span_set'.1 (h_adm.ge (x := 1 ⊗ₜ v l) trivial)
  choose n a d hd using h_span
  have hσ : IsAdmissible σ F := by
    refine of_retraction hF (fun _ ↦ adm_char)
      (fun i : Σ l, Fin (n l) ↦ (baseChangePairing B).flip (d i.fst i.snd)) (fun i ↦ ?_)
      (Ψ ∘ₗ pi fun l ↦ ∑ k, a l k • proj ⟨l, k⟩) fun x ↦ ?_
    · filter_upwards [(d i.fst i.snd).prop] with g hg x
      have h_map : baseChangePairing B (tensorAction Bmax (toGp g) (σ g) x)
          (tensorAction Bmax (toGp g) (ρ g) (d i.fst i.snd)) =
          tensorAction Bmax (toGp g) (charRep R (χ ^ c) g)
            (baseChangePairing B x (d i.fst i.snd)) :=
        baseChangePairing_map B (h_equiv g) x (d i.fst i.snd) (smul_mul' (toGp g))
      rwa [hg] at h_map
    · simpa [← hd, LinearMap.pi, ↓h_coef] using hΨ (coeffEnd R _ 1 x)
  have h_pcr : IsPotentiallyCrystalline σ := hσ.mono hF
  refine ⟨hσ, fun s Q hs ⟨hρ, h_killed⟩ ↦ ⟨h_pcr, ?_⟩⟩
  -- As the pairings with the `1 ⊗ v l` have the left inverse `Ψ`, they are jointly injective, so it
  -- suffices to compare the pairings with the `1 ⊗ v l`.
  refine ext fun x ↦ hΨ.injective (funext fun l ↦ ?_)
  -- On inertia `linearFrob` is `1` for `χ ^ c`, so `linearFrob σ t⁻¹ 0` is adjoint to
  -- `linearFrob ρ t 0`.
  have h_one : linearFrob σ 1 0 = 1 := by simpa using linearFrob_pow h_pcr hs 0
  have h_adjoint (t : Γ) (ht : IsWeilPair (toGp t) 0) (x : Bmax ⊗[ℤ_[p]] T'')
      (y : Bmax ⊗[ℤ_[p]] T) :
      baseChangePairing B x (linearFrob ρ t 0 y) =
        baseChangePairing B (linearFrob σ t⁻¹ 0 x) y := by
    have h_pair : (baseChangePairing B).compl₁₂ (linearFrob σ t 0) (linearFrob ρ t 0) ∘ₗ
          linearFrob σ t⁻¹ 0 =
        (baseChangePairing B).compr₂ (linearFrob (charRep R (χ ^ c)) t 0) ∘ₗ
          linearFrob σ t⁻¹ 0 := by
      rw [linearFrob_baseChangePairing hρ ht h_pcr B (ρ' := charRep R (χ ^ c)) h_equiv adm_char]
    simp_all [DFunLike.ext_iff, ← End.mul_apply, ← linearFrob_mul,
      IsCrystalline.linearFrob_eq_one adm_char, isWeilPair_zero_iff]
  -- Move `Q(linearFrob σ s⁻¹ 0)` to the other side, where `Q` kills `(s, 0)`: `h_coef` moves the
  -- coefficients of `Q`, `h_adjoint` the powers of `linearFrob`.
  have h_pair_zero :
      baseChangePairing B x (eval₂ (coeffEnd R T) (linearFrob ρ s 0) Q (1 ⊗ₜ v l)) = 0 := by
    simp [h_killed]
  simp only [isWeilPair_zero_iff] at hs h_adjoint
  simpa [eval₂_eq_sum_range, ← linearFrob_pow, pow_mem, (commute_coeffEnd_linearFrob hρ ..).eq, *,
    isWeilPair_zero_iff] using h_pair_zero

end New.Period

/-!
## Crystalline descent from inertia

`New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: if `ρ` is potentially
crystalline (`New.Period.IsPotentiallyCrystalline`) and `New.Period.linearFrob ρ s 0 = 1` for every
`s` with `toGp s` in inertia, then `ρ` is crystalline (`New.Period.IsCrystalline`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.LocalDuality.CrystallineDuality
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.New.Lift.GalLattice end GRHReadable.New.Lift.GalLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.IsWeilPair end GRHReadable.New.Period.IsWeilPair
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Classes of Galois lattices, pairings and local duality for crystalline cocycles

The file studies classes of Galois lattices given by admissibility, allowed Hodge–Tate jumps and
polynomials that kill inertia. It shows how a class changes under twisted duals, tensor products and
jointly injective maps. It also defines pairings `Y × L → ℤ/p^m(1)` and the extensions of `O` by
`(Y ⊗ L)^∨(1)` that they give. At `ℓ`, it proves local duality statements for potentially
crystalline lattices: a perfect `ℤ_[ℓ]`-pairing of a lattice with its dual, the sizes of the
crystalline cocycles modulo `ℓ ^ m` and a divisibility of indices. Here Z_f denotes the crystalline
cocycles `New.Period.crysCocycles`.

## Main definitions and results

* `New.Lift.InClass`: the class of lattices given by admissibility, allowed jumps and polynomials
  that kill inertia.
* `New.Lift.Pairing`: an `O(1)`-valued form on `Y ⊗ L` whose coboundary is `p ^ m` times a
  crystalline cocycle.
* `New.Lift.cupOrthogonal`: the functions `Γ → L` whose cup products with crystalline cocycles of
  the lattices of a class are coboundaries.
* `New.Lift.dualDefect`: the length of the crystalline cocycles of `L` modulo those in
  `New.Lift.cupOrthogonal`.
* `New.Period.IsPotentiallyCrystalline.index_mul_index_dual`: the sizes of Z_f(L) and Z_f(L') modulo
  `ℓ ^ m`.
* `New.Period.IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal`: a divisibility of indices from
  local Tate duality, which bounds the cocycles of `L / ℓ ^ m` orthogonal to a subgroup of Z_f(L').

Notions from other files, for a representation `ρ` of `Γ` on an `O`-module `T`:
* `New.Period.IsAdmissible ρ F`: the elements of `Bmax ⊗ T` fixed by `F`-almost all `g` span
  `Bmax ⊗ T` over `Bmax`; `New.Period.nearOne Γ` is the pull-back to `Γ` of the neighbourhoods of
  `1` in `G_p`.
* `New.Period.IsPotentiallyCrystalline ρ`: `ρ` is admissible along `New.Period.nearOne Γ`.
* `New.Period.IsKilledBy ρ s m Q`: `ρ` is potentially crystalline and `Q` evaluated at the linear
  Frobenius `New.Period.linearFrob ρ s m` is zero.
* `New.Period.IsWeilPair s 0`: `s` lies in the inertia group of `G_p`.
* `New.Period.jump ρ γ u`: the multiplicity of the Hodge–Tate jump `u : ℤ` of `ρ` at the
  `ℤ_[p]`-algebra map `γ : O → ℂ_[p]`. It is the dimension over Q̄_p (zero if infinite) of the space
  of `γ`-semilinear maps f : T → ℂ_p with f(gx) = χ(g)^(−u)·g f(x) for g near 1.
* `New.Period.HasJumps ρ γ J`: for every integer `u`, the multiplicity `jump ρ γ u` equals the
  number of times `u` occurs in the multiset `J`.

## Relation to the literature

Known result: Local Tate duality in degree 1 as an upper bound for orthogonal cocycle groups. Only
an inequality is proved. The bound is proved by Kummer theory and dévissage when `Γ` acts by
elements of `ℓ`-power order. For a general finite module `M`,
`New.DiscreteModule.local_duality_card_dvd` gives only a divisibility, by descent from an open
subgroup `U` of index prime to `#M`. It takes as a hypothesis a largest orthogonal pair of cocycle
groups over `U`, and this file supplies that pair for the reductions of crystalline cocycles
(`h_orth`, `h_max` in `card_pairingAnnihilator_mul_card_dvd`). Perfectness of the duality and the
Euler characteristic formula are outside the scope of this file, and no result in it uses them.
Source: J.-P. Serre, Galois Cohomology (1997), II §5.2 Thm 2 and §5.7; J. S. Milne, Arithmetic
Duality Theorems (2nd ed. 2006), I 2.3, 2.8.

See also `Lib.PadicHodge.Crystalline.Regularity` and `Lib.PadicHodge.ArtinSchreierSequence`.
-/

noncomputable section

/-!
## Classes of Galois lattices under duals and tensor products; pairings

The group `Γ` acts on periods through the map `toGp : Γ → G_p` given by `[OverGp Γ p]`. The results
on twisted duals, tensor products and jointly injective maps assume that `O` is a domain, finite
over `ℤ_[p]`.
-/

namespace New.Lift

section

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

end

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

variable {p : ℕ} [ThePrime p] {O Γ : Type} [CommRing O] [Algebra ℤ_[p] O] [Group Γ] [OverGp Γ p]
  {F : Filter Γ} {K : Γ → O[X] → Prop} {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} {Y L : GalLattice O Γ}
  [Module.Finite ℤ_[p] O] {K' : Γ → O[X] → Prop}
  {U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ}

/-- If every `g : Γ` acts on `L` by the scalar `χ g ^ c`, where `χ` is the cyclotomic character,
then `L` satisfies `InClass F ⊥ U` for every filter `F`, with `U` equal to `{-c}` at every embedding
`O → ℂ_[p]`. This means its periods are admissible, its only Hodge–Tate jump is `-c`, and the empty
relation `⊥` imposes no killing condition. -/
lemma InClass.of_cyclotomic_pow (c : ℤ) (h_action : ∀ (g : Γ) (x : L), L.ρ g x = χ g ^ c • x) :
    InClass F ⊥ (fun _ : O →ₐ[ℤ_[p]] ℂ_[p] ↦ {-c}) L := by
  refine ⟨isAdmissible_of_cyclotomicGp_zpow c h_action, fun g u hu ↦ ?_, nofun⟩
  rw [hasJumps_of_cyclotomicGp_zpow c h_action u, Multiset.count_ne_zero] at hu
  exact Finset.mem_singleton.2 (Multiset.eq_of_mem_replicate hu)

/-- The twisted dual `Hom(Y, O(1))` of a lattice of a class lies in the class with the same filter
`F`. Its jumps at `g` are among the `-u - 1` with `u ∈ U g`, and `Q` kills `s` on it if `K s⁻¹ Q`
holds and `toGp s` is in inertia. -/
lemma InClass.dual (h : InClass F K U Y) :
    InClass F (fun s : Γ ↦ K s⁻¹)
      (fun g : O →ₐ[ℤ_[p]] ℂ_[p] ↦ (U g).image fun u : ℤ ↦ -u - 1) Y.tateDual := by
  -- the evaluation pairing makes the dual admissible; what kills `s` on `Y` kills `s⁻¹` on it
  obtain ⟨h_adm, h_killed⟩ : IsAdmissible Y.tateDual.ρ (nearOne Γ ⊔ F) ∧
      ∀ (s : Γ) (Q : O[X]), IsWeilPair (toGp s) 0 → IsKilledBy Y.ρ s 0 Q →
        IsKilledBy Y.tateDual.ρ s⁻¹ 0 Q :=
    h.isAdmissible.of_pairing (σ := Y.tateDual.ρ) (by simp) 1 1 (by simp [Units.smul_def])
  refine ⟨h_adm, fun g u hu ↦ ?_, fun s Q hK hs ↦ ?_⟩
  · -- if `u` is a jump of the dual, then `-u - 1` is a jump of `Y`
    rw [jump_tateDual h.isPotentiallyCrystalline] at hu
    exact Finset.mem_image.2 ⟨-u - 1, h.mem_of_jump_ne_zero hu, by ring⟩
  · -- `Q` kills `s⁻¹` on `Y`, hence `s` on the dual
    simpa using h_killed s⁻¹ Q hs.inv (h.isKilledBy_of_isWeilPair hK hs.inv)

end New.Lift

/-!
## Perfect pairings and local duality for crystalline cocycles

`R` is the integer ring of a finite extension of `ℚ_ℓ`, and `Γ` maps by `𝒥.toGp` with open image to
the absolute Galois group of `ℚ_ℓ`. `L` and `L'` are potentially crystalline lattices. `b`
identifies `L'` equivariantly with the `ℤ_[ℓ]`-dual of `L`, twisted by the cyclotomic character `χ`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.KummerChartDeRham
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.BdRPlus end GRHReadable.New.Period.BdRPlus
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kummer charts: the different, the primes φ^a E of A_inf and their images in B_dR

Fix a Kummer chart `k` (`New.Lift.KummerChart`) with ring `S ⊆ A_inf` and distinguished element `E`.
The file studies the elements p_a = φ^a E and δ = zτ of A_inf and bounds the different of the chart.

## Main definitions and results

* `New.Lift.KummerChart.exists_derivative_dvd_p_pow`: a bound for the different.
* `New.Lift.phiInvToBdR`: the map `r ↦ φ^{-a} r` from `A_inf` to `B_dR`.
* `New.Lift.KummerChart.phiInvToBdR_mem_hodgeFil_one_iff`,
  `New.Lift.KummerChart.phiInvToBdR_frobE_zpow_mem_hodgeFil`: it sends `r` to an element of positive
  order exactly when `φ^a E` divides `r`, and the `m`-th power of the image of `φ^a E` has order at
  least `m`.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` in which values are taken.
* `New.Lift.KummerChart.sum_phiInvToBdR_map_mul_mem_of_mem_valueField`: `S`-linear maps `A_inf → S`
  preserve linear relations over `𝒦_a`.
* `New.Lift.KummerChart.smul_sub_mem_hodgeFil_of_valueField`: if `φ^a E` divides `gs − s` for all
  `s` in `S`, then `g` fixes the elements of `𝒦_a` of order at least `0` modulo `t`; more generally,
  the same holds for the sums `∑ l, t l s` and `∑ l, t l x`, with the `t l` in the Galois monoid.

Notions from other files:
* `New.Period.Ainf`: the ring A_inf of p-typical Witt vectors over the tilt O^♭ of the ring O_C of
  integers of C_p.
* `New.Period.tau`, `New.Period.xi`: τ = [ε^(1/p)] − 1, with φ τ = μ = [ε] − 1, and ξ = μ/τ.
* `New.Lift.FrobGroup`: the group ℤ × Γ, acting on A_inf by (n, g) ↦ φ^n j(g).
* `New.Lift.Chart.S`, `New.Lift.Chart.bicommutant`: for a chart, the Λ-subalgebra S of A_inf that is
  the image of the chart's map Λ[[X]] → A_inf, with `k.coord₀ : A_inf → S` an S-linear retraction of
  A_inf onto S, and the subalgebra S_B of B^+, the closure of S[E/p] with p inverted.
* `New.Period.hodgeFil`: the step Fil^n = t^n B_dR^+ of the filtration of B_dR, for n in ℤ.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.New.Lift.FrobGroup _root_.ValuationRing _root_.NeZero

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] (a : ℕ)

/-! ### The primes p_a = φ^a E and the element δ = zτ -/

variable {a : ℕ} {b : ℕ} (g : k.galMonoid)

/-- The subgroup Γ', with the restriction of j, is a group over G_p: its image is open. -/
@[simps]
instance instOverGpSubtypeGMemSubgroupSubgroup : OverGp k.subgroup p where
  toGp := toGp.comp k.subgroup.subtype
  isOpen_range :=
    ⟨Subgroup.isOpen_of_mem_nhds _ (nhds_one_le_map_nearOne Γ (nearOne_le fun g ↦ ⟨g, rfl⟩))⟩

lemma frobE_dvd_phi_pow_tau (h_lt : a < b) : (k.frobE a).val ∣ φ ^ b • tau := by
  -- Write `b` as `a + c + 1`: `thetaPhiInv a` sends `φ ^ (a + c + 1) τ` to `θ (φ ^ c μ) = 0`, as
  -- `φ τ = μ`.
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, b = a + c + 1 := Nat.exists_eq_add_of_lt h_lt
  simp [pow_add, mul_smul, phi_smul_ainf, phi_pow_smul c, frobE_dvd_iff]

/-- For a ≠ b, the element p_a = φ^a E does not divide p_b = φ^b E in A_inf. -/
lemma not_frobE_dvd_frobE_of_ne (h_ne : a ≠ b) : ¬(k.frobE a).val ∣ k.frobE b := by
  -- Both elements are prime, so each would divide the other. The one of smaller index divides
  -- `φ ^ n τ`, with `n` the larger index; the one of index `n` does not.
  intro h_dvd
  have prime (n : ℕ) : Prime (k.frobE n).val := by
    simp [Prime, isUnit_iff_dvd_one, frobE_dvd_iff]
  have not_dvd (n : ℕ) : ¬(k.frobE n).val ∣ φ ^ n • tau := by simp [frobE_dvd_iff]
  obtain hab | hba := h_ne.lt_or_gt
  · exact not_dvd b (((prime a).associated_of_dvd (prime b) h_dvd).dvd'.trans
      (frobE_dvd_phi_pow_tau hab))
  · exact not_dvd a (h_dvd.trans (frobE_dvd_phi_pow_tau hba))

/-! ### The action of Γ' on the chart -/

end New.Lift.KummerChart

/-! ## The fields 𝒦_a in B_dR and linearity of coordinate maps over them -/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.Algebra _root_.IntermediateField _root_.IntermediateField.algebraAdjoinAdjoin _root_.GRHReadable.New.Period.BdRPlus _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.GRHReadable.Finset _root_.Finset

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  (a : ℕ) {n : ℤ} {x y : BdR} {r : Ainf}

/-- The subfield `𝒦_a` of `B_dR` generated over the fixed field of `Γ'` by the products
`b * φ^{-a} s` with `b` in `S_B` and `s` in `S`. It is the field generated by the images of `S_B`
and of `φ^{-a} S`, see `KummerChart.valueField_eq_adjoin_union`. -/
def KummerChart.valueField : IntermediateField (localFieldOf k.subgroup) BdR :=
  IntermediateField.adjoin (localFieldOf k.subgroup)
    (Set.range fun q : k.bicommutant × k.S ↦
      algebraMap k.bicommutant BdR q.1 * phiInvToBdR a q.2)

variable {a}

namespace KummerChart

variable (g : k.galMonoid)

/-- For r in A_inf, the image of φ^{−a}(r) in B_dR lies in tB_dR^+ if and only if φ^a(E) divides
r in A_inf. -/
lemma phiInvToBdR_mem_hodgeFil_one_iff :
    phiInvToBdR a r ∈ hodgeFil 1 ↔ (k.frobE a : Ainf) ∣ r :=
  algebraMap_mem_hodgeFil_one_iff.trans (by simp [frobE_dvd_iff, ← thetaPhiInv_phi_pow a])

/-- Let `r` in A_inf be prime to `φ^a E`. Then for every integer `m` and every `y` in B_dR, the
product of `(φ^{-a} r)^m` and `y` lies in Fil^n = t^n B_dR^+ exactly when `y` does. -/
lemma mul_mem_hodgeFil_iff_of_not_frobE_dvd (hr : ¬(k.frobE a : Ainf) ∣ r) (m : ℤ) :
    phiInvToBdR a r ^ m * y ∈ hodgeFil n ↔ y ∈ hodgeFil n := by
  -- `phiInvToBdR a r` comes from a unit of `BdRPlus`: a non-unit lies in `hodgeFil 1`, which
  -- forces `k.frobE a ∣ r`.
  have hu : IsUnit (algebraMap Ainf BdRPlus ((φ ^ a)⁻¹ • r)) :=
    isUnit_iff.mpr fun h_fil ↦
      hr (phiInvToBdR_mem_hodgeFil_one_iff.mp (algebraMap_mem_hodgeFil_one_iff.mpr h_fil))
  have h_unit : phiInvToBdR a r = algebraMap BdRPlus BdR hu.unit := rfl
  have h_smul : phiInvToBdR a r ^ m * y = hu.unit ^ m • y := by
    cases m <;> simp [h_unit, Units.smul_def, smul_def']
  rw [h_smul, smul_mem_iff']

lemma phiInvToBdR_mem_valueField (s : k.S) : phiInvToBdR a s ∈ valueField a :=
  subset_adjoin _ _ ⟨(1, s), by simp⟩

/-- An element of `B_dR` fixed by `Γ'` lies in `Fil⁰` and in `𝒦₀`. -/
lemma mem_hodgeFil_zero_and_mem_valueField_zero_of_fixed
    (h_fixed : ∀ g : k.subgroup, x = toGp (g : Γ) • x) :
    x ∈ hodgeFil 0 ∧ x ∈ valueField 0 := by
  -- Tate–Sen: a fixed element of `BdR` is a constant `c` in the fixed field of `toGp Γ'`.
  obtain ⟨c, hc⟩ : ∃ c : localFieldOf k.subgroup,
      x - algebraMap (localFieldOf k.subgroup) BdR c ∈ (⊥ : Submodule BdRPlus BdR) :=
    BdR.exists_sub_mem_of_smul_sub_mem _ ⊥ fun g ↦ sub_eq_zero.mpr (h_fixed g).symm
  rw [sub_eq_zero.mp ((Submodule.mem_bot BdRPlus).mp hc)]
  exact ⟨algebraMap_mem_hodgeFil_zero, (valueField 0).algebraMap_mem c⟩

/-- Let `f : A_inf → S` be `S`-linear, and let the `v l` lie in `𝒦_a` = `valueField a`, the subfield
of `B_dR` generated over the fixed field of Γ' by the images of `S_B` and of φ^{-a} S. If the sum of
the `φ^{-a} (r l) * v l` lies in a `B_dR^+`-submodule `W` of `B_dR`, then so does the sum of the
`φ^{-a} (f (r l)) * v l`. -/
lemma sum_phiInvToBdR_map_mul_mem_of_mem_valueField (f : Ainf →ₗ[k.S] k.S) {ι : Type*} [Fintype ι]
    (v : ι → BdR) (r : ι → Ainf) (hv : ∀ l : ι, v l ∈ valueField a) {W : Submodule BdRPlus BdR}
    (h_sum : ∑ l : ι, phiInvToBdR a (r l) * v l ∈ W) :
    ∑ l : ι, phiInvToBdR a (f (r l)) * v l ∈ W := by
  -- Let `A` be the algebra generated over the constants by the products `b * φ^{-a} s`.
  let prod : k.bicommutant × k.S →* BdR := (algebraMap k.bicommutant BdR).toMonoidHom.coprod
    ((phiInvToBdR a).domRestrict k.S).toMonoidHom
  let A : Subalgebra (localFieldOf k.subgroup) BdR :=
    Algebra.adjoin (localFieldOf k.subgroup) (Set.range prod)
  -- Clear denominators: `𝒦_a` is the fraction field of `A`.
  obtain ⟨d, w, hw⟩ : ∃ (d : BdR) (w : ι → A), ∀ l, d * w l = v l := by
    obtain ⟨d, hd⟩ : ∃ d : nonZeroDivisors A, ∀ l : ι, IsLocalization.IsInteger A
        ((d : A) • (⟨v l, hv l⟩ : IntermediateField.adjoin (localFieldOf k.subgroup)
          (Set.range prod))) :=
      IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) _
    choose w hw using hd
    refine ⟨(((d : A) : BdR))⁻¹, w, fun l ↦ ?_⟩
    -- `using!`: the map from `A` to its field of fractions is the inclusion, seen only by unfolding
    simpa [Subtype.ext_iff, smul_def' (d : A), ← inv_mul_eq_iff_eq_mul₀] using! hw l
  -- The products form a monoid, so they span `A` over the constants.
  have h_span (l : ι) : ∃ (q : Finset (k.bicommutant × k.S)) (c : q → localFieldOf k.subgroup),
      ∑ i : q, c i • prod i = w l := by
    have h_mem : (w l : BdR) ∈ span (localFieldOf k.subgroup) (prod '' Set.univ) := by
      simpa using (adjoin_eq_span _ (Set.range prod)).le (w l).property
    obtain ⟨q, -, c, hc⟩ := (mem_span_image_iff_exists_fun _).mp h_mem
    exact ⟨q, c, hc⟩
  choose q c hc using h_span
  -- The conjugate `f' = φ^{-a} ∘ f ∘ φ^a` is again `S`-linear.
  let f' : Ainf →ₗ[k.S] Ainf :=
    { toFun x := (φ ^ a)⁻¹ • f (φ ^ a • x)
      map_add' := by simp
      map_smul' s x := by
        simpa [smul_def', inv_smul_eq_iff, Subtype.ext_iff] using
          f.map_smul ⟨φ ^ a • s, by simp [phi_pow_smul, ← k.coe_phi_pow]⟩ (φ ^ a • x) }
  -- Applying the extension of `f'` to `BPlus` to the terms `b * φ^{-a} (s * r l)` multiplies
  -- their sum, weighted by the `c`, by some `u` in `BdRPlus`. The extension is linear over
  -- `bicommutant` and sends such a term to `b * φ^{-a} s * φ^{-a} (f (r l))`.
  obtain ⟨u, h_mul⟩ : ∃ u : BdRPlus, ∑ l, w l * phiInvToBdR a (f (r l)) =
      (∑ l, w l * phiInvToBdR a (r l)) * algebraMap BdRPlus BdR u := by
    let term (l : ι) (bs : k.bicommutant × k.S) : BPlus :=
      bs.fst * Chart.ainfToBPlus ((φ ^ a)⁻¹ • bs.snd • r l)
    obtain ⟨u, hu⟩ : ∑ i : Σ l, q l, algebraMap (PadicAlgCl p) BdRPlus (c i.fst i.snd) *
          algebraMap BPlus BdRPlus (term i.fst i.snd) ∣
        ∑ i : Σ l, q l, algebraMap (PadicAlgCl p) BdRPlus (c i.fst i.snd) *
          algebraMap BPlus BdRPlus (k.extendToBPlus f' (term i.fst i.snd)) :=
      k.isChartOf.dvd_extendToBPlus _ (fun i : Σ l, q l ↦ (c i.fst i.snd).property) f'
        fun i ↦ term i.fst i.snd
    -- evaluate the extension of `f'` on each term; it is linear over `bicommutant`
    simp [term, f', k.extendToBPlus_mul, k.extendToBPlus_ainfToBPlus,
      -not_isEmpty_of_nonempty] at hu
    refine ⟨u, ?_⟩
    -- regroup the sum over the pairs `(l, i)`; the two sides then agree only up to the maps
    -- `B^+ → B_dR^+ → B_dR` and `S_B → B_dR`, which `simp` does not identify without unfolding
    with_unfolding_all
      simpa [← hc, prod, sum_mul, sum_sigma', smul_def', mul_assoc,
        -not_isEmpty_of_nonempty] using!
        congr(algebraMap BdRPlus BdR $hu)
  -- Multiply by `d`: the new sum is `u` times the old one.
  have h_scale (z : ι → BdR) : ∑ l, z l * v l = d * ∑ l, w l * z l := by
    simp only [← hw, mul_sum, mul_assoc, mul_comm (z _)]
  have h_new : ∑ l, phiInvToBdR a (f (r l)) * v l = u • ∑ l, phiInvToBdR a (r l) * v l := by
    rw [h_scale, h_scale, h_mul, Algebra.smul_def]
    ring
  rw [h_new]
  exact smul_mem W u h_sum

end KummerChart

end New.Lift

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.Modules
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Kisin modules of Kummer charts: lattices with jump sets, letter projectors, invariant forms

For a Kummer chart `k : New.Lift.KummerChart Γ` there is a ring S ⊂ A_inf, the image of Λ⟦X⟧ with
Λ = W(𝔽_{p^f}), and a subgroup Γ' of Γ. Kisin modules are defined inside `L.Ambient = W(C^♭) ⊗ L`
for a lattice L with prescribed jump sets. The objects are functorial in L and compatible with
Frobenius and with Γ'. They split according to the letters `i ∈ 𝔽_{p^f}ˣ`, on which the root of
unity ζ of the coefficients acts as the Teichmüller lift `ω i = letterTeich i`.

## Main definitions and results

* `New.Lift.KummerChart.Letter`: the letters, the units i of 𝔽_{p^f}. For coefficients O with
  ζ^(p^f − 1) = 1 (`New.Lift.KummerChart.Coeffs`), the letter i cuts out the part
  `New.Lift.KummerChart.JumpLattice.letterPart` where ζ = [i].
* `New.Lift.KummerChart.JumpLattice`: a lattice L, crystalline over Γ', with a finite set
  `jumpSet i` of integers for each letter that holds its jumps at the embeddings above i.
* `New.Lift.KummerChart.JumpLattice.forms`: forms, A_inf-linear maps to B_dR that are Γ'-equivariant
  on 1 ⊗ L.
* `New.Lift.KummerChart.JumpLattice.kisinAinf`, `New.Lift.KummerChart.JumpLattice.kisinModule`,
  `New.Lift.KummerChart.JumpLattice.kisinLoc`: an A_inf-module cut out by forms, the Kisin module N,
  and N with all φ^a E inverted.
* `New.Lift.KummerChart.JumpLattice.mem_letterPart_iff_letterProj`,
  `New.Lift.KummerChart.JumpLattice.sum_letterProj`: `e i = letterProj i` projects onto the letter
  `i`, and the `e i` sum to the identity.
* `New.Lift.KummerChart.JumpLattice.exists_span_formsOfType_mod_pred`: the functionals of type `u`
  at `i`, modulo those of type `u - 1`, are spanned over Q̄_p by at most `L.jumpMultiplicity i u` of
  them.
* `New.Lift.KummerChart.JumpLattice.formsOfType_subset_pred_of_notMem`: if `n ∉ L.jumpSet i`, the
  functionals of type `n` at `i` are of type `n - 1`.

Notions from other files:
* `New.Lift.KummerChart`: a chart Λ⟦X⟧ → A_inf (ring `S`, element `E` generating ker θ,
  `frobE a` = φ^a(E)) together with a subgroup Γ' of Γ whose fixed field it belongs to.
* `New.Lift.GalLattice`: a finite free O-module with an O-linear representation of Γ.
* `New.Period.WittCFlat`: the ring W(C^♭) of p-typical Witt vectors over the fraction field C^♭ of
  the tilt O^♭ of the ring of integers of C_p.
* `New.Period.overZp`: a representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.jump`: the multiplicity of a Hodge–Tate jump u of a representation at an embedding γ
  of the coefficients into ℂ_p.

## Relation to the literature

Known result: Hodge–Tate weights of Kisin modules. This is the analogue, for the Kisin module of one
Kummer chart inside A_inf, of the statements on Wach modules in the literature. This file proves
only the bounds on the weights, not that the Galois action is trivial modulo the variable. It holds
per unramified embedding of the coefficients, and it gives only upper bounds by the multiplicity of
each jump.
Source: L. Berger, Limites de représentations cristallines, Compositio Math. 140 (2004), 1473–1498,
§III; N. Wach, Représentations p-adiques potentiellement cristallines, Bull. SMF 124 (1996),
375–400.

See also `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

/-!
## Letters, lattices with jump sets, forms and Kisin modules

* `New.Lift.saturateBy`: the saturation of a submodule P by a submonoid M, the x with mx in P for
  some m in M.
* `New.Lift.KummerChart.Letter`, `New.Lift.KummerChart.Coeffs`,
  `New.Lift.KummerChart.JumpLattice`: the letters, rings of coefficients with a root ζ, and
  lattices with jump sets.
* `New.Lift.KummerChart.JumpLattice.letterOp`, `letterPart`, `letterProj`: the operator ω(i)⁻¹ζ,
  the part at the letter i, and the projector onto it.

Conventions: `New.Lift.FrobGroup Γ` = ℤ × Γ acts on W(C^♭) ⊗ L, with φ the Frobenius;
`DiagTensor.mk 1 t` is 1 ⊗ t; `hodgeFil n` is tⁿB_dR^+; E is an element of S, a generator of ker θ,
and `k.frobE a` is φ^a E.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.Fintype _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X] {Q : Submodule R X}

/-! ### Saturation of a submodule -/

lemma mem_saturateBy_of_mem {M : Submonoid R} {x : X} (hx : x ∈ Q) : x ∈ saturateBy M Q :=
  ⟨1, one_mem M, by simpa using hx⟩

namespace KummerChart

/-! ### Letters, coefficients and lattices with jump sets -/

variable {k} {O : Coeffs} {L : JumpLattice O} (L' : JumpLattice O) (i : Letter) (l a : ℕ) (u : ℤ)

namespace JumpLattice

/-! ### Forms and the Kisin module -/

/-- The A_inf-submodule of W(C^♭) ⊗ L spanned by the elements 1 ⊗ y, y in L. -/
def ainfLattice : Submodule Ainf L.Ambient := span Ainf (M := L.Ambient) (range (DiagTensor.mk 1))

/-- The set of A_inf-linear maps μ: W(C^♭) ⊗ L → B_dR that are Γ'-equivariant on 1 ⊗ L, that is,
μ(1 ⊗ gt) = g·μ(1 ⊗ t). -/
def forms : Set L.Functional :=
  {μ : L.Functional | ∀ (t : L.Carrier) (g : k.subgroup),
    μ (DiagTensor.mk 1 (L.ρ g t)) = toGp g.val • μ (DiagTensor.mk 1 t)}

/-- The A_inf-module of the x in A_inf[1/τ] ⊗ L (some power of the element `tau` of A_inf sends x
into the A_inf-span of the 1 ⊗ y, y in L) with μ(φ^n x) in B_dR^+ for all n ≥ 1 and all μ in
`New.Lift.KummerChart.JumpLattice.forms`. -/
def kisinAinf : Submodule Ainf L.Ambient :=
  saturateBy (Submonoid.powers tau) L.ainfLattice ⊓
    { carrier := {x : Ambient | ∀ n : ℕ, ∀ μ ∈ L.forms, μ (φ ^ (n + 1) • x) ∈ hodgeFil 0}
      add_mem' := by aesop
      zero_mem' := by simp
      smul_mem' := by simp_all [frobGroup_smul_smul, smul_of_tower_mem] }

/-- The invariant functionals μ (`New.Lift.KummerChart.JumpLattice.forms`) whose restriction to
1 ⊗ L comes from a Z_p-linear map of L into the period ring `Bmax`. -/
def crysForms : Set L.Functional :=
  {μ ∈ L.forms | ∃ l : L.Carrier →ₗ[ℤ_[p]] Bmax, ∀ t : Rep.of (overZp L.ρ),
    μ (DiagTensor.mk 1 t) = algebraMap Bmax BdR (l t)}

/-- For an A_inf-submodule Q of W(C^♭) ⊗ L, the S-submodule of the x in Q on which every form in
`New.Lift.KummerChart.JumpLattice.forms` takes values in the field 𝒦₀ = `valueField 0`, a subfield
of B_dR that contains the image of S. -/
def valueFieldPoints (Q : Submodule Ainf L.Ambient) : Submodule k.S L.Ambient where
  carrier := {x ∈ Q | ∀ μ ∈ L.forms, μ x ∈ valueField 0}
  add_mem' := by aesop
  zero_mem' := by simp
  smul_mem' s x hx := by
    obtain ⟨hx_mem, hx_val⟩ := hx
    refine ⟨smul_mem _ _ hx_mem, fun μ hμ ↦ ?_⟩
    -- `μ (s • x)` is the product of the image of `s` and `μ x`, both in `valueField 0`
    simpa [phiInvToBdR, smul_def', IsScalarTower.algebraMap_apply k.S Ainf BdR] using
      mul_mem (phiInvToBdR_mem_valueField s) (hx_val μ hμ)

/-- The Kisin module of L: the S-module of the x in `New.Lift.KummerChart.JumpLattice.kisinAinf` on
which all Γ'-equivariant forms take values in the field 𝒦₀ (`New.Lift.KummerChart.valueField`). -/
abbrev kisinModule : Submodule k.S L.Ambient := valueFieldPoints L.kisinAinf

/-- The image of `New.Lift.KummerChart.JumpLattice.kisinAinf` under φ^l. It is the A_inf-submodule
of the x in W(C^♭)⊗L with φ^{−l}x in `New.Lift.KummerChart.JumpLattice.kisinAinf`. -/
def frobKisinAinf : Submodule Ainf L.Ambient := L.kisinAinf.comap (semilinearAct (φ ^ l)⁻¹)

/-! ### Equivariant maps -/

/-- The x in W(C^♭) ⊗ L that some non-zero divisor of A_inf multiplies into the A_inf-span of
the elements 1 ⊗ y, y in L. -/
abbrev fracSpan : Submodule Ainf L.Ambient := saturateBy (nonZeroDivisors Ainf) L.ainfLattice

/-- The least natural number a such that all Hodge–Tate jumps of L, as a Z_p-representation of
Γ', lie in [−a, a]; it is 0 if there is none. -/
def jumpBound : ℕ :=
  sInf {a : ℕ | ∀ u : ℤ,
    jump ((overZp L.ρ).comp k.subgroup.subtype) (ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -a ≤ u ∧ u ≤ a}

end JumpLattice

end KummerChart

end New.Lift

/-!
## Letter projectors, functoriality, and forms of a given type

A functional is an `A_inf`-linear map `L.Ambient → B_dR`. It is invariant (`forms`) if it is
`Γ'`-equivariant on `1 ⊗ L`. It is of type `u` at `i` (`formsOfType`) if moreover it maps
`letterProj i (1 ⊗ L)` into `t ^ (-u) B_dR⁺`.
-/

namespace New.Lift.KummerChart.JumpLattice

open _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L L' : JumpLattice O} {l a b : ℕ} {i i' : Letter} {n : ℤ}
  {x : L.Ambient} (g : k.galMonoid) (F : L.Hom L') (m : FrobGroup Γ) {μ : L.Functional}

/-! ### The projectors to the letters -/

/-- The ring S of the chart acts on W(C^♭) ⊗ L through its inclusion in A_inf. -/
lemma smul_eq_val_smul (s : k.S) : s • x = s.val • x := rfl

/-! ### Small facts on the Kisin module and the constants -/

lemma frobKisinAinf_zero : L.frobKisinAinf 0 = L.kisinAinf := by
  simp [frobKisinAinf, Submodule.ext_iff]

/-- The unit `frobEUnit a` acts by the element φ^a E of S, also on powers. -/
lemma frobEUnit_pow_smul (n : ℕ) : k.frobEUnit a ^ n • x = (k.frobE a).val ^ n • x := by
  simp [Units.smul_def, frobEUnit, ← map_pow]

/-- The B_dR-linear map sending μ: W(C^♭) ⊗ L → B_dR to the vector of its values μ(1 ⊗ e_l) on a
chosen Z_p-basis (e_l) of L. -/
noncomputable def basisValues : L.Functional →ₗ[BdR] Fin (Module.finrank ℤ_[p] L.Carrier) → BdR :=
  LinearMap.pi fun l ↦ LinearMap.applyₗ' BdR
    (DiagTensor.mk 1 (finBasis ℤ_[p] (Rep.of (overZp L.ρ)) l))

/-- The A_inf-span of the `1 ⊗ y`, y in L, is spanned by the `1 ⊗ e_l` for the chosen ℤ_p-basis
(e_l) of L. -/
lemma ainfLattice_eq_span_basis :
    L.ainfLattice = span Ainf
      (Set.range (DiagTensor.mk 1 ∘ finBasis ℤ_[p] (Rep.of (overZp L.ρ)))) := by
  -- the vectors `1 ⊗ t` are the `ℤ_[p]`-span of those with `t` in the basis
  rw [← span_span_of_tower ℤ_[p], range_comp, ← map_span, Module.Basis.span_eq, Submodule.map_top,
    LinearMap.coe_range]
  rfl

/-! ### Invariant functionals and their conjugates -/

/-- Two functionals that agree on `1 ⊗ L` agree on `L.fracSpan`, since `B_dR` is torsion-free over
`A_inf`. -/
lemma apply_eq_of_mem_fracSpan (f f' : L.Functional) (h_values : basisValues f = basisValues f') :
    x ∈ L.fracSpan → f x = f' x := by
  rintro ⟨r, hr, hrx⟩
  -- `f` and `f'` agree on the span of the `1 ⊗ e_l`, which contains `r • x`.
  have h_eqOn : Set.EqOn f f'
      (Set.range (DiagTensor.mk 1 ∘ finBasis ℤ_[p] (Rep.of (overZp L.ρ)))) := by
    simpa [basisValues, funext_iff] using h_values
  have h_smul : f (r • x) = f' (r • x) := f.eqOn_span h_eqOn (ainfLattice_eq_span_basis.le hrx)
  simpa [smul_right_inj, show r ≠ 0 by simpa using hr] using h_smul

/-- The A_inf-span of the `1 ⊗ y`, y in L, is stable under ℤ × Γ. -/
lemma smul_mem_ainfLattice : x ∈ L.ainfLattice → m • x ∈ L.ainfLattice := fun hx ↦
  mapsTo_span (f := semilinearAct m) (by simp) hx

/-- `L.fracSpan` is stable under ℤ × Γ: if r x lies in the lattice, so does (m r)(m x). -/
lemma smul_mem_fracSpan : x ∈ L.fracSpan → m • x ∈ L.fracSpan := by
  rintro ⟨r, hr, hrx⟩
  refine ⟨m • r, ?_, ?_⟩
  · -- `m` acts on A_inf by a ring automorphism, so it keeps non-zero divisors.
    simpa [smul_eq_zero_iff_eq] using hr
  · -- `(m • r) • (m • x) = m • (r • x)`, and `r • x` lies in the lattice.
    rw [← frobGroup_smul_smul]
    exact smul_mem_ainfLattice m hrx

lemma mk_one_mem_ainfLattice (t : Rep.of (overZp L.ρ)) : no_index (.mk 1 t) ∈ L.ainfLattice :=
  subset_span ⟨t, rfl⟩

/-! ### The letters decompose the module -/

/-! ### Functionals of given type and Hodge–Tate jumps -/

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.RadiusLemma
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The radius lemma: after Frobenius a frame is a constant basis times a unit over A

The radius lemma for a chart (`New.Lift.Chart`): a subring S of A_inf, the image of Λ⟦X⟧, where
Λ = W(𝔽_{p^𝔣}) are the constants; the image z of X is a Teichmüller lift, and E = z^e·(unit) + p is
an associate of ξ. Further A = `New.Period.Amax`, B⁺ = A[1/p] = `New.Period.BPlus`, φ is the
Frobenius, and t is a Galois element with `c.FixesThetaZ t`.

* `New.Lift.Chart.exists_E_pow_mul_eq_tau_pow_mul_iff`: A_inf[1/τ] ∩ S_B[1/E] = S.
* `New.Lift.Chart.tau_mul_z_dvd_smul_sub`: τz divides ty − y in B⁺ for every y in S_B.
* `New.Lift.Chart.radius_lemma`: if tz = [ε]z, Z has entries in S_B with Z'·Z = E^h and tZ = Z·G for
  some G over A_inf, and 3e ≤ p^l, then φ^l(Z) = φ^l(E)^b·C·V with C constant and V invertible over
  A (`New.Lift.Chart.IsRadiusFactorization`).

Notions from other files:
* `New.Period.tau`, `New.Period.mu`, `New.Period.xi`: the elements τ = [ε^{1/p}] − 1, μ = [ε] − 1
  and ξ of A_inf, with ξτ = μ; `New.Period.theta` is Fontaine's map θ : A_inf → O_C.
* `New.Lift.Chart.ainfToBPlus`: the structure ring homomorphism from A_inf to B⁺.
* `New.Lift.Chart.bicommutant`: the S-subalgebra S_B of the y in B⁺ whose multiplication commutes
  with every S-linear endomorphism of B⁺ that preserves the image of A. It contains p⁻¹ and is the
  p-adic closure of S[E/p] with p inverted (`New.Lift.Chart.adjoinEDivPClosure_eq_bicommutant`).
* `New.Lift.Chart.FixesThetaZ`: `c.FixesThetaZ t` says that t fixes the constants Λ and θ(z).

## Relation to the literature

Known result: Dwork's trick, giving an integral crystalline comparison with a uniform denominator.
Here `radius_lemma` gives φ^l(Z) = φ^l(E)^b·C·V, with C fixed by every g that fixes Λ and V
invertible over A_max. Whenever e·A ≤ p^l·δ, the y with Vy natural modulo E^A span at least
p^{4δ}S^d.
Source: M. Kisin, Crystalline representations and F-crystals, Progr. Math. 253 (2006), Lemma 1.2.6;
M. Kisin, Potentially semi-stable deformation rings, JAMS 21 (2008), Lemma 2.2; B. Bhatt,
P. Scholze, Prismatic F-crystals and crystalline Galois representations (2023), proof of Thm 5.6.

See also `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

namespace New.Lift.Chart

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.BPlus _root_.GRHReadable.Matrix _root_.Matrix _root_.Algebra _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.WittVector _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Function _root_.Function _root_.NeZero _root_.GRHReadable.RingHom _root_.RingHom _root_.Algebra.RingHom _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {p : ℕ} [ThePrime p] {c : Chart} {d : Type} [Fintype d] [DecidableEq d] {t : Gp p}

/-- Let `tau` be the element τ = [ε^{1/p}] − 1 of `Ainf` = W(O^♭), the Witt vectors of the tilt of
O_{C_p}. Let `c` be a chart, with the image `c.S` of Λ⟦X⟧ in `Ainf`, and let `c.E` be its element
of `c.S` that is ξ times a unit, seen in `Ainf`. If the image of `tau ^ m` under the structure map
`ainfToBPlus : Ainf → BPlus` divides the image of `c.E ^ h * a`, for some `a` in `Ainf`, then
`tau ^ m` already divides `a` in `Ainf`. -/
lemma tau_pow_dvd_of_dvd_E_pow_mul {m h : ℕ} {a : Ainf}
    (h_dvd : ainfToBPlus (tau ^ m) ∣ ainfToBPlus (c.E ^ h * a)) : tau ^ m ∣ a := by
  rw [← mul_one (tau ^ m), ← pow_zero (c.z : Ainf)] at h_dvd ⊢
  exact tau_pow_mul_z_pow_dvd_of_dvd_E_pow_mul h_dvd

/-! ### The action of t and the radius lemma -/

omit [DecidableEq d] in
lemma mem_natCongruentSet {M : Matrix d d BPlus} {A : ℕ} {y : d → c.S} :
    y ∈ natCongruentSet c M A ↔
      ∃ r : d → ℕ, ∀ i : d, ainfToBPlus c.E ^ A ∣ (M *ᵥ fun k : d ↦ ainfToBPlus (y k)) i - r i :=
  Iff.rfl

end New.Lift.Chart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.FrameTheorem
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Lift.Chart end GRHReadable.New.Lift.Chart
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The frame theorem for Kisin modules and stability under normalising Galois elements

Let `L` be a lattice datum over a Kummer chart `k`. The ring `S` of `k` has a variable `z` and the
element `E = z ^ e * unit + p`, and `k.frobE m` is `φ ^ m E`; `phiInvToBdR 0` is the map
`Ainf → BdR`. Let `h = L.jumpBound` and `τ = [ε^{1/p}] − 1`. A form is an `Ainf`-linear map
`W(C♭) ⊗ L → B_dR`. Those in `L.forms` are `Γ'`-equivariant on `1 ⊗ L`. They cut out the
`Ainf`-module `L.kisinAinf` and the Kisin module `N = L.kisinModule` over `S`. `L.ainfLattice` is
`Ainf ⊗ L`; `L.fracSpan` holds the `x` with `r • x ∈ L.ainfLattice` for some non-zero divisor `r` of
`Ainf`, and `L.frobKisinAinf l` is `φ ^ l (L.kisinAinf)`.

## Overview of this theory

A chart (`New.Lift.Chart`) is a `Λ`-algebra map `Λ⟦X⟧ → A_inf`, with `Λ = W(𝔽_{p^f})`. It sends `X`
to a non-unit Teichmüller lift `z = [ϖ^♭]`. It sends some `X^e V + p`, with `V` a unit, to a
generator `E` of `ker θ`. `S` is its image. `B⁺` (`New.Period.BPlus`) receives `A_inf` and maps to
`B_max` (`New.Period.Bmax`) and `B_dR`. Its `S`-subalgebra `S_B` (`New.Lift.Chart.bicommutant`) is
the `p`-adic closure of `S[E/p]` with `p` inverted
(`New.Lift.Chart.adjoinEDivPClosure_eq_bicommutant`). Put `μ = [ε] - 1`, with `ε` a compatible
system of `p`-power roots of unity, and `τ = φ⁻¹ μ`.

* Let `K` be the field fixed by an open subgroup `G_K` of `Gal(ℚ̄_p/ℚ_p)`. There is a Kummer chart
  (`New.Lift.KummerChart`) with `Λ` and `θ z` fixed by `G_K` and `e f = [K : ℚ_p]`
  (`New.Lift.exists_kummerChart`).
* Let `c` be a chart for `G_K` (`IsChartOf`). Let `T` be a crystalline `ℤ_p`-lattice with action
  `ρ`, whose jumps (the `k` with `New.Period.jump` nonzero) lie in `[-a, b]`. In a basis of `T`
  there are three objects. The first is `P`, invertible over `B_max`, with `ρ(g) · g P = P`. The
  second is a unit `v` with `E τ v = μ`. The third is `U` over `B⁺`, whose image in `B_max` is
  `(E τ)^a P`. This `U` satisfies the predicate `IsPeriodMatrix` with height `a + b` and Frobenius
  factor `v^a` (`New.Lift.Chart.IsChartOf.exists_isPeriodMatrixOf`).
* Take such a `U` of height `h` and factor `v`. There are `Q` and `Q'` over `A_inf`, `Z` over `S_B`
  and `B` over `S` with `Q Q' = τ^h`, `U Z = E^h Q` and `φ Q = v Q B`
  (`New.Lift.Chart.IsPeriodMatrix.exists_frame`).
* On a Kummer chart, let `h = jumpBound`. Let `N` be the `S`-module `kisinModule` and `M` its
  `A_inf`-span `kisinAinf`. Then `τ^h` maps `M` into `ainfLattice` and back, and `E^h φ N ⊆ N`. Take
  a crystalline form `λ` (`crysForms`, valued in `B_dR`). Then `E^h λ(N)` lies in the image of
  `S_B`. Suppose `d ∈ A_inf` is such that `d ∣ E^m r` in `B⁺` forces `d ∣ r`. Then `x ∈ M` lies in
  `d M` once, for one `n`, `E^n λ(x) ∈ d B⁺` for all such `λ`
  (`New.Lift.KummerChart.JumpLattice.mem_smul_kisinAinf_of_crysForms`).

This is a substitute, in the form needed here, for part of Kisin's theorem on the module of a
crystalline lattice (Kisin 2006; Bhatt–Morrow–Scholze 2018). The inclusion `E^n N ⊆ S φ N` and an
equivalence of categories are not stated.

Contents of the files. `Charts`: coordinates and an approximation lemma.
`Bicommutant`: extension to `B⁺`.
`PeriodMatrixBasis`: `U`, and `Q` with `det Q ≠ 0`. `PeriodMatrixFrame`: `p ∤ det Q`, hence the
frame. `KummerChartDeRham`: the different, and values in `B_dR`. `Modules`: `M`, `N` and the
`B_dR`-valued forms. `FrameTheorem`: `N` as the `S`-span of the columns of `τ^{-h} Q`, using
`Lib.PadicHodge.RadiusLemma`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.frame_theorem`: a relation `∑ c i • v i = 0` among vectors of
  `L.valueFieldPoints L.fracSpan` still holds after applying any `k.S`-linear `f : Ainf → k.S` to
  the coefficients (`New.Lift.KummerChart.JumpLattice.FrameProperties`).
* `New.Lift.KummerChart.JumpLattice.valueFieldPoints_frobKisinAinf_eq_span`: the vectors of
  `φ ^ l (L.kisinAinf)` on which all forms in `L.forms` take values in `k.valueField 0` form the
  `S`-span of `φ ^ l N`.
* `New.Lift.KummerChart.JumpLattice.smul_mem_kisinAinf`: an element `g` that conjugates `Γ'` into
  itself preserves the module `New.Lift.KummerChart.JumpLattice.kisinAinf`. The reason is that
  conjugation by `g` keeps forms `Γ'`-equivariant
  (`New.Lift.KummerChart.JumpLattice.conjForm_mem_forms`).

Notions from other files:
* `New.Lift.KummerChart.JumpLattice`: A finite free O-module with an action of Γ, crystalline over
  Γ', together with a finite set of integers for each embedding of O in `ℂ_[p]` that contains the
  jumps at that embedding. It also carries finite sets of integers indexed by `Letter`, which this
  file does not use directly.
* `New.Lift.KummerChart.JumpLattice.Ambient`: The module W(C^♭)⊗L for the lattice underlying L;
  `DiagTensor.mk 1 t` is the vector 1 ⊗ t.
* `New.Lift.KummerChart.JumpLattice.kisinAinf`: The x in A_inf[1/τ] ⊗ L with μ(φ^n x) in B_dR^+ for
  all n ≥ 1 and all μ in `L.forms`, where τ = [ε^{1/p}] − 1. The Kisin module consists of those x on
  which all forms in `L.forms` take values in the subfield `k.valueField 0` of B_dR.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` and `Lib.PadicHodge.Kisin.Modules` for sources.
-/

/-! ## The frame theorem: spanning and bounded height -/

section FrameTheorem

namespace New.Lift.KummerChart.JumpLattice

open _root_.GRHReadable.New.Period _root_.Pointwise _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.FaithfulSMul _root_.GRHReadable.Matrix _root_.Matrix _root_.Algebra _root_.MulSemiringAction _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.LinearMap _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.algebraMap
open _root_.GRHReadable.New.Lift.Chart hiding φ

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O}

/-- Every `ℤ_[p]`-linear map `f` from the lattice `L` to `BdR` is the restriction of some
form `μ` to the vectors `1 ⊗ t`. -/
lemma exists_functional_extend (f : Rep.of (overZp L.ρ) →ₗ[ℤ_[p]] BdR) :
    ∃ μ : L.Functional, ∀ t : Rep.of (overZp L.ρ), μ (DiagTensor.mk 1 t) = f t := by
  -- Over the field `BdR`, some linear map `Ψ` on `BdR ⊗ WittCFlat` with values in
  -- `L.Carrier →ₗ BdR` sends the non-zero vector `1` to `f`. Its restriction to `WittCFlat` is
  -- `Ainf`-linear and defines `μ`.
  have h_nontrivial : Nontrivial (BdR ⊗[Ainf] WittCFlat) :=
    nontrivial_of_algebraMap_injective_of_isDomain Ainf BdR WittCFlat
      (algebraMap_injective Ainf BdR) (algebraMap_injective Ainf WittCFlat)
  obtain ⟨Ψ, -, hΨ⟩ :=
    exists_extend_of_notMem (K := BdR) (p := ⊥) (v := (1 : BdR ⊗[Ainf] WittCFlat)) 0 one_ne_zero f
  exact ⟨AlgebraTensorModule.lift ((liftBaseChangeEquiv BdR).symm Ψ), DFunLike.congr_fun hΨ⟩

/-- Let `μ` and `μ'` be forms, `g ∈ Γ`, and let `A` be an invertible matrix over `BdR` with
`ρ(g) * g(A) = A`, where `ρ(g)` is the matrix of `g` in the basis `finBasis ℤ_[p] L.Carrier`. Then
`μ'(1 ⊗ g t) = g • μ(1 ⊗ t)` for all `t` if and only if
`basisValues μ' ᵥ* A = g • (basisValues μ ᵥ* A)`; here `basisValues` is the vector of values
of a form on the basis vectors `1 ⊗ e i`. -/
lemma equivariant_iff_basisValues {μ : L.Functional} {g : GroupOverGp.G}
    {A : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) BdR}
    {μ' : L.Functional} (hA : IsUnit A)
    (h_cocycle : (repMatrix L.ρ (finBasis ℤ_[p] L.Carrier) g).map (algebraMap ℤ_[p] BdR) *
      A.map (fun x : BdR ↦ toGp g • x) = A) :
    (∀ t : L.Carrier, μ' (DiagTensor.mk 1 (L.ρ g t)) = toGp g • μ (DiagTensor.mk 1 t)) ↔
      basisValues μ' ᵥ* A = toGp g • basisValues μ ᵥ* A := by
  set P := (repMatrix L.ρ (finBasis ℤ_[p] L.Carrier) g).map (algebraMap ℤ_[p] BdR)
  set gA := A.map (fun x : BdR ↦ toGp g • x)
  -- Both sides of the matrix equation are products with the invertible matrix `gA = g • A`:
  -- the left one by `h_cocycle : P * gA = A`, the right one since `g` acts by a ring map.
  have h_left : basisValues μ' ᵥ* A = basisValues μ' ᵥ* P ᵥ* gA := by rw [vecMul_vecMul, h_cocycle]
  have h_right : toGp g • basisValues μ ᵥ* A = (toGp g • basisValues μ) ᵥ* gA :=
    funext ((toRingHom (Gp p) BdR (toGp g)).map_vecMul A (basisValues μ))
  have h_unit : IsUnit gA := hA.map (toRingHom (Gp p) BdR (toGp g)).mapMatrix
  have h_entry (l : Fin (finrank ℤ_[p] L.Carrier)) :
      (basisValues μ' ᵥ* P) l = μ' (.mk 1 (L.ρ g (finBasis ℤ_[p] L.Carrier l))) := by
    simp [P, repMatrix, toMatrixAlgEquiv_apply, ← smul_def', ← commutes, ← map_smul_of_tower,
      ← map_sum, -LinearMap.map_smulₛₗ, -map_smul, vecMul, dotProduct, basisValues]
  rw [h_left, h_right, (vecMul_injective_of_isUnit h_unit).eq_iff]
  simp only [funext_iff, h_entry]
  refine ⟨fun h l ↦ h (finBasis ℤ_[p] L.Carrier l), fun h t ↦ ?_⟩
  -- The forms `conjForm μ' g` and `μ` agree on a basis, so they agree on `L.fracSpan`.
  have h_row : basisValues (conjForm μ' g) = basisValues μ := funext fun l ↦ by
    simp [h, basisValues]
  simpa [inv_smul_eq_iff] using
    apply_eq_of_mem_fracSpan (conjForm μ' g) μ h_row
      (mem_saturateBy_of_mem (mk_one_mem_ainfLattice t))

/-- The module `L.kisinAinf` lies in `L.fracSpan`: a power of `τ` is a non-zero divisor of
`Ainf`. -/
lemma kisinAinf_le_fracSpan : L.kisinAinf ≤ L.fracSpan := by
  rintro x ⟨⟨_, ⟨N, rfl⟩, hτx⟩, -⟩
  exact ⟨tau ^ N, by simp, hτx⟩

/-! ### A frame of the lattice

The proof of `frame_theorem` reads everything off a frame of `L` (`Frame`): the period matrix
`(E * τ) ^ a • M` of `L`, with `a = L.jumpBound`, and the frame `Q`, `Q'`, `Z`, `Y`, `B` that
`New.Lift.Chart.IsPeriodMatrix.exists_frame` gives for it. -/

/-- The vector `∑ i, t i • (1 ⊗ e i)` of `L.ainfLattice` with coordinates `t` in the basis
`e = finBasis ℤ_[p] L.Carrier`. -/
noncomputable def latticeVec (L : JumpLattice O) :
    (Fin (finrank ℤ_[p] L.Carrier) → Ainf) →ₗ[Ainf] L.Ambient :=
  Fintype.linearCombination Ainf (DiagTensor.mk 1 ∘ finBasis ℤ_[p] L.Carrier)

lemma ainfLattice_eq_range_latticeVec : L.ainfLattice = (latticeVec L).range := by
  simp [ainfLattice_eq_span_basis, latticeVec]

/-- The ring map `Bmax → BdR` that applies `φ ^ m` and then maps to `BdR`. -/
noncomputable def frobPowToBdR (m : ℕ) : Bmax →+* BdR :=
  (algebraMap Bmax BdR).comp (toRingHom FrobGal Bmax (.ofAdd m, 1))

/-- A frame of the lattice `L`, with `a = L.jumpBound`: a period matrix `U` made from an invertible
matrix `M` (`New.Lift.Chart.IsPeriodMatrixOf`), the matrices `Q`, `Q'`, `Z`, `Y`, `B` of
`New.Lift.Chart.IsPeriodMatrix.exists_frame`, and vectors `n i` such that `τ ^ a • n i` is the
vector of `L.ainfLattice` with coordinates the column `i` of `Q`. -/
structure Frame (L : JumpLattice O) where
  /-- An invertible matrix over `Bmax` with invariant columns. -/
  M : GL (Fin (finrank ℤ_[p] L.Carrier)) Bmax
  /-- The period matrix, over `BPlus`. -/
  U : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) BPlus
  /-- The unit `μ / (E * τ)` of `Ainf`. -/
  v : Ainfˣ
  /-- The period matrix is made from `M` by the factor `(E * τ) ^ a`, with unit `v`. -/
  isPeriodMatrixOf : k.chart.IsPeriodMatrixOf ((overZp L.ρ).comp k.subgroup.subtype) L.jumpBound
    L.jumpBound (finBasis ℤ_[p] L.Carrier) M.val U v
  /-- The frame matrix over `Ainf` whose columns give the basis. -/
  Q : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) Ainf
  /-- An inverse of `Q` up to `τ ^ (a + a)`. -/
  Q' : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) Ainf
  /-- The matrix over `BPlus` with entries in `k.bicommutant` that carries `U` to
  `E ^ (a + a) • Q`. -/
  Z : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) BPlus
  /-- An inverse of `Z` up to `E ^ (a + a)`. -/
  Y : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) BPlus
  /-- The matrix over `S` through which the Frobenius acts on `Q`. -/
  B : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) k.S
  /-- `Q * Q' = τ ^ (a + a)`. -/
  Q_mul_Q' : Q * Q' = tau ^ (L.jumpBound + L.jumpBound) • 1
  /-- The entries of `Z` lie in `k.bicommutant`. -/
  Z_mem : ∀ i j : Fin (finrank ℤ_[p] L.Carrier), Z i j ∈ k.bicommutant
  /-- `U * Z = E ^ (a + a) • Q`. -/
  U_mul_Z : U * Z = k.E.val ^ (L.jumpBound + L.jumpBound) • Q.map ainfToBPlus
  /-- `Y * Z = E ^ (a + a)`. -/
  Y_mul_Z : Y * Z = k.E.val ^ (L.jumpBound + L.jumpBound) • 1
  /-- The Frobenius acts on `Q` by `φ Q = v ^ a • (Q * B)`. -/
  map_frobEnd_Q : Q.map frobEnd = v ^ L.jumpBound • (Q * B.map (↑))
  /-- The elements of `FixesThetaZ` act on `Z` through matrices over `Ainf`. -/
  exists_smul_Z : ∀ g : Gp p, k.FixesThetaZ g →
    ∃ G : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) Ainf,
      g • Z = Z * G.map ainfToBPlus
  /-- The vectors `τ ^ (-a) • Qᵀ i`. -/
  n : Fin (finrank ℤ_[p] L.Carrier) → L.Ambient
  /-- `τ ^ a • n i` has the coordinates of the column `i` of `Q`. -/
  tau_pow_smul_n (i : Fin (finrank ℤ_[p] L.Carrier)) : tau ^ L.jumpBound • n i = latticeVec L (Qᵀ i)

namespace Frame

/-- The combination `F.comb m t = ∑ i, t i • φ ^ m • F.n i`. -/
noncomputable def comb (F : Frame L) (m : ℕ) :
    (Fin (finrank ℤ_[p] L.Carrier) → Ainf) →ₗ[Ainf] L.Ambient :=
  Fintype.linearCombination Ainf ((fun x : L.Ambient ↦ φ • x)^[m] ∘ F.n)

/-- `(φ ^ m τ ^ a) • F.comb m t`, with `a = L.jumpBound`, is the vector of `L.ainfLattice` with
coordinates `φ ^ m Q * t`. -/
lemma smul_comb_eq_latticeVec (F : Frame L) (m : ℕ)
    (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    (φ ^ m • tau ^ L.jumpBound) • F.comb m t =
      latticeVec L (F.Q.map (fun r : Ainf ↦ φ ^ m • r) *ᵥ t) := by
  -- `φ ^ m` fixes the vectors `1 ⊗ e j`, so it acts on `latticeVec L v` through the coordinates.
  have h_phi_col (j : Fin (finrank ℤ_[p] L.Carrier)) : φ ^ m • latticeVec L (F.Qᵀ j) =
      latticeVec L ((F.Q.map fun r : Ainf ↦ φ ^ m • r)ᵀ j) := by
    simp [latticeVec, smul_sum, Fintype.linearCombination_apply, frobGroup_smul_smul,
      MonoidHom.map_one]
  simp [comb, smul_sum, smul_comm _ (t _), ← frobGroup_smul_smul, F.tau_pow_smul_n, ↓mulVec_eq_sum,
    -smul_pow', h_phi_col, Fintype.linearCombination_apply]

/-- `τ ^ a • ∑ i, t i • F.n i`, with `a = L.jumpBound`, is the vector of `L.ainfLattice` with
coordinates `Q * t`. -/
lemma tau_pow_smul_sum_eq_latticeVec (F : Frame L)
    (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    tau ^ L.jumpBound • ∑ i : Fin (finrank ℤ_[p] L.Carrier), t i • F.n i =
      latticeVec L (F.Q *ᵥ t) := by
  simpa [comb, Fintype.linearCombination_apply] using F.smul_comb_eq_latticeVec 0 t

/-- A form `μ` lies in `L.forms` if and only if, for any `m`, its coordinates
`basisValues μ ᵥ* φ ^ m M` in the frame are fixed by every `g ∈ Γ'`. The reason is that the
columns of `M` are invariant. -/
lemma mem_forms_iff (F : Frame L) (m : ℕ) {μ : L.Functional} :
    μ ∈ L.forms ↔ ∀ (g : k.subgroup) (ν : Fin (finrank ℤ_[p] L.Carrier)),
      (basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν =
        (toGp g.val • basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν := by
  refine forall_comm.trans (forall_congr' fun g ↦ ?_)
  refine (equivariant_iff_basisValues (F.M.isUnit.map (frobPowToBdR m).mapMatrix) ?_).trans
    funext_iff
  -- The invariance of the columns of `M`, mapped by `frobPowToBdR m`, which commutes with `g`.
  have h_cols : (repMatrix L.ρ (finBasis ℤ_[p] L.Carrier) g.val).map (algebraMap ℤ_[p] Bmax) *
      F.M.val.map (fun x : Bmax ↦ toGp g.val • x) = F.M.val :=
    F.isPeriodMatrixOf.hasInvariantColumns g
  have h_mapped := congrArg (frobPowToBdR m).mapMatrix h_cols
  -- `using!`: the two actions of `g` on `BdR` agree only by unfolding their definitions.
  simpa [frobPowToBdR, smul_smul, ↓map_mul, @MulAction.compHom_smul_def _ _ Bmax, Function.comp_def,
    ← IsScalarTower.algebraMap_apply] using! h_mapped

/-- For a form `μ ∈ L.forms`, each coordinate `(basisValues μ ᵥ* φ ^ m M) ν` lies in `hodgeFil 0`
and in the field `valueField 0`, being fixed by `Γ'`. -/
lemma coord_mem_hodgeFil_zero_and_mem_valueField (F : Frame L) (m : ℕ) {μ : L.Functional}
    (hμ : μ ∈ L.forms) (ν : Fin (finrank ℤ_[p] L.Carrier)) :
    (basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν ∈ hodgeFil 0 ∧
      (basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν ∈ valueField 0 :=
  mem_hodgeFil_zero_and_mem_valueField_zero_of_fixed fun g ↦ (F.mem_forms_iff m).mp hμ g ν

/-- The values of a form on `F.comb m t` in terms of the frame: with `a = L.jumpBound`,
`φ ^ m E ^ a • μ (F.comb m t)` is the product of the coordinates `basisValues μ ᵥ* φ ^ m M` with
`φ ^ m Z * t`. -/
lemma frobE_pow_smul_apply_comb (F : Frame L) (μ : L.Functional) (m : ℕ)
    (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    (k.frobE m).val ^ L.jumpBound • μ (F.comb m t) =
      basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M ⬝ᵥ
        (↑) ∘ (F.Z.map frobEnd^[m] *ᵥ ainfToBPlus ∘ t) := by
  -- Compare `smul_comb_eq_latticeVec` with `(E * τ) ^ a • M * Z = U * Z = E ^ (a + a) • Q`, and
  -- cancel the unit `φ ^ m ((E * τ) ^ a)`.
  set a : ℕ := L.jumpBound with ha
  have h_cmp : (k.frobE m).val ^ (a + a) • μ ((φ ^ m • tau ^ a) • F.comb m t) -
        basisValues μ ⬝ᵥ (frobPowToBdR m).mapMatrix ((F.U * F.Z).map (↑)) *ᵥ t • 1 =
      (k.frobE m).val ^ (a + a) • μ (latticeVec L (F.Q.map (fun r : Ainf ↦ φ ^ m • r) *ᵥ t)) -
        basisValues μ ⬝ᵥ (frobPowToBdR m).mapMatrix
          ((k.E.val ^ (a + a) • F.Q.map ainfToBPlus).map (↑)) *ᵥ t • 1 := by
    rw [F.smul_comb_eq_latticeVec, F.U_mul_Z]
  rw [Matrix.map_mul, F.isPeriodMatrixOf.map_eq_smul, ← ha, map_mul, ← mulVec_mulVec,
    dotProduct_mulVec] at h_cmp
  apply (((isUnit_smul_of_dvd_mu 1 ⟨_, F.isPeriodMatrixOf.E_mul_tau_mul.symm⟩).pow a).map
    (frobPowToBdR m)).mul_left_cancel
  -- The normalisation unfolds the maps and the coordinates; `ring_nf` then closes the goal.
  linear_combination (norm := (
    simp [latticeVec, frobPowToBdR, smul_def', ↓map_apply, val_frobE, phi_pow_smul, mul_sum,
      ↓RingHom.mapMatrix_apply, FrobGal.smul_def, sum_mul, mul_comm (μ _),
      ← IsScalarTower.algebraMap_apply, Fintype.linearCombination_apply, mulVec, dotProduct,
      basisValues, vecMul, sub_eq_zero]
    ring_nf)) h_cmp

/-- The case `t = Pi.single i 1` of `frobE_pow_smul_apply_comb`: the value of a form on
`φ ^ m • F.n i`. -/
lemma frobE_pow_mul_apply_smul_n (F : Frame L) (μ : L.Functional) (m : ℕ)
    (i : Fin (finrank ℤ_[p] L.Carrier)) :
    algebraMap Ainf BdR (k.frobE m).val ^ L.jumpBound * μ (φ ^ m • F.n i) =
      ∑ ν : Fin (finrank ℤ_[p] L.Carrier), (basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν *
        algebraMap BPlus BdR (frobEnd^[m] (F.Z ν i)) := by
  simpa [comb, smul_def', dotProduct, Pi.single_apply, mulVec] using
    F.frobE_pow_smul_apply_comb μ m (Pi.single i 1)

/-- The frame vectors `F.n i` lie in `L.kisinAinf`. -/
lemma n_mem_kisinAinf (F : Frame L) (i : Fin (finrank ℤ_[p] L.Carrier)) :
    F.n i ∈ L.kisinAinf := by
  have h_lat : tau ^ L.jumpBound • F.n i ∈ L.ainfLattice := by
    simp [F.tau_pow_smul_n, ainfLattice_eq_range_latticeVec]
  refine ⟨⟨tau ^ L.jumpBound, ⟨L.jumpBound, rfl⟩, h_lat⟩, fun m μ hμ ↦ ?_⟩
  -- The factor `frobE (m + 1) ^ a` is prime to `E`, so it does not affect the filtration.
  refine (mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_frobE_of_ne m.succ_pos.ne)
    L.jumpBound).1 ?_
  have h_sum : ∑ ν, (basisValues μ ᵥ* (frobPowToBdR (m + 1)).mapMatrix F.M) ν *
      algebraMap BPlus BdR (frobEnd^[m + 1] (F.Z ν i)) ∈ hodgeFil (0 + 0) :=
    sum_mem fun ν _ ↦ mul_mem_hodgeFil
      (F.coord_mem_hodgeFil_zero_and_mem_valueField (m + 1) hμ ν).left algebraMap_mem_hodgeFil_zero
  simpa [F.frobE_pow_mul_apply_smul_n, phiInvToBdR] using h_sum

/-- Each vector `φ ^ l • F.n i` lies in `L.valueFieldPoints (L.frobKisinAinf l)`: all forms in
`L.forms` take values in the field `valueField 0` on it. -/
lemma phi_pow_smul_n_mem_valueFieldPoints (F : Frame L) (l : ℕ)
    (i : Fin (finrank ℤ_[p] L.Carrier)) :
    φ ^ l • F.n i ∈ L.valueFieldPoints (L.frobKisinAinf l) := by
  refine ⟨by simp [frobKisinAinf, F.n_mem_kisinAinf], fun μ hμ ↦ ?_⟩
  -- All terms of `frobE_pow_mul_apply_smul_n` lie in the field `valueField 0`.
  have h_frob : MapsTo frobEnd (k.bicommutant : Set BPlus) k.bicommutant :=
    fun y hy ↦ k.frobEnd_mem_bicommutant hy
  have hZ_mem (ν : Fin (finrank ℤ_[p] L.Carrier)) :
      algebraMap BPlus BdR (frobEnd^[l] (F.Z ν i)) ∈ valueField 0 := by
    have h_iter : frobEnd^[l] (F.Z ν i) ∈ k.bicommutant := h_frob.iterate l (F.Z_mem ν i)
    -- `valueField 0` contains the image of `k.bicommutant`: its generators include `b * 1`.
    exact Subfield.subset_closure (.inr ⟨(⟨_, h_iter⟩, 1), by simp [RingHom.map_one]⟩)
  have h_mem : algebraMap Ainf BdR (k.frobE l).val ^ L.jumpBound * μ (φ ^ l • F.n i) ∈
      valueField 0 := by
    rw [F.frobE_pow_mul_apply_smul_n]
    exact sum_mem fun ν _ ↦
      mul_mem (F.coord_mem_hodgeFil_zero_and_mem_valueField l hμ ν).right (hZ_mem ν)
  simpa [phiInvToBdR] using div_mem h_mem (phiInvToBdR_mem_valueField (k.frobE l ^ L.jumpBound))

/-- Crystalline forms detect the coefficients of `F.comb m t`, up to the factor
`φ ^ m E ^ (a + a)` with `a = L.jumpBound`. Let `W` be a `BPlus`-submodule of `BdR`. If
`μ (F.comb m t) ∈ W` for every crystalline form `μ`, then `φ ^ m E ^ (a + a) * t i` maps into `W`
for every `i`. -/
lemma phiInvToBdR_frobE_pow_mul_mem_of_forall_crysForms (F : Frame L) (m : ℕ)
    (W : Submodule BPlus BdR) (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf)
    (hW : ∀ μ ∈ L.crysForms, μ (F.comb m t) ∈ W) (i : Fin (finrank ℤ_[p] L.Carrier)) :
    phiInvToBdR 0 (k.frobE m ^ (L.jumpBound + L.jumpBound) * t i) ∈ W := by
  -- Test with the forms `σ ν` given by the rows of `φ ^ m M⁻¹`; their coordinates are the unit
  -- vectors. Then combine the values with row `i` of `φ ^ m Y` and use `Y * Z = E ^ (a + a)`.
  have h_ext (ν : Fin (finrank ℤ_[p] L.Carrier)) : ∃ σ : L.Functional,
      ∀ s : Rep.of (overZp L.ρ), σ (DiagTensor.mk 1 s) =
        ((algHom ℤ_[p] Bmax BdR).toLinearMap ∘ₗ
          (finBasis ℤ_[p] L.Carrier).constr ℕ (frobEnd^[m] ∘ F.M.inv ν)) s :=
    exists_functional_extend _
  choose σ hσ using h_ext
  have h_unit (ν : Fin (finrank ℤ_[p] L.Carrier)) :
      basisValues (σ ν) ᵥ* (frobPowToBdR m).mapMatrix F.M = (1 : Matrix _ _ BdR) ν := by
    funext l
    have h_inv_entry := congrArg (fun X ↦ frobPowToBdR m (X ν l)) F.M.inv_val
    -- `using!`: `algHom ℤ_[p] Bmax BdR` and `algebraMap Bmax BdR` agree only by definition.
    simpa [frobPowToBdR, FrobGal.smul_def, hσ, Matrix.mul_apply, vecMul, dotProduct, basisValues,
      Matrix.one_apply] using! h_inv_entry
  have hσ_forms (ν : Fin (finrank ℤ_[p] L.Carrier)) : σ ν ∈ L.forms := by
    simp [F.mem_forms_iff m, ↓h_unit, Matrix.one_apply]
  have hσ_mem (ν : Fin (finrank ℤ_[p] L.Carrier)) : σ ν ∈ L.crysForms :=
    ⟨hσ_forms ν, _, hσ ν⟩
  have h_sum : ∑ ν, F.Y.map frobEnd^[m] i ν • (k.frobE m).val ^ L.jumpBound • σ ν (F.comb m t) ∈
      W :=
    sum_smul_mem W (F.Y.map frobEnd^[m] i) fun ν _ ↦
      W.smul_of_tower_mem ((k.frobE m).val ^ L.jumpBound) (hW (σ ν) (hσ_mem ν))
  suffices h_eq : phiInvToBdR 0 (k.frobE m ^ (L.jumpBound + L.jumpBound) * t i) =
      ∑ ν, F.Y.map frobEnd^[m] i ν • (k.frobE m).val ^ L.jumpBound • σ ν (F.comb m t) by
    rw [h_eq]
    exact h_sum
  simpa [↓F.frobE_pow_smul_apply_comb, ↓h_unit, ↓map_mul, ← mulVec_mulVec, val_frobE,
    algebraMap_eq_diagonal, phi_pow_smul, ↓mulVec.eq_1 (F.Y.map _), smul_def', phiInvToBdR,
    dotProduct, Matrix.one_apply, ← IsScalarTower.algebraMap_apply] using
    congr(algebraMap _ BdR (((frobEnd ^ m).mapMatrix $F.Y_mul_Z.symm *ᵥ ainfToBPlus ∘ t) i))

/-- If `w` divides every coefficient `t i`, then `F.comb 0 t` is `w` times a combination of the
`F.n i`. -/
lemma exists_smul_comb_eq_of_dvd (F : Frame L) (w : Ainf)
    (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) (hw : ∀ i : Fin (finrank ℤ_[p] L.Carrier), w ∣ t i) :
    ∃ u : Fin (finrank ℤ_[p] L.Carrier) → Ainf, w • F.comb 0 u = F.comb 0 t := by
  obtain ⟨u, rfl⟩ : (fun _ : Fin (finrank ℤ_[p] L.Carrier) ↦ w) ∣ t := pi_dvd_iff.mpr hw
  exact ⟨u, (map_smul (F.comb 0) w u).symm⟩

/-- Applying `φ ^ m` to `F.comb 0 t` gives the combination of the `φ ^ m • F.n i` with the
coefficients `φ ^ m • t i`. -/
lemma comb_phi_pow_smul (F : Frame L) (m : ℕ) (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    F.comb m (fun i : Fin (finrank ℤ_[p] L.Carrier) ↦ φ ^ m • t i) = φ ^ m • F.comb 0 t := by
  simp [comb, smul_iterate, smul_sum, Fintype.linearCombination_apply, frobGroup_smul_smul]

/-- The test for `τ`: if every crystalline form sends `φ ^ (m + 1) • F.comb 0 t` into `hodgeFil 1`,
for every `m`, then `τ` divides every coefficient `t i`. -/
lemma tau_dvd_of_forall_crysForms (F : Frame L) (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf)
    (ht : ∀ m : ℕ, ∀ μ ∈ L.crysForms, μ (φ ^ (m + 1) • F.comb 0 t) ∈ hodgeFil 1)
    (i : Fin (finrank ℤ_[p] L.Carrier)) : tau ∣ t i := by
  -- By `tau_dvd_of_theta_frobEnd` it suffices that `E` divides every `φ ^ (m + 1) (t i)`. The
  -- factor `frobE (m + 1) ^ (a + a)` that the coefficient test leaves is prime to `E`.
  refine tau_dvd_of_theta_frobEnd fun m ↦ ?_
  have h_forms : ∀ μ ∈ L.crysForms, μ (F.comb (m + 1) fun j ↦ φ ^ (m + 1) • t j) ∈
      (hodgeFil 1).restrictScalars BPlus := by
    simpa [F.comb_phi_pow_smul] using ht m
  have h_fil : phiInvToBdR 0 (k.frobE (m + 1) ^ (L.jumpBound + L.jumpBound) * φ ^ (m + 1) • t i) ∈
      hodgeFil 1 :=
    F.phiInvToBdR_frobE_pow_mul_mem_of_forall_crysForms (m + 1) _ _ h_forms i
  have h_dvd : (k.frobE 0 : Ainf) ∣
      k.frobE (m + 1) ^ (L.jumpBound + L.jumpBound) * φ ^ (m + 1) • t i :=
    phiInvToBdR_mem_hodgeFil_one_iff.mp h_fil
  -- At index `0`, `thetaPhiInv` is `θ`; and `θ` does not kill `frobE (m + 1)`.
  have h_theta (r : Ainf) : thetaPhiInv 0 r = theta r := by simp [thetaPhiInv]
  have h_E_ne : theta (k.frobE (m + 1)).val ≠ 0 := by
    rw [← h_theta, Ne, ← frobE_dvd_iff]
    exact not_frobE_dvd_frobE_of_ne m.succ_pos.ne
  simpa [frobE_dvd_iff, phi_pow_smul, h_theta, h_E_ne] using h_dvd

/-- The vectors `F.n i` are linearly independent over `Ainf`: crystalline forms detect the
coefficients. -/
lemma linearIndependent_n (F : Frame L) : LinearIndependent Ainf F.n := by
  refine Fintype.linearIndependent_iff.mpr fun t ht i ↦ ?_
  have h_kill : ∀ μ ∈ L.crysForms, μ (F.comb 0 t) ∈ (⊥ : Submodule BPlus BdR) := by
    simp [comb, ht, Fintype.linearCombination_apply]
  simpa using F.phiInvToBdR_frobE_pow_mul_mem_of_forall_crysForms 0 ⊥ t h_kill i

lemma comb_zero_apply (F : Frame L) (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    F.comb 0 t = ∑ i : Fin (finrank ℤ_[p] L.Carrier), t i • F.n i := by
  simp [comb, Fintype.linearCombination_apply]

end Frame

/-- The properties of `L.kisinAinf` and of the Kisin module `L.kisinModule` given by the frame
theorem, with `a = L.jumpBound`, `S = k.S` the ring of the Kummer chart and `E = k.E`. -/
structure FrameProperties (L : JumpLattice O) : Prop where
  /-- (a) An `S`-linear map `f : Ainf → S` carries a relation `∑ i, c i • v i = 0` among vectors of
  `L.valueFieldPoints L.fracSpan` to the relation `∑ i, f (c i) • v i = 0`. -/
  sum_map_smul_eq_zero :
    ∀ (f : Ainf →ₗ[k.S] k.S) {ι : Type} [Fintype ι] (v : ι → L.Ambient) (c : ι → Ainf),
      (∀ i : ι, v i ∈ L.valueFieldPoints L.fracSpan) →
        ∑ i : ι, c i • v i = 0 → ∑ i : ι, f (c i) • v i = 0
  /-- (b) If `3 e ≤ p ^ l` and `e A ≤ p ^ l δ`, then `p ^ (4 δ)` times a vector of
  `L.valueFieldPoints (L.frobKisinAinf l)` lies in the `S`-span of the vectors `y` of that module
  with `g • μ y - μ y ∈ hodgeFil A` for every `μ ∈ L.forms` and every `g ∈ Γ'`. -/
  pow_smul_mem_span_of_mem_valueFieldPoints :
    ∀ l A δ : ℕ, 3 * k.e ≤ p ^ l → k.e * A ≤ p ^ l * δ →
      ∀ x ∈ L.valueFieldPoints (L.frobKisinAinf l),
        p ^ (4 * δ) • x ∈ span k.S
          {y ∈ L.valueFieldPoints (L.frobKisinAinf l) |
            ∀ μ ∈ L.forms, ∀ g : k.subgroup, toGp g.val • μ y - μ y ∈ hodgeFil A}
  /-- (c) `L.kisinAinf` is the `Ainf`-span of the Kisin module. -/
  kisinAinf_eq_span_kisinModule : L.kisinAinf = span Ainf (L.kisinModule : Set L.Ambient)
  /-- (d) For a crystalline form `μ` and `y` in the Kisin module, `E ^ a • μ y` is the image of an
  element of `k.bicommutant`. -/
  exists_mem_bicommutant_pow_smul_eq :
    ∀ μ ∈ L.crysForms, ∀ y ∈ L.kisinModule,
      ∃ s ∈ k.bicommutant, k.E.val ^ L.jumpBound • μ y = algebraMap BPlus BdR s
  /-- (e) Let `d ∈ Ainf` divide `r` whenever it divides `E ^ m r` in `BPlus`. Then `x ∈ L.kisinAinf`
  lies in `d • L.kisinAinf` once, for one `n`, `E ^ n • μ x ∈ BPlus ∙ d` for every crystalline form
  `μ`. -/
  mem_smul_kisinAinf_of_forall_crysForms :
    ∀ d : Ainf, (∀ {m : ℕ} {r : Ainf}, ainfToBPlus d ∣ ainfToBPlus (k.E.val ^ m * r) → d ∣ r) →
      ∀ x ∈ L.kisinAinf, ∀ n : ℕ,
        (∀ μ ∈ L.crysForms, k.E.val ^ n • μ x ∈ BPlus ∙ algebraMap Ainf BdR d) →
          x ∈ d • L.kisinAinf
  /-- (f) `τ ^ a` carries `L.kisinAinf` into `L.ainfLattice`. -/
  tau_pow_smul_mem_ainfLattice : ∀ x ∈ L.kisinAinf, tau ^ L.jumpBound • x ∈ L.ainfLattice
  /-- (g) `τ ^ a` carries `L.ainfLattice` into `L.kisinAinf`. -/
  tau_pow_smul_mem_kisinAinf : ∀ x ∈ L.ainfLattice, tau ^ L.jumpBound • x ∈ L.kisinAinf
  /-- (h) `E ^ a • φ`, with `E` the unit `k.frobEUnit 0` of `W(C♭)`, maps the Kisin module into
  itself. -/
  frobEUnit_pow_smul_phi_smul_mem_kisinModule :
    ∀ x ∈ L.kisinModule, k.frobEUnit 0 ^ L.jumpBound • φ • x ∈ L.kisinModule
  /-- (i) Some vectors `v i`, one for each index of a basis of `L`, span the Kisin module over `S`,
  span `L.kisinAinf` over `Ainf`, and are linearly independent over `Ainf`. -/
  exists_span_eq_kisinModule_linearIndependent :
    ∃ v : Fin (finrank ℤ_[p] L.Carrier) → L.Ambient,
      span k.S (Set.range v) = L.kisinModule ∧
      span Ainf (Set.range v) = L.kisinAinf ∧
      LinearIndependent Ainf v

end New.Lift.KummerChart.JumpLattice

end FrameTheorem

/-! ## Galois elements normalising a subgroup -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.BallModel
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instGermClassAnalyticAtComplex _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Period signatures, analytic families of theta tori and the ball chart of moduli points

Φ v denotes the embedding E → ℂ that the CM type chooses at the infinite place v, and v₀ is the base
infinite place fixed by `New.CMBase`. Theta tori that vary analytically with a parameter b in a
domain of ℂⁿ⁻¹, all uniformised by one fixed space V, form analytic families. Near each b₀, their
theta coordinates become analytic after a common factor c(b) ≠ 0. For a fixed frame, the positive
lines form a ball, and the moduli points with this frame are the points of a single analytic family
over that ball.

## Main definitions and results

* `New.ThetaTori.PeriodMap.isSignedFrameFor`: the sign condition on the matrix of a polarised period
  map.
* `New.Variety.AnalyticFamily`: a family of theta tori, with periods Q_b analytic in b and with
  B(Q_b ·, ·) independent of b.
* `New.Variety.AnalyticFamily.exists_analytic_thetaCoord`: near b₀, after a common factor c(b) ≠ 0,
  the theta coordinates are analytic in (b, z).
* `New.Variety.positiveBall`, `New.Variety.exists_ball_chart`: the positive lines, in coordinates
  ℂ × ℂ^(n−1); the set is star-convex, hence connected.
* `New.Variety.ballPeriod`: an explicit period map (E ⊗ ℝ)ⁿ → `New.Variety.BallFibre`, affine in the
  point.
* `New.Variety.exists_analyticFamily_positiveBall`: the ball carries an analytic family
  `New.Variety.AnalyticFamily` with these periods and the reflections `New.Variety.formReflection`.
* `New.Variety.IsBallFamily`, `New.Variety.exists_isBallFamily`: the points with the frame of a
  given point o are the points `New.Variety.AnalyticFamily.ballPoint` of one analytic family. An
  isomorphism z in GL_n(E) from a translate o·(g, α) to o acts on the parameters near 0 by a linear
  map K, and its local term, a complex polynomial p (`New.Variety.localTerm`), satisfies
  p(t) = p(0)·det(1 − tK) for all t in ℂ.

Notions from other files:
* `New.Variety.IsSignedFrameFor` g ℓ β: the adelic matrix `g` is a frame for the matrix `β` over E,
  the matrix `β.map (Φ w)` is positive definite for every infinite place `w ≠ v₀`, and
  `β.map (Φ v₀) * ℓ` is positive definite.
* `New.Variety.IsPeriodMap` ℓ Q: Q carries iℓ at v₀ and i at the other places to multiplication by
  i.
* `New.Variety.BallBase`: The complex vector space ℂ^(n−1), which contains the parameter domains of
  the families of periods.
* `New.Variety.RealVectors`: The space (E ⊗ ℝ)ⁿ, written as n-tuples of elements of the product of
  copies of ℂ over the infinite places of E.
* `New.Variety.BallFibre`: The complex space (ℂ × ℂ^(n−1)) × ∏_{v ≠ v₀} ℂⁿ, the common target of the
  period maps of a family.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## The signature of the hermitian matrix of a polarised period map

The matrix `β` over `E` of a polarised period map (`New.ThetaTori.PeriodMap`) for the frame `g` and
the complex matrix `ℓ` satisfies the sign condition `New.Variety.IsSignedFrameFor g ℓ`.
-/

/-!
## Analytic families of theta tori and analytic theta coordinates

A theta torus (`New.ThetaTori.ThetaTorus`) has a period map Q onto V, a form B and lattices
`New.ThetaTori.PeriodMap.latticeOver` S. Its theta functions for the lattice over S = `D.lagrangian`
are the multiples of one function, chosen for each b with no regularity in b, and
`New.ThetaTori.PeriodMap.thetaCoord` lists its normalised translates by t ∈ T. The factor c(b)
replaces the chosen function by a Poincaré series (`New.IsAppellHumbert.poincareSeries`), which does
depend analytically on b.
-/

/-!
## The ball chart of moduli points with a given frame

A point `New.Variety.ModuliPoint` is a triple (x, ℓ, P): an adelic frame x, a line in ℂⁿ, recorded
as the reflection ℓ that fixes it, and vectors P_i in (E ⊗ ℝ)ⁿ. For fixed x the frame determines a
form β, and the lines that occur are those positive for H = Φ_{v₀}(β); they form a ball in ℂ^(n−1).
-/

section BallModel

open _root_.Topology _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Polynomial _root_.Polynomial _root_.ComplexOrder _root_.Complex _root_.LinearMap _root_.Real _root_.Fintype _root_.GRHReadable.Finset _root_.Finset

namespace New.Variety

variable {E : Type} {n : Type} [Field E] [Ψ : CMBase E] [Fintype.{0} n]
  {D : PEL E} (e : (n → ℂ) ≃L[ℂ] ℂ × BallBase n) {H : Matrix n n ℂ}

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- The Hecke translate of an analytic family by a similitude γ: it has the frame gγ, the same
domain, reflections and period maps, and the matrix β and each form B are multiplied by the positive
rational c with γᴴ(c·1)γ a unit of Ẑ, that is, by the inverse of the rational similitude factor of
γ. -/
def AnalyticFamily.heckeTranslate (f : AnalyticFamily D) (γ : GUPlus E D.Index) :
    AnalyticFamily D := by
  -- `c > 0` is the inverse of the rational multiplier of the similitude `γ`: `γᴴ (c • 1) γ` is a
  -- unit of `Ẑ`
  have h_similitude : ∃ c : ℚ, 0 < c ∧ IsFrameFor ((c : E) • 1) γ.val :=
    (mem_GUPlus_iff.1 γ.prop).left
  choose c hc hγ using h_similitude
  exact
    { domain := f.domain
      isConnected := f.isConnected
      frame := f.frame * γ
      reflection := f.reflection
      torus b :=
        let x : ThetaTori.ThetaTorus D f.frame (f.reflection b) (BallFibre E D.Index) :=
          f.torus b
        { formMatrix := (c : E) • x.formMatrix
          realEquiv := x.realEquiv
          automorphyForm := c • x.automorphyForm
          isFrameFor := x.isFrameFor.mul_iff.2 hγ
          isPeriodMap := x.isPeriodMap
          re_symm := by simp [x.re_symm]
          riemannForm_eq := by
            simp [map_rat_smul, x.riemannForm_eq, Rat.smul_def, mul_left_comm, polarisationForm,
              PEL.xi_im_pos_and_re_eq_zero, mul_sum, map_smul', smul_mulVec]
          isPosRiemann := isPosRiemann_of_re_pos (by simpa [hc, Prod.ext_iff] using f.re_pos b)
          reflection := x.reflection
          adjoint := by simpa [hc.ne', ThetaTori.PeriodMap.intAction] using x.adjoint
          exists_std_equiv := x.exists_std_equiv }
      analyticAt := f.analyticAt
      eq_zero_of_linear := f.eq_zero_of_linear
      form_const := by simp [f.form_const 0]
      re_pos := by simpa [hc, Prod.ext_iff] using f.re_pos }

end New.Variety

end BallModel

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Uniformisation.TorusModel
attribute [-instance] _root_.GRHReadable.New.CMLattice.isAppellHumbert_multiplier _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.AddChar end GRHReadable.AddChar
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Objects modelled on complex tori and their homomorphisms as rational matrices

This file models the objects of a PEL family `X` (`New.ThetaFamily`) over a valuation ring with
fraction field ℂ on complex tori `V` modulo a lattice given by a polarised period map. It then
describes homomorphisms of modelled objects by matrices `z ∈ GL_n(E)`.

## Main definitions and results

* `New.ThetaObject.TorusModel`: `y.groupScheme` is uniformised by `V` modulo that lattice, with
  theta coordinates.
* `New.ThetaTori.PeriodMap.exists_uniformisation_of_isSeparatingFamily`: a dense map given by theta
  functions is a uniformisation.
* `New.ThetaObject.TorusModel.fullStructure`: a model trivialises all torsion, compatibly with the
  Weil pairing. `New.ThetaObject.TorusModel.exists_unit_on_roots_of_unity` supplies the unit of Ẑ
  through which a ring homomorphism `O → ℂ` acts on roots of unity.
* `New.ThetaObject.TorusModel.exists_isTranslationLift_of_dualLattice` (with its parts
  `New.ThetaObject.TorusModel.card_nsmul_mem_of_mem_dualLattice` and
  `New.ThetaObject.TorusModel.exists_isTranslationLift_of_mem_dualLattice`),
  `New.ThetaObject.TorusModel.multiplier_eq_canonicalMultiplier`: translations by the dual lattice
  lift to `y.lineBundle`, and the multiplier of the theta coordinates is the canonical one.
* `New.ThetaObject.TorusModel.exists_matrix_of_hom`: a linear `ψ` of multiplier `μ ≠ 0` comes from a
  `z`.
* `New.ThetaObject.TorusModel.exists_isIsogenyOfMatrix`,
  `New.ThetaObject.TorusModel.exists_isogeny`: a `z` with `z ℓ z⁻¹ = ℓ'` and `g'⁻¹ z g` an integral
  similitude of multiplier `μ` gives an isogeny (`New.ThetaObject.TorusModel.IsIsogenyOfMatrix`);
  objects with models have the same map from `𝓞 E`
  (`New.ThetaObject.TorusModel.baseHom_eq_baseHom`).

Notions from other files:
* `New.ThetaTori.PeriodMap`: the linear part of a model: a real isomorphism Q from (E ⊗ ℝ)ⁿ onto V,
  a form β with frame g, and a form B on V whose Riemann form pulls back to
  `New.Variety.polarisationForm`.
* `New.Variety.frameCoords`: the map y ↦ g⁻¹y from Eⁿ to n-tuples of finite adeles.
* `New.Variety.realVecAction`: the action of a matrix A over E on (E ⊗ ℝ)ⁿ, through Φ_v(A) at the
  infinite place v.

## Relation to the literature

Known; see `Lib.Shimura.Uniformisation.AppellHumbert` and `Lib.Shimura.ThetaModuli.UniversalFamily`
for sources.
-/

/-!
## Theta uniformisation, Weil pairing and canonical multiplier

Complex tori as models of the objects of a PEL family `X` (`New.ThetaFamily`). An object `y` over a
valuation ring `O` with fraction field ℂ (`New.ValuativeArc`) is an `O`-point of the base of `X`. It
carries an abelian scheme `y.groupScheme`, a linear system `y.lineBundle` and level points
`y.levelPoints`. A polarised period map (`New.ThetaTori.PeriodMap`) is an isomorphism
`Q : (E ⊗ ℝ)ⁿ ≃ V` with a form `B`. Its lattice consists of the `Q (toRealVectors z)` for `z ∈ Eⁿ`
with `g⁻¹ z` integral.
-/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Complex _root_.LinearMap _root_.Submodule _root_.NumberField _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.Variety _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.AlgebraicGeometry _root_.GRHReadable.Polynomial _root_.Polynomial _root_.AlgebraicGeometry.Polynomial _root_.GRHReadable.AddChar _root_.AddChar _root_.IsIntegrallyClosed

variable {E : Type} [Field E] [CMBase E]
  {D : PEL E} {Z : Scheme} {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
  {O : Type} [CommRing O] [ValuativeArc O] (y : ThetaObject X (Spec ⟨O⟩))
  {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {V : Type} [FinComplexSpace V]
  (Y : PeriodMap D g ℓ V)

/-- Let `A` be an abelian scheme over `ℂ` embedded in projective space by `N`, and let
`e : V → A(ℂ)` be additive with image dense in the reduced scheme `A`, killing `Y.periodLattice`,
along which `N` has theta coordinates `Y.thetaCoord` of type `(Y.automorphyForm, Y.multiplier)`. Let
`u` be a uniformisation of `A` by `W` along which `N` has theta coordinates of type `(B', χ')`, and
let `F : V → W` be complex linear with `u.expMap ∘ F = e`, pulling the Riemann form of `B'` back to
that of `Y.automorphyForm`. If a line bundle `M` has theta coordinates of type `(B', χ)` along `u`
and `χ ∘ F = Y.multiplier` on `Y.periodLattice`, then `χ = χ'` on `u.lattice`. -/
lemma ThetaTori.PeriodMap.multiplier_eq_of_pullback {A : Over (Spec (CommRingCat.of ℂ))} {W : Type}
    {N M : LineBundle A.left D.dualTorsion} {χ χ' : W → ℂ} {θ θ' : W → D.dualTorsion → ℂ}
    [IsAbelianScheme A] [FinComplexSpace W] (hN : IsProjEmbedding N A.hom)
    {e : V →+ ComplexPoint A} (h_sep : IsSeparatingFamily (atGeneric e))
    (hY : HasThetaCoords Y.periodLattice (atGeneric e) N Y.automorphyForm Y.multiplier
      (flip Y.thetaCoord))
    (h_kill : ∀ l ∈ Y.periodLattice, e l = 0)
    {u : Uniformisation A W} {B' : LatticeForm u.lattice}
    (hu : HasThetaCoords u.lattice (atGeneric u.expMap) N B' χ' θ')
    {F : V →L[ℂ] W} (hF : ∀ z : V, u.expMap (F z) = e z)
    (h_riem : RealComplexForm.riemannForm (B'.pullForm F) = Y.automorphyForm.riemannForm)
    (hM : HasThetaCoords (ι := D.dualTorsion) u.lattice (atGeneric u.expMap) M B' χ θ)
    (hχ : ∀ l ∈ Y.periodLattice, χ (F l) = Y.multiplier l) (l : W) (hl : l ∈ u.lattice) :
    χ l = χ' l := by
  -- The coordinates of `M`, pulled back by `F` and normalised, are sections of `N`; together they
  -- form a section of `N ⊗ M⁻¹`, which is a theta function `G` of type `(0, χ' / χ)` along `u`.
  -- Such a `G` is constant on lines through `0` and `G 0 ≠ 0`; so `χ' / χ` is `1` on `u.lattice`.
  have h_lifts (z : V) : N.IsHomogeneousCoords (e z).left fun i : D.dualTorsion ↦
    Y.thetaCoord i z :=
    hY.hasFieldCoords z
  have h_pull {M : LineBundle A.left D.dualTorsion} {χ : W → ℂ} {θ : W → D.dualTorsion → ℂ}
      (hM : HasThetaCoords (ι := D.dualTorsion) u.lattice (atGeneric u.expMap) M B' χ θ) :
      HasThetaCoords Y.periodLattice (fun z : V ↦ (e z).left) M (B'.pullForm F) (χ ∘ F) (θ ∘ F) :=
    hM.pull F (f := 𝟙 _) (fun z ↦ congrArg CommaMorphism.left (hF z))
      fun l hl ↦ by rw [u.eq_zero_iff, hF, h_kill l hl]
  -- Evaluation along `e` sends sections of `N` to functions on `V`, and the coordinates to
  -- `Y.thetaCoord`.
  obtain ⟨ev, h_ev, h_ev_coord, -⟩ := exists_theta_evaluation hY
  -- The range of `ev` contains the translates of `Y.thetaCoord 0` by the dual lattice
  -- (`Y.thetaShift_thetaCoord`), so by irreducibility it contains every theta function of type
  -- `(Y.automorphyForm, Y.multiplier)`.
  have h_range : Y.automorphyForm.thetaSpace Y.multiplier ≤ ev.range := by
    refine Y.isAppellHumbert_periodLattice.thetaSpace_le_of_thetaShift_mem
      (Y.thetaCoord_mem_thetaSpace 0) (Y.thetaCoord_ne_zero 0) ev.range ?_
    rw [Y.dualLattice_periodLattice]
    rintro _ ⟨w, hw, rfl⟩
    change Y.automorphyForm.thetaShift (Y.periodPoint w) (Y.thetaCoord 0) ∈ ev.range
    rw [Y.thetaShift_thetaCoord (s := ⟨_, hw⟩) rfl 0]
    exact ev.range.smul_mem _ ⟨_, h_ev_coord _⟩
  -- The normalised pull-backs of the coordinates of `M` are such theta functions, so they come
  -- from sections `σ a` of `N`.
  let q (z : V) : ℂ := exp ((Y.automorphyForm z z - B'.pullForm F z z) / 2)
  have h_mem_range (a : D.dualTorsion) : (fun z : V ↦ q z * (θ ∘ F) z a) ∈ ev.range :=
    h_range <| (h_pull hM).isAppellHumbert.exp_mul_mem_thetaSpace Y.isAppellHumbert_periodLattice
      h_riem
      hχ ((h_pull hM).mem_thetaSpace a)
  choose σ hσ using h_mem_range
  have hσ_val (a i : D.dualTorsion) (z : V) (hz : Y.thetaCoord i z ≠ 0) :
      (σ a).val i (CommRingCat.of ℂ) (e z).left = q z * θ (F z) a / Y.thetaCoord i z :=
    (h_ev (σ a) _).mp (hσ a) i z hz
  -- By density of the points `e z`, the `σ a` transform in `a` by the cocycle of `M`; so they
  -- glue to a section of `N ⊗ M⁻¹`, given on `u` by a theta function `G` of type `(0, χ' / χ)`.
  have h_reg (p : D.dualTorsion × D.dualTorsion) :
    PointFn.IsRegularOn ((σ p.2).val p.1) ((N.mul M.inv).opens p) :=
    -- The components of a section are regular on their charts.
    ((σ p.2).prop.left.left p.1).mono inf_le_left
  have h_sec : (N.mul M.inv).IsSection fun p : D.dualTorsion × D.dualTorsion ↦ (σ p.2).val p.1 := by
    refine ⟨h_reg, fun p p' R x hp hp' ↦ h_sep.pointFn_ext ((h_reg p).mono (by order))
      (.mul (regular ..) (h_reg p')) ?_ R x (by simp_all)⟩
    -- At the points `e z` both sides are computed from `hσ_val` and the coordinates of `N`, `M`.
    simp +contextual [h_lifts .., hσ_val, (h_pull hM).hasFieldCoords .., field]
  obtain ⟨G, hG, hG_val⟩ := hu.exists_theta_of_isSection hM h_sec (hu.holomorphicAt hN)
    fun l hl z p ↦ by rw [u.atGeneric_add_of_mem l hl z]
  -- `G` has no zero on the image of `F`: where `Y.thetaCoord i z` and `θ (F z) a` are nonzero, the
  -- value of `σ a` is nonzero by `hσ_val` and a multiple of `G (F z)` by `hG_val`.
  have hG_ne (z : V) : G (F z) ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i : D.dualTorsion, Y.thetaCoord i z ≠ 0 := (h_lifts z).exists_ne_zero
    obtain ⟨a, ha⟩ : ∃ i : D.dualTorsion, (θ ∘ F) z i ≠ 0 :=
      ((h_pull hM).hasFieldCoords z).exists_ne_zero
    -- Both systems of coordinates are units exactly on the same chart `i`.
    have hi' : θ' (F z) i ≠ 0 := by
      obtain ⟨h_lands_iff, -⟩ := h_lifts z i
      obtain ⟨h_lands_iff', -⟩ := (h_pull hu).hasFieldCoords z i
      exact (h_lands_iff'.mp (h_lands_iff.mpr hi.isUnit)).ne_zero
    intro h_zero
    apply ha
    simpa [h_zero, hσ_val, hF, hi, q] using hG_val i a (F z) hi'
  -- The form `B' - B'` of `G` is zero, so `G` is constant on lines through `0`; its functional
  -- equation at `0` then forces the multiplier `χ' l / χ l` to be `1`.
  have hG_const : G l = G 0 := by
    simpa using
      (hu.isAppellHumbert.add hM.isAppellHumbert.neg).apply_smul_of_nonpos hG l (by simp) 1
  have hG_zero : G 0 ≠ 0 := by simpa using hG_ne 0
  obtain ⟨-, hG_shift⟩ : Differentiable ℂ G ∧ ∀ l ∈ u.lattice, ∀ z : W,
      G (z + l) = (χ' * χ⁻¹) l * Complex.exp ((B' + -B') l z + (B' + -B') l l / 2) * G z := hG
  simpa [hG_const, hG_zero, hM.isAppellHumbert.ne_zero hl, field, eq_comm] using hG_shift l hl 0

/-- Let `A` be an abelian scheme over `ℂ`, smooth of relative dimension `d`, embedded in projective
space by `N` whose class satisfies the parallelogram law. Let the homomorphism `e : V → A(ℂ)` have
dense image in `A` (with `A` reduced), kill `Y.periodLattice` and carry `Y.thetaCoord` as
homogeneous coordinates. Then there is a uniformisation `u` of `A` by `V` with (a) theta coordinates
`Y.thetaCoord` of type `(Y.automorphyForm, Y.multiplier)`, (b) map `e` and kernel `Y.periodLattice`;
and (c) `d = New.Variety.abelianDim E D.Index`, which is `|D.Index|` times the number of infinite
places of `E`. -/
lemma ThetaTori.PeriodMap.exists_uniformisation_of_isSeparatingFamily
    {A : Over (Spec (CommRingCat.of ℂ))}
    {N : LineBundle A.left D.dualTorsion} [IsAbelianScheme A] (d : ℕ)
    (h_smooth : SmoothOfRelativeDimension d A.hom) (hN : IsProjEmbedding N A.hom)
    (h_par : N.picClass.ParallelogramLaw)
    (e : V →+ ComplexPoint A) (h_sep : IsSeparatingFamily (atGeneric e))
    (h_lifts : ∀ z : V, N.IsHomogeneousCoords (e z).left fun i : D.dualTorsion ↦ Y.thetaCoord i z)
    (h_kill : ∀ l ∈ Y.periodLattice, e l = 0) :
    ∃ u : Uniformisation A V,
      HasThetaCoords u.lattice (atGeneric u.expMap) N Y.automorphyForm Y.multiplier
        (flip Y.thetaCoord) ∧
      u.expMap = e ∧
      u.lattice = Y.periodLattice ∧
      d = abelianDim E D.Index := by
  -- Take any uniformisation `u` of `A`, with theta coordinates of type `(B', χ')`, and the linear
  -- lift `F` of `e`. It pulls the Riemann form of `B'` back to that of `Y.automorphyForm`. The main
  -- step shows that a vector dual to `F Y.periodLattice` is dual to all of `u.lattice`; it follows
  -- that `F` is bijective and that `Y.periodLattice` is the kernel of `e = u.expMap ∘ F`, so `e` is
  -- itself a uniformisation.
  obtain ⟨u⟩ : Nonempty (Uniformisation A (Fin d → ℂ)) := hN.nonempty_uniformisation h_smooth
  have hY : HasThetaCoords Y.periodLattice (atGeneric e) N Y.automorphyForm Y.multiplier
    (flip Y.thetaCoord) :=
    .mk hN.isLinearSystem Y.isAppellHumbert_periodLattice Y.thetaCoord_mem_thetaSpace h_lifts
  obtain ⟨B', χ', θ', hu, h_pos⟩ := u.appell_humbert hN h_par
  obtain ⟨F, hF⟩ := u.universal e (hY.holomorphicAt hN 0)
  -- Along `e`, `N` now has two systems of theta coordinates; so their Riemann forms agree
  -- (`h_riem`), and so do their multipliers on `Y.periodLattice` (`hχ'`).
  have hF_mem : ∀ l ∈ Y.periodLattice, F l ∈ u.lattice := fun l hl ↦ by
    rw [u.eq_zero_iff, hF, h_kill l hl]
  have h_pull : HasThetaCoords Y.periodLattice (atGeneric e) N (B'.pullForm F) (χ' ∘ F) (θ' ∘ F) :=
    hu.pull F (f := 𝟙 _) (fun z ↦ congrArg CommaMorphism.left (hF z)) hF_mem
  -- `N ⊗ N⁻¹` has a frame, as the class of `N` is equal to itself.
  obtain ⟨w, h_frame⟩ := picClass_eq_iff.mp (rfl : N.picClass = N.picClass)
  obtain ⟨h_riem, hχ', -⟩ := h_pull.riemannForm_eq_of_isFrame hY h_frame (hY.holomorphicAt hN)
    fun l hl ↦ atGeneric_add_of_map_eq_zero e (h_kill l hl)
  -- Main step: the translate of `N` by `u.expMap b` has multiplier `χ' l * B'.riemannPhase l b`, so
  -- by `multiplier_eq_of_pullback` a vector dual to `F Y.periodLattice` is dual to `u.lattice`.
  have h_dual (b : Fin d → ℂ) (hb : ∀ l ∈ Y.periodLattice, B'.riemannPhase (F l) b = 1)
      (l : Fin d → ℂ) (hl : l ∈ u.lattice) : B'.riemannPhase l b = 1 := by
    simpa [hu.isAppellHumbert.ne_zero hl] using
      Y.multiplier_eq_of_pullback hN h_sep hY h_kill hu hF h_riem
        (hu.pull_translate (u.atGeneric_add b)) (by aesop) l hl
  -- `F` is bijective: with `T b = B'.riemannForm (F ·) b`, the map `T ∘ F` is bijective since the
  -- pulled-back form is nondegenerate, and `T` is injective: the real subspace `ker T` pairs
  -- integrally, hence trivially, with `u.lattice`, which spans, and `B'.riemannForm` is
  -- nondegenerate.
  let T : (Fin d → ℂ) →ₗ[ℝ] V →ₗ[ℝ] ℝ := (B'.riemannForm ∘ₗ F.toLinearMap.restrictScalars ℝ).flip
  have h_nondeg : (RealComplexForm.riemannForm (B'.pullForm F)).Nondegenerate := by
    simpa only [h_riem] using Y.isPosRiemann.nondegenerate (L := Y.periodLattice)
  have hTF : Function.Bijective (T ∘ F) := (BilinForm.toDual _ h_nondeg.flip).bijective
  have hT : Function.Injective T := by
    rw [← ker_eq_bot, eq_bot_iff, ← h_pos.nondegenerate.flip.ker_eq_bot]
    refine le_ker_iff_comp_subtype_eq_zero.mpr
      (flip_inj (ext_on (IsZLattice.span_top (L := u.lattice)) fun l hl ↦ ?_))
    refine eq_zero_of_forall_fourierChar_eq_one _ fun ⟨b, hb⟩ ↦ ?_
    have hb_dual : ∀ l ∈ Y.periodLattice, B'.riemannPhase (F l) b = 1 := by
      simp_all [T, LinearMap.ext_iff]
    exact h_dual b hb_dual l hl
  let F_equiv : V ≃ₗ[ℂ] (Fin d → ℂ) := .ofBijective F.toLinearMap (.of_comp_left hTF hT)
  have he : ⇑e = u.expMap ∘ F_equiv := (funext hF).symm
  -- If `e z = 0` then `F z ∈ u.lattice` pairs integrally with `F y` for `y` in the dual of
  -- `Y.periodLattice`; so `z` pairs integrally with that dual, and `z ∈ Y.periodLattice`.
  have h_ker (z : V) (hz : e z = 0) : z ∈ Y.periodLattice := by
    have hFz_mem : F z ∈ u.lattice := by rw [u.eq_zero_iff, hF, hz]
    refine Y.isPosRiemann.isDualFamily.mem_of_forall_eq_one z fun y ↦ ?_
    have h_dual_y : ∀ l ∈ Y.periodLattice, B'.riemannPhase (F l) (F y) = 1 := fun l hl ↦ by
      simpa [← h_riem, riemannForm_pullForm] using (Y.isPosRiemann.isDualFamily.periodic y).2 l hl 0
    rw [← h_riem]
    exact h_dual (F y) h_dual_y (F z) hFz_mem
  -- Immersivity and the universal property pass from `u.expMap` to `e` along the isomorphism `F`.
  have h_imm (z v : V) (hv : IsFirstOrderConst (atGeneric e) z v) : v = 0 := by
    obtain ⟨h_hol, h_only_zero⟩ := u.immersive (F z)
    rw [he] at hv
    have h_Fv : IsFirstOrderConst (atGeneric u.expMap) (F z) (F v) :=
      (isJet_comp_iff F.hasFDerivAt h_hol).mp hv
    exact F_equiv.ker.le (h_only_zero (F v) h_Fv)
  refine ⟨{ expMap := e
            lattice := Y.periodLattice
            surjective := by simpa only [he] using u.surjective.comp F_equiv.surjective
            eq_zero_iff := fun z ↦ ⟨h_kill z, h_ker z⟩
            immersive := fun z ↦ ⟨hY.holomorphicAt hN z, h_imm z⟩
            universal := fun γ hγ ↦ ?_ }, hY, rfl, rfl,
    by simp [← Y.isPeriodMap.finrank_eq_abelianDim, F_equiv.finrank_eq]⟩
  obtain ⟨F', hF'⟩ := u.universal γ hγ
  refine ⟨F_equiv.symm.toContinuousLinearEquiv ∘L F', fun w ↦ ?_⟩
  simp [he, hF']

end New

/-!
## Homomorphisms of modelled objects and rational matrices

Objects `x`, `x'` over a valuation ring `O` with fraction field `ℂ` are modelled on the tori of
`(g, ℓ)` and `(g', ℓ')`, with `g`, `g'` adelic frames and `ℓ`, `ℓ'` complex matrices.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.ThetaModuli.FamilyFromPoints
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantGVolume _root_.GRHReadable.New.instIsMulRightInvariantGfVolume _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.IsHermitianAction.map_divLattice_mem _root_.GRHReadable.New.ThetaTori.IsHermitianAction.multiplier _root_.GRHReadable.New.ThetaTori.IsHermitianAction.normShift _root_.GRHReadable.New.ThetaTori.action_isInvertible _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.AddObj end GRHReadable.New.AddObj
namespace GRHReadable.New.LineBundle end GRHReadable.New.LineBundle
namespace GRHReadable.New.PointFn end GRHReadable.New.PointFn
namespace GRHReadable.New.ThetaObject end GRHReadable.New.ThetaObject
namespace GRHReadable.New.ThetaTori end GRHReadable.New.ThetaTori
namespace GRHReadable.New.ThetaTori.PeriodMap end GRHReadable.New.ThetaTori.PeriodMap
namespace GRHReadable.New.ThetaTori.ThetaTorus end GRHReadable.New.ThetaTori.ThetaTorus
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.New.Variety.ThetaNull end GRHReadable.New.Variety.ThetaNull
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Linear systems and theta families from dense complex points carrying theta tori

This file builds objects from their values at a dense family of complex points. A linear system is a
line bundle whose transition functions are the ratios `s j / s i`, that is, a map to projective
space. `New.Variety.ThetaNull.exists_isLinearSystem` extends coordinates given at a dense family `ξ`
of complex points of a reduced scheme (`New.IsSeparatingFamily`) to a linear system. It needs a
linear system `M` with homogeneous coordinates `m a` at each `ξ a`. It also needs each of `w`, `m`
to be locally a regular function times sums of the other. The result has the Picard class of `M`.
The second part builds a family of theta-embedded abelian schemes `New.ThetaFamily D` over a base
`S` from complex points `η k` of `S` that carry theta tori `x k`. The scheme `A` is the closure of
the theta points. The group law, the action and all identities extend from these points by density,
using Riemann's relation for theta functions.

## Main definitions and results

* `New.exists_isAbelianScheme`: group and module axioms pass from dense families of vector spaces to
  `A`.
* `New.Variety.exists_maps_of_riemann_relation`: the extension step along Riemann's relation.
* `New.Variety.exists_add_and_intAction`: the addition and the action of `𝓞 E` extend to `A`.
* `New.Variety.exists_isThetaStructure`: the theta law on base changes to local rings.
* `New.Variety.exists_thetaFamily_of_points`: the family exists, modelled on `x i` at each `η i`.
  The remaining lemmas of the second part are steps of its proof.

Notions from other files:
* `New.LineBundle.IsHomogeneousCoords`: a vector `v` gives homogeneous coordinates of a point `t`
  for a line bundle: `v j` is a unit exactly when `t` lands in chart `j`, and there the transitions
  from chart `j` are the ratios `v k / v j`.
* `New.LineBundle.IsLinearSystem`: a line bundle whose transitions are regular on their charts,
  vanish off them, and are homogeneous coordinates of every point of the chart.
* `New.PointFn.IsRegularOn`: a function `f` is regular on an open `U`: at points `t : Spec A → X`
  that land in `U`, its value commutes with all ring maps `φ : A → B`.
* `New.Variety.AllSpecializeTo S Q`: every point of `S` specialises to the image of a point over an
  algebraically closed field with the property `Q`.
* `New.ThetaTori.ThetaTorus.IsRiemannTuple`: coefficient tuples for Riemann's relation.

## Relation to the literature

Known; see `Lib.Shimura.ThetaModuli.UniversalFamily` for sources.
-/

/-! ## Linear systems from coordinates at dense points -/

/-!
## Theta families from dense complex points carrying theta tori

Smoothness and the group axioms by density, the level coordinates of a theta torus, padding tuples,
and the extension of the group law and of the theta structure from the points `η i` to `A`.
-/

namespace New

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.NumberField _root_.GRHReadable.New.ThetaObject _root_.CategoryTheory.Obj _root_.GRHReadable.New.LineBundle _root_.GRHReadable.New.PointFn _root_.GRHReadable.New.AddObj _root_.GRHReadable.New.Variety _root_.GRHReadable.New.Variety.ThetaNull _root_.AlgebraicGeometry.Scheme _root_.GRHReadable.New.ThetaTori _root_.GRHReadable.New.ThetaTori.ThetaTorus _root_.GRHReadable.New.ThetaTori.PeriodMap _root_.CategoryTheory.Category _root_.CategoryTheory.Over _root_.AlgebraicGeometry.Spec _root_.AlgebraicGeometry.Scheme.Spec _root_.IsLocalRing

attribute [local instance low] Fintype.ofFinite

variable {V ι κ : Type} [FinComplexSpace V] {S : Scheme} [IsReduced S] [IsLocallyNoetherian S]
  [Finite ι] {η : κ → (Spec (CommRingCat.of ℂ) ⟶ S)}

open _root_.AlgebraicGeometry.HasRingHomProperty _root_.CategoryTheory.MorphismProperty _root_.CategoryTheory.Hom _root_.AlgebraicGeometry.Scheme.Hom _root_.CategoryTheory.Over.Hom in
omit [IsReduced S] in
/-- A flat proper commutative group scheme A over a locally noetherian S is smooth if every point of
S specialises to the image of a point over an algebraically closed field along which the fibre of A
is reduced. -/
lemma smooth_of_allSpecializeTo_isReduced {A : Over S} [AddObj A] [Flat A.hom] [IsProper A.hom]
    (h_reduced : AllSpecializeTo S fun t ↦ AlgebraicGeometry.IsReduced (Limits.pullback A.hom t)) :
    Smooth A.hom := by
  -- The smooth locus is open, so it suffices that every y specialises to a point x in it.
  let π : A.left ⟶ S := A.hom
  refine smoothLocus_eq_top_iff.mp (top_unique fun y _ ↦ ?_)
  obtain ⟨k, _, _, t, h_spec : π y ⤳ t (closedPoint k), h_red⟩ : ∃ (k : Type) (_ : Field k)
    (_ : IsAlgClosed k) (t : Spec (CommRingCat.of k) ⟶ S), π y ⤳ t (closedPoint k) ∧
    AlgebraicGeometry.IsReduced (Limits.pullback A.hom t) := h_reduced (π y)
  obtain ⟨x, hyx, hx⟩ : ∃ x : A.left, y ⤳ x ∧ π x = t (closedPoint k) :=
    π.isClosedMap.specializingMap h_spec
  refine hyx.mem_open π.smoothLocus.is_open' ?_
  -- The fibre along t is a reduced group over an algebraically closed field: its smooth locus is
  -- dense, hence non-empty, and translations spread smoothness to the whole group.
  have h_geom : Smooth (pullback.snd π t) := by
    have h_dense : Dense ((pullback.snd π t).smoothLocus : Set ↥(Limits.pullback π t)) :=
      (pullback.snd π t).dense_smoothLocus_of_perfectField
    -- The fibre is non-empty: it contains a point over `x`.
    have h_nonempty : Nonempty (pullback.snd π t).smoothLocus :=
      (h_dense.nonempty_iff.mpr (Pullback.exists_preimage_pullback x _ hx).nonempty).to_subtype
    refine (pullbackAddObj t).property_of_isOpenImmersion _ (Opens.ι _) h_nonempty ?_
    simp [π, ← smoothLocus_eq_top_iff, ← preimage_smoothLocus_eq]
  obtain ⟨U, hU, htU⟩ : ∃ V : S.Opens, IsAffineOpen V ∧ LandsIn t V := exists_isAffineOpen_landsIn t
  have hxU : π x ∈ U := by
    rw [hx]
    exact landsIn_iff_mem.mp htU
  obtain ⟨W, hW, hxW, hWU⟩ : ∃ W : A.left.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ π ⁻¹ᵁ U :=
    exists_isAffineOpen_mem_and_subset (π.mem_preimage.mpr hxU)
  -- Smoothness descends from k to the residue field of the image of t.
  have h_fibre : Smooth ((hW.fromSpec ≫ π).fiberToSpecResidueField (t (closedPoint k))) := by
    -- `id (closedPoint k)`: in this form the surjectivity instance below is found.
    refine of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (isPullback_fiberToSpecResidueField_of_isPullback
        (.paste_vert (.of_hasPullback ..) (.of_hasPullback _ t)) (id (closedPoint k))).flip ?_ ?_
    · and_intros <;> infer_instance
    · exact of_isPullback (.of_hasPullback ..) (comp_mem _ _ _ inferInstance h_geom)
  -- Fibre criterion: Γ(U) → Γ(W) is flat, finitely presented, and has a smooth fibre through x.
  let : Algebra Γ(S, U) Γ(A.left, W) := (π.appLE U W hWU).hom'.toAlgebra
  have : Module.Flat Γ(S, U) Γ(A.left, W) := π.flat_appLE hU hW hWU
  have : Algebra.FinitePresentation Γ(S, U) Γ(A.left, W) := π.finitePresentation_appLE hU hW hWU
  let 𝔮 : Ideal Γ(A.left, W) := (hW.primeIdealOf ⟨x, hxW⟩).asIdeal
  let 𝔭 : Ideal Γ(S, U) := 𝔮.under Γ(S, U)
  suffices Algebra.FormallySmooth 𝔭.ResidueField (𝔭.Fiber Γ(A.left, W)) from
    (formallySmooth_stalkMap_iff U hU W hW hWU hxW).mpr (.of_formallySmooth_fiber 𝔭 𝔮)
  -- Restate the fibre through Spec Γ(W) → Spec Γ(U), at the prime under the prime of x.
  have h_point :
      hU.fromSpec (Spec.map (π.appLE U W hWU) (hW.primeIdealOf ⟨x, hxW⟩)) = t (closedPoint k) := by
    -- `erw`: `primeIdealOf` is a point of the prime spectrum, which is the carrier of
    -- `Spec Γ(A.left, W)` only after unfolding.
    erw [← Hom.comp_apply, hU.SpecMap_appLE_fromSpec _ hW, Hom.comp_apply, hW.fromSpec_primeIdealOf,
      hx]
  rw [← h_point, ← hU.SpecMap_appLE_fromSpec π hW hWU] at h_fibre
  -- The ring-theoretic fibre at that prime is isomorphic to it, so it is smooth.
  have h_alg_smooth : Algebra.Smooth 𝔭.ResidueField (𝔭.Fiber Γ(A.left, W)) :=
    RingHom.smooth_algebraMap.mp (Spec_iff.mp (of_isPullback
      (.paste_horiz (.of_horiz_isIso ⟨(fiberToSpecResidueFieldIso ..).inv.w⟩)
        (isPullback_fiberToSpecResidueField_of_isPullback (.of_horiz_isIso_mono ⟨id_comp _⟩)
          (Spec.map (π.appLE U W hWU) _))) h_fibre))
  exact h_alg_smooth.formallySmooth

/-- Group and module laws by density. Let `V` be a finite-dimensional complex space, `O` a
commutative ring and `S` reduced and locally noetherian with complex points `η i`, the finite
subfamily `η ∘ j` being dense. Let `A` be flat and proper over `S` with a reduced geometric fibre at
a specialisation of every point, and let maps `e i : V → A(η i)` be such that all points `e i z`
separate `A` and, for each `i`, the `e i v` separate the fibre of `A` over `η i`. If the addition,
the zero and the action `F i` of `O` on `V` extend to morphisms `m`, `o` and `f c` of `A`, then `A`
is an abelian scheme with an `O`-module structure, each `e i` is additive, and
`c • e i z = e i (F i c z)`. -/
lemma exists_isAbelianScheme (j : ι → κ) (hη : IsDenseFamily fun i : ι ↦ η (j i)) {O : Type}
    [CommRing O] {A : Over S} {e : ∀ i : κ, V → (Over.mk (η i) ⟶ A)}
    (he_sep : ∀ i : κ, IsSeparatingFamily fun v : V ↦ (lift (e i v) (𝟙 (Over.mk (η i)))).left)
    (h_sep : IsSeparatingFamily fun s : κ × V ↦ (e s.1 s.2).left) [Flat A.hom] [IsProper A.hom]
    (h_reduced : AllSpecializeTo S fun t ↦ IsReduced (pullback A.hom t))
    {f : O → (A ⟶ A)} {F : κ → O →+* V →L[ℂ] V}
    (hf : ∀ (d : O) (i : κ) (z : V), e i z ≫ f d = e i (F i d z))
    (m : A ⊗ A ⟶ A) (o : 𝟙_ (Over S) ⟶ A)
    (hm : ∀ (i : κ) (y z : V), e i (y + z) = lift (e i y) (e i z) ≫ m)
    (ho : ∀ i : κ, toUnit (Over.mk (η i)) ≫ o = e i 0) :
    ∃ (_ : IsAbelianScheme A) (_ : ModuleObj O A) (ε : ∀ i : κ, V →+ (Over.mk (η i) ⟶ A)),
      (e = fun (i : κ) (z : V) ↦ ε i z) ∧ ∀ (c : O) (i : κ) (z : V), c • e i z = e i (F i c z) := by
  -- Every axiom is an equality of morphisms out of A, A ⊗ A or A ⊗ A ⊗ A. The points e, their
  -- pairs and their triples separate these schemes, so each axiom reduces to the same law in V.
  -- `IsSeparatingFamily` is the conjunction of reducedness and density.
  have h_red : IsReduced A.left := And.left h_sep
  have h_pairs : IsSeparatingFamily fun z : (κ × V) × V ↦
      (lift (e z.1.1 z.2) (e z.1.1 z.1.2)).left :=
    h_sep.prod (y := fun s : κ × V ↦ e s.1 s.2) (e := fun s : κ × V ↦ e s.1) hη h_red
      fun s : κ × V ↦ (he_sep s.1).right
  have h_flat : Flat (A ⊗ A).hom := Flat.comp (pullback.fst ..) _
  have h_triples : IsSeparatingFamily fun z : ((κ × V) × V) × V ↦
      (lift (e z.1.1.1 z.2) (lift (e z.1.1.1 z.1.2) (e z.1.1.1 z.1.1.2))).left :=
    h_pairs.prod (y := fun s : (κ × V) × V ↦ lift (e s.1.1 s.2) (e s.1.1 s.1.2))
      (e := fun s : (κ × V) × V ↦ e s.1.1) hη h_red fun s : (κ × V) × V ↦ (he_sep s.1.1).right
  have h_left : (λ_ A).inv = lift (toUnit A) (𝟙 A) := by aesop
  have h_right : (ρ_ A).inv = lift (𝟙 A) (toUnit A) := by aesop
  let _ : AddGrpObj A :=
    { zero := o
      add := m
      neg := f (-1)
      zero_add := (λ_ A).inv_comp_eq_id.1 (h_sep.hom_ext (by simp [← hm, ho, ← assoc, h_left]))
      add_zero := (ρ_ A).inv_comp_eq_id.1 (h_sep.hom_ext (by simp [← hm, ho, ← assoc, h_right]))
      add_assoc :=
        (α_ A A A).inv_comp_eq.1 (h_triples.hom_ext (by simp [← hm, ← assoc, add_assoc]))
      left_neg := h_sep.hom_ext (by simp [← hm, ho, hf, ← assoc])
      right_neg := h_sep.hom_ext (by simp [← hm, ho, hf, ← assoc]) }
  let _ : AddObj A :=
    { add_comm := h_pairs.hom_ext (by simp +zetaDelta [← hm, ← assoc, AddMonObj.add, add_comm]) }
  have h_add (T : Over S) (x y : T ⟶ A) : x + y = lift x y ≫ m := rfl
  -- The endomorphisms f c are additive and depend on c as a ring action.
  have hf_hom (c : O) : IsAdditive (f c) :=
    isAdditive_of_universal (h_pairs.hom_ext (by simp [h_add, ← hm, hf, ← assoc]))
  have hf_add (c d : O) : f (c + d) = f c + f d :=
    h_sep.hom_ext (by simp [h_add, ← hm, hf, ← assoc])
  have hf_mul (c d : O) : f (c * d) = f d ≫ f c := h_sep.hom_ext (by simp [hf, ← assoc])
  have hf_one : f 1 = 𝟙 A := h_sep.hom_ext (by simp [hf])
  let module (T : Over S) : Module O (T ⟶ A) :=
    letI : SMul O (T ⟶ A) := ⟨fun c x ↦ x ≫ f c⟩
    Module.ofMinimalAxioms (fun c x y ↦ add_comp x y (f c))
      (fun c d x ↦ (x ≫= hf_add c d).trans (comp_add ..)) (fun c d x ↦ x ≫= hf_mul c d)
      fun x ↦ x ≫= hf_one
  let moduleObj : ModuleObj O A := { comp_smul _ _ _ := (assoc ..).symm }
  -- Multiplication by N ≠ 0 is f N. It sends e i (N⁻¹ • z) to e i z, so its closed image is dense.
  have h_onto (N : ℕ) (hN : N ≠ 0) : Surjective (N • 𝟙 A).left := by
    rw [← N.cast_smul_eq_nsmul O (𝟙 A)]
    have h_dense : IsDenseFamily fun s : κ × V ↦ (e s.1 s.2).left := And.right h_sep
    refine h_dense.surjective _ (fun z : κ × V ↦ (e z.1 ((N⁻¹ : ℂ) • z.2)).left) fun z ↦ ?_
    have h_comp_left :
        (e z.1 ((N⁻¹ : ℂ) • z.2) ≫ f N).left = (e z.1 (F z.1 N ((N⁻¹ : ℂ) • z.2))).left :=
      congrArg CommaMorphism.left (hf N z.1 ((N⁻¹ : ℂ) • z.2))
    refine h_comp_left.trans ?_
    simp [← N.cast_smul_eq_nsmul ℂ, hN]
  exact ⟨{ toSmooth := smooth_of_allSpecializeTo_isReduced h_reduced, nsmul_surjective := h_onto },
    moduleObj, fun i ↦ .mk' (e i) (hm i), rfl, hf⟩

section LevelCoordinates

variable {E : Type} [Field E] [CMBase E] {D : PEL E}

/-- Let `A` over `S` be a commutative group scheme with an action of `𝓞 E`, and `c` a class in
`Pic A.left` satisfying Riemann's relation: for all `d` and `a : Fin (D.paddedNorm - 3) → 𝓞 E` with
`d̄ d + 3 + ∑ ā_l a_l = D.paddedNorm`, and all `T`-points `y`, `z`, the pull-backs satisfy
`c(d y + z) + c(y - d̄ z) + ∑ c(a_l y) + c(0) = c(z) + c(-d̄ z) + c(y) + (D.paddedNorm - 3) c(y)`.
Then `c` satisfies the class laws `D.HasClassLaws`: (a) the parallelogram law;
(b) `⟨β x, y⟩ = ⟨x, (1 - β) y⟩` for the pairing `Pic.pairing`, where `β` is the integer of `D` with
`star β = 1 - β`; and (c) the pull-back of `c` along `y` is `⟨β y, y⟩` plus its pull-back along
`0`. -/
lemma PEL.hasClassLaws_of_riemann_relation {S : Scheme} {A : Over S} [AddObj A]
    [ModuleObj (𝓞 E) A] {c : Pic A.left}
    (h_riemann : ∀ (a : Fin (D.paddedNorm - 3) → 𝓞 E) (d : 𝓞 E),
      star d * d + 3 + ∑ l : Fin (D.paddedNorm - 3),
        star (a l) * a l = D.paddedNorm → ∀ (T : Over S) (y z : T ⟶ A),
        c.atPoint (d • y + z) + c.atPoint (y - star d • z) +
          ∑ l : Fin (D.paddedNorm - 3), c.atPoint (a l • y) +
            c.atPoint (0 : T ⟶ A) =
          c.atPoint z + c.atPoint (-(star d • z)) + c.atPoint y + (D.paddedNorm - 3) • c.atPoint
            y) :
    D.HasClassLaws c := by
  -- `a` and `b` are paddings of `1` and `β`.
  obtain ⟨a, -, ha⟩ := D.hasPadding_one
  obtain ⟨b, -, hb⟩ := D.hasPadding_beta
  -- Subtract the relation at `(y, 0)` for a `d'` of the same norm: the padding terms cancel.
  have h_diff {a : Fin (D.paddedNorm - 3) → 𝓞 E} {d' : 𝓞 E}
      (ha : star d' * d' + 3 + ∑ l : Fin (D.paddedNorm - 3), star (a l) * a l = D.paddedNorm)
        (d : 𝓞 E)
      (hd : star d * d = star d' * d') {T : Over S} (y z : T ⟶ A) :
      c.atPoint (d • y + z) + c.atPoint (y - star d • z) + 2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint (d' • y) + c.atPoint y + c.atPoint z + c.atPoint (-(star d • z)) := by
    have h_at_zero : c.atPoint (d' • y) + c.atPoint y +
          ∑ l : Fin (D.paddedNorm - 3), c.atPoint (a l • y) + c.atPoint (0 : T ⟶ A) =
        c.atPoint (0 : T ⟶ A) + c.atPoint (0 : T ⟶ A) + c.atPoint y + (D.paddedNorm - 3) • c.atPoint
          y := by
      simpa only [add_zero, smul_zero, sub_zero, neg_zero] using h_riemann a d' ha T y 0
    linear_combination (norm := abel) h_riemann a d (by rw [hd, ha]) T y z - h_at_zero
  refine ⟨fun T y z ↦ ?_, fun T y z ↦ ⟨?_, ?_⟩⟩
  · -- The parallelogram law is the case `d = -1`, `d' = 1` at the point `(z, y)`.
    have h_par : c.atPoint (y - z) + c.atPoint (y + z) + 2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint z + c.atPoint z + c.atPoint y + c.atPoint y := by
      simpa [neg_add_eq_sub, add_comm z y] using h_diff ha (-1) (by simp) z y
    linear_combination (norm := abel) h_par
  · -- Take `d = β` at `(y, z)` and `d = 1` at `(y, z - β • z)`. As `star β = 1 - β`, both
    -- relations contain the point `y - (z - β • z)`.
    have h_β : c.atPoint (D.β • y + z) + c.atPoint (y - (z - D.β • z)) +
          2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint (D.β • y) + c.atPoint y + c.atPoint z + c.atPoint (-(z - D.β • z)) := by
      simpa [D.star_beta, sub_smul] using h_diff hb D.β rfl y z
    have h_one : c.atPoint (y + (z - D.β • z)) + c.atPoint (y - (z - D.β • z)) +
          2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint y + c.atPoint y + c.atPoint (z - D.β • z) + c.atPoint (-(z - D.β • z)) := by
      simpa using h_diff ha 1 rfl y (z - D.β • z)
    simp only [Pic.pairing, sub_smul, one_smul]
    linear_combination (norm := abel) h_β - h_one
  · -- Take `d = -star β` at `(z, z)`: as `star β = 1 - β`, `-star β • z + z = β • z`.
    have h_ev : c.atPoint (D.β • z) + c.atPoint (z + D.β • z) + 2 • c.atPoint (0 : T ⟶ A) =
        c.atPoint (D.β • z) + c.atPoint z + c.atPoint z + c.atPoint (D.β • z) := by
      simpa [D.star_beta, sub_smul, add_comm z] using
        h_diff hb (-star D.β) (by simp [mul_comm]) z z
    rw [Pic.pairing, add_comm (D.β • z) z]
    linear_combination (norm := abel) -h_ev

end LevelCoordinates

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.ExponentLattices
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Lattices with prescribed orders, depth steps and the depth lemma

This file studies lattices with prescribed orders in W(C^♭) ⊗ L, for a lattice datum L over a
Kummer chart k with ring S = Λ⟦z⟧ ⊆ A_inf, coordinate z, p_a = φ^a(E), δ = zτ and Galois group Γ'.
Here τ = `tau` is the element [ε^{1/p}] − 1 of A_inf, `valueAt a μ` is μ ∘ φ^{−a} with values in
B_dR, and `hodgeFil n` is tⁿB_dR^+. `L.withOrders i c` consists of the x in the A_inf-span
`L.kisinLocAinf` at the letter i with `valueAt a μ x ∈ hodgeFil (c a u)` for all a, all u in
`L.jumpSet (i.stepBack a)` and all forms μ of type u at the letter `i.stepBack a`; such x are said
to have orders c at i. An element x of the Kisin module `L.kisinLoc` (all φ^a E inverted) has
depth n at p_a for a form μ if `valueAt a μ x` is a constant modulo `hodgeFil n`. Such an x at the
letter i has depth o a u at p_a for all a, all u in `L.jumpSet (i.stepBack a)` and all forms of
type u at `i.stepBack a` if and only if gx − x has orders o at i for every g in Γ'
(`New.Lift.KummerChart.JumpLattice.mem_invariantsMod_withOrders_iff`). The depth lemma gives an
operator p^c + υ ∑ (t_l − 1)/δ, with t_l in Γ', that sends elements of depth n to elements whose
value is a constant modulo `hodgeFil (n + 1)`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.withOrders`: the elements with orders at least c(a, u) at p_a
  on the jumps u.
* `New.Lift.KummerChart.JumpLattice.valueAt_mem_of_hodgeFil_le`: the gap rule, bounds for forms
  whose type need not be a jump.
* `New.Lift.KummerChart.JumpLattice.invariantsMod`: the x with gx − x in Q for all g in Γ'.
* `New.Lift.KummerChart.JumpLattice.mem_withOrders_improvedOrders`: an element with orders lo
  that is invariant modulo the elements with orders hi has the orders
  `New.Lift.KummerChart.JumpLattice.improvedOrders lo hi`.
* `New.Lift.KummerChart.JumpLattice.exists_valueAt_sub_mem_hodgeFil_succ`: the depth lemma, with c =
  `k.cost a n`.

Notions from other files:
* `New.Lift.KummerChart.galMonoid`: the group Γ' as a submonoid of `FrobGroup Γ` = ℤ × Γ, whose
  first factor is generated by the Frobenius `φ`.
* `New.Lift.thetaPhiInv`: the ring map θ ∘ φ^{−a} from A_inf to O_C, with kernel generated by p_a.
* `New.Lift.KummerChart.JumpLattice.kisinLocAinf`, `New.Lift.KummerChart.JumpLattice.kisinLoc`: the
  A_inf-module A_inf·𝒩 and the S-module 𝒩 in `L.Ambient` = W(C^♭) ⊗ L, where 𝒩 is the Kisin module
  with all p_a inverted (`New.Lift.KummerChart.JumpLattice.span_kisinLoc` shows that the first,
  defined as a saturation, is the span of the second).
* `New.Lift.KummerChart.JumpLattice.formsOfType`: the A_inf-linear maps `L.Ambient → B_dR` that are
  Γ'-equivariant on 1 ⊗ L and send its projection to the letter i into t^{−u}B_dR^+.
* `New.Lift.KummerChart.valueField`: the subfield `𝒦_a` of `B_dR` generated over
  `localFieldOf k.subgroup` by the images of `S_B = k.bicommutant ⊆ B⁺` and of `φ^{-a} S`.
* `New.Lift.KummerChart.Letter`: the units of the field with p^f elements. The letter `i.stepBack a`
  is the one whose p^a-th power is i, `L.letterPart i` is the part of `L.Ambient` on which the root
  of unity ζ of the coefficient ring acts as the Teichmüller lift of i, and `L.jumpSet i` is a
  finite set of integers, called the jumps at i, that contains the Hodge–Tate jumps of L above i.

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` for related work. See
`Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

noncomputable section

section ExponentLattices

namespace New.Lift.KummerChart

open _root_.GRHReadable.New.Period _root_.MulAction _root_.Pointwise _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.NeZero _root_.MulSemiringAction _root_.GRHReadable.Polynomial _root_.Polynomial _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Algebra _root_.LinearMap

variable {p : ℕ} [P : ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ]
  {O : Coeffs} {L : JumpLattice O} (a : ℕ) (i : Letter) (c : ℕ → ℤ → ℤ) {l : ℕ} {n u : ℤ}

/-! ### Steps in the Galois group of the chart and their costs -/

/-- The cost c_a(n) of the step n at p_a = φ^a(E): c_a(n) = v_p(n) + d + 3a, with v_p(0) = 0. Here
d = `k.differentBound` is 0 if the ramification index e of the chart is 1, and v_p(e) + 1
otherwise. -/
def cost (a : ℕ) (n : ℤ) : ℕ := padicValInt p n + (k.differentBound + 3 * a)

/-- The data for the step n ≠ 0 of the depth lemma at p_a = φ^a(E) (`k.frobE a`): an element g of
the Galois group Γ' of the chart (`k.galMonoid`) that multiplies p_a by a unit ω and acts trivially
on the ring S of the chart modulo p_a, the quotient X of ω^n − 1 by δ = zτ (`k.zTau`), and an
inverse υ of X modulo p_a up to the factor p^c, c = `cost a n`. -/
structure IsDepthStep (a : ℕ) (n : ℤ) (g : k.galMonoid) (ω : Ainfˣ) (υ X : Ainf) : Prop where
  /-- g multiplies p_a by ω. -/
  smul_frobE : g • (k.frobE a).val = ω.val * (k.frobE a).val
  /-- g acts trivially on S modulo p_a. -/
  frobE_dvd_smul_sub : ∀ s : k.S, (k.frobE a).val ∣ g • s.val - s.val
  /-- υX ≡ p^c modulo p_a. -/
  frobE_dvd_mul_sub_pow : (k.frobE a).val ∣ υ * X - p ^ cost a n
  /-- δX = ω^n − 1. -/
  zTau_mul_eq_pow_sub_one : k.zTau * X = (ω ^ n).val - 1

end New.Lift.KummerChart

end ExponentLattices

/-! ## Invariants modulo a submodule and the depth lemma -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.HodgeExpansion
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponents of lattice elements in a Hodge basis and the length of one step on a line

Let `L` be a crystalline lattice over a Kummer chart `k` with prime `p` and residue degree
`f = k.f`. A letter is a unit of the field with `p ^ f` elements; it singles out some of the
embeddings of the coefficients into `ℂ_p`, and `i.stepBack a` is the letter `j` with `j^(p^a) = i`.
Take an element `x` of `L.kisinLocAinf` lying in the letter `i`. Then `x ∈ L.withOrders i c` says
the following: for every level `a : ℕ` and every form `μ` of a type `u ∈ L.jumpSet j` at the letter
`j = i.stepBack a`, the value `valueAt a μ x = μ (φ^(-a) x)` lies in `t^(c a u) B_dR⁺`. The file
shows how exponents behave under coordinates and Frobenius. It then shows that among sufficiently
many elements with given exponents some primitive `ℤ_[p]`-combination gains a step: it splits into
parts with raised exponents. The line `u` of a system `c` of exponents is the family `a ↦ c a u`.

## Main definitions and results

* `New.Lift.KummerChart.JumpLattice.mem_withOrders_stdOrders_iff`: the standard exponents
  `New.Lift.KummerChart.stdOrders l` cut out, at the letter, the span
  `New.Lift.KummerChart.JumpLattice.frobKisinAinf l`, the image of `L.kisinAinf` under `φ^l`.
  On the line `u` these exponents are `0` below level `l` and `-u` from level `l` on.
* `New.Lift.KummerChart.JumpLattice.prod_frobEUnit_zpow_smul_mem_kisinLoc_and_withOrders_iff`:
  for a product `F` of integer powers of the `φ^a(E)`, the module `F` times the `S`-span of the
  image under `φ^l` of the Kisin module `L.kisinModule` is cut out in `L.kisinLoc`, at the letter,
  by the standard exponents raised by those of `F`.
* `New.Lift.KummerChart.JumpLattice.wittPairing_mem_withOrders`: exponents add under an
  equivariant bilinear map of lattices.
* `New.Lift.KummerChart.JumpLattice.raiseOrder`, `New.Lift.KummerChart.JumpLattice.raiseOrdersAt`:
  the system of exponents `o` with the single value `o a u`, or all values at the level `a`, raised
  by one.
* `New.Lift.KummerChart.JumpLattice.exists_sum_smul_mem_locKisinPart_sup`: let the chart be
  unramified and the jump `u` of multiplicity at most `n` at the letter `b` steps before `l`. Let
  `o b u < o b v` on the lines `v < u` in `L.jumpSet (l.stepBack b)`. Then any `k.f * n + 1`
  elements of `L.kisinLoc` with exponents `o` at the letter `l` have a `ℤ_[p]`-combination with one
  coefficient `1` that is the sum of two elements of `L.kisinLoc`: one with all exponents at level
  `0` raised by one, and one with the exponent at level `b` on the line `u` raised by one.

Notions from other files:
* `JumpLattice O`: a finite free `O`-module `L` with a crystalline action and, for each letter `i`,
  a finite set `L.jumpSet i` that holds its jumps. `L.Ambient` is `W(C^♭) ⊗ L`, and `L.Functional`
  is the type of `A_inf`-linear maps `L.Ambient → B_dR`.
* `L.forms`, `L.formsOfType i u`: the functionals that are `Γ'`-equivariant on `1 ⊗ L`, and those
  among them that send the letter-`i` projection of `1 ⊗ L` into `t^(-u) B_dR⁺`.
* `L.ainfLattice` is the `A_inf`-span of `1 ⊗ L`. `L.kisinAinf` consists of the `x` in
  `A_inf[1/τ] ⊗ L` with `μ (φ^n x) ∈ B_dR⁺` for all forms `μ` and all `n ≥ 1`, and
  `L.kisinLocAinf` is its saturation by the elements `k.frobE a = φ^a(E)`.
* `saturateBy M P`: the elements that some member of the submonoid `M` multiplies into `P`.

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` and `New.Congruences.Lifting.CupOrthogonalityBounds` for
related work. For sources see `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

noncomputable section

namespace New.Lift.KummerChart.JumpLattice

/-! ## Standard exponents, Frobenius on exponents, and additivity of exponents -/

section HodgeExpansion

open _root_.GRHReadable.New.Period _root_.Submodule _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Matrix _root_.Matrix

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : Coeffs}
  {L A C : JumpLattice O}

section StandardExponents

variable {l a : ℕ} {i : k.Letter} {n : ℤ} {μ : L.Functional} {c : ℕ → ℤ → ℤ}
  {x : L.Ambient} {b : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier}

variable (b) in
/-- The `O`-bilinear map `b : A × L → C` of lattices is equivariant: `b (g y, g x) = g b (y, x)` for
all `g` in `Γ`. -/
def IsEquivariantPairing : Prop :=
  ∀ (g : GroupOverGp.G) (y : A.Carrier) (x : L.Carrier), b (A.ρ g y) (L.ρ g x) = C.ρ g (b y x)

/-- A `B_dR`-linear map `D` from functionals to `B_dR` shifts the Hodge filtration by `κ`:
`D μ ∈ t^(m + κ) B_dR⁺` whenever `μ (1 ⊗ L) ⊆ t^m B_dR⁺`. -/
abbrev ShiftsHodgeFil (D : L.Functional →ₗ[BdR] BdR) (κ : ℤ) : Prop :=
  ∀ (μ : L.Functional) (m : ℤ),
    (∀ t : Rep.of (overZp L.ρ), μ (DiagTensor.mk 1 t) ∈ hodgeFil m) → D μ ∈ hodgeFil (m + κ)

/-- A `B_dR`-linear map `D` from functionals to `B_dR` respects the action of `Γ'`:
`D μ₂ = g • D μ₁` whenever `μ₂ (1 ⊗ g t) = g • μ₁ (1 ⊗ t)` for all `t` in `L`. -/
abbrev RespectsGaloisAction (D : L.Functional →ₗ[BdR] BdR) : Prop :=
  ∀ (μ₁ μ₂ : L.Functional) (g : k.subgroup),
    (∀ t : L.Carrier, μ₂ (DiagTensor.mk 1 (L.ρ g t)) = toGp g • μ₁ (DiagTensor.mk 1 t)) →
      D μ₂ = toGp g • D μ₁

/-! ### The standard exponents -/

end StandardExponents

/-! ### Exponents add -/

end HodgeExpansion

/-!
## The length of one step on one line of exponents

`New.Lift.KummerChart.JumpLattice.withOrders l o` is the module of elements at the letter `l`
with exponent at least `o a v` at every level `a` on every line `v`.
-/

end New.Lift.KummerChart.JumpLattice

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.SidePoints
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Jump windows, the gap condition and points of the sides of a Kummer chart

This file defines windows of integers in which the jumps of lattices in a Kummer chart are required
to lie. It defines the gap condition that `p` divides no non-zero integer near 0, `b` or `-b`, and
it bounds sums of `p`-adic valuations over two windows. For one side it defines deep elements of
the extension, operators of a given cost and points of the extension over constants, and moves
points by Frobenius. It also defines pairings of sides and the standard points, stops and rule
bound used by the walk.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.pointsOver`: points of the extension over `p ^ e c`, with
  orders and a depth.
* `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_killsCokernel`,
  `New.Lift.KummerChart.PairingSide.pointsOver_nonempty_of_costs`: points exist, and their depth can
  be raised at a cost in powers of `p`.

Notions from other files:
* `New.Lift.KummerChart.Letter`: the letters of a Kummer chart, that is, the multiplicative group of
  the field with p^f elements in O^♭.
* `New.Lift.KummerChart.PairingSide`: lattices Y and C with an O-linear map `cocycleMap` from C to
  the crystalline cocycles of Y, and for each letter a finite set of jumps that contains 0.
* `New.Lift.Pairing`: a pairing of Y and L modulo p^m, that is, an O-linear ψ: Y ⊗ L → O(1) with
  gψ − ψ = p^m c(g) for a crystalline cocycle c, and a Z_p-linear f: O → Z_p.
* `New.Lift.Pairing.IsSafe`: the pair (w, y) is safe for κ if p^κ times the pairing of the first
  components of w and y lies in the image of W(𝔪^♭).

## Relation to the literature

See `New.Congruences.Lifting.SafeMoves` for related work.
-/

noncomputable section

/-! ## Low and far windows of jumps, the gap condition, valuation sums -/

section Windows

open _root_.GRHReadable.Finset _root_.Finset _root_.Int _root_.Finset.Int

namespace New.Lift

/-- Every element of `U` lies in the low window `[-η, η]` or in the far window `ε [b, b + W]`, where
`ε` is a sign. -/
abbrev FitsWindows (η : ℕ) (ε : ℤˣ) (b W : ℕ) (U : Finset ℤ) : Prop :=
  ∀ u ∈ U,
    (-η ≤ u ∧ u ≤ η) ∨
    ((ε : ℤ) = 1 ∧ b ≤ u ∧ u ≤ b + W) ∨
    ((ε : ℤ) = -1 ∧ b ≤ -u ∧ -u ≤ b + W)

end New.Lift

end Windows

/-!
## Points of a side and safe-move criteria for pairings

A side `S` (`New.Lift.KummerChart.PairingSide`) is a lattice `Y` with crystalline cocycles indexed
by a lattice `C`. These cocycles define the extension `S.extensionLattice` of the trivial lattice
`S.trivialLattice` by `S.kerLattice` (that is, `Y`). All of these are taken over `W(C^♭)` and cut
into letters `i`.

`L.withOrders i o` holds the elements at the letter `i` with orders at least `o a u` (`a` stands for
the prime `φ ^ a E`, `u` is a jump), `i.stepBack a` is the letter `a` steps before `i`, `k.zTauUnit`
is `z τ`, and `k.galMonoid` is the group `Γ'` of the chart.

The invariant forms `L.forms` are the `Ainf`-linear maps `μ` from `W(C^♭) ⊗ L` to `BdR` that are
`Γ'`-equivariant on `1 ⊗ L`. Such a form has type `u` at a letter if it sends the part of `1 ⊗ L` at
that letter into `hodgeFil (-u)`, where `hodgeFil n` is `tⁿ B_dR⁺`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.CutExponentBounds
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exponent bounds by cuts for paired sides of a Kummer chart: sparse thick letters, two sizes

This file concerns two paired sides `S`, `S'` over a Kummer chart, whose distinguished element is
written `E`. Letters `i : k.Letter` are permuted by Frobenius `k.letterFrob`. The jumps
`S.jumpSet i`, `S'.jumpSet i` lie in `[-η, η] ∪ ∓ε i • [β i, β i + V]` (`New.Lift.FitsWindows`),
with opposite far windows, and `V + 4η ≤ W`. A cut a bounded number of letters back from each
letter then gives the bound for the exponent in `New.Lift.Pairing.IsScaledCupCoboundary`; two
choices of cuts treat the cases of two sizes of far windows: one where the thick letters, those
with the larger size, are sparse, and one where they form any pattern.

## Main definitions and results

* `New.Lift.KummerChart.PairingSide.killsCokernel_of_isKillingCut`: at a cut `i`, `p ^ κ * E ^ s i`
  kills the cokernel.
* `New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_hasSignBefore`,
  `New.Lift.KummerChart.PairingSide.SidePairing.exists_stop_of_isLongGap`: the stop of the walk at a
  plain cut and at a cut with a long gap.
* `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_of_cut_windows`: the scheme.
  It derives the bound from a cut 1 to `2J + 1` letters back from each letter.
* `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_sparse_thick`,
  `New.Lift.KummerChart.PairingSide.SidePairing.isScaledCupCoboundary_any_pattern`: two choices of
  cuts and constants.

Notions from other files:
* `New.Lift.KummerChart`: a ring `k.S` = Λ⟦z⟧ in A_inf, where Λ = `WittFq k.f` = W(𝔽_{p^f}), and a
  subgroup Γ' of Γ of index prime to p that fixes Λ. It is unramified (`IsUnramified`) if E = z + p
  and the ramification index `k.e` is 1. The number `k.differentBound` is 0 if `k.e = 1` and
  v_p(e) + 1 otherwise.
* `New.Lift.KummerChart.Coeffs`: a ring of coefficients O, a finite free Z_p-algebra with an element
  ζ such that ζ^{p^f−1} = 1; ζ cuts out the letters.
* `New.Lift.KummerChart.Letter`: the letters of a Kummer chart, that is, the multiplicative group of
  the field with p^f elements in the tilt of the ring of integers of C_p; `i.stepBack a` is the
  letter `a` Frobenius steps back.
* `New.Lift.KummerChart.PairingSide`, `New.Lift.KummerChart.PairingSide.KillsCokernel`: one side
  of a pairing: lattices Y and C (`paramLattice`), an O-linear map `cocycleMap` from C to the
  crystalline cocycles Z_f(Y), and for each letter a finite set of integers that contains 0, the
  jumps. The extension `extensionLattice` of C by Y maps by `projTrivial` to `trivialLattice`, the
  lattice C with trivial action. `KillsCokernel`: `p ^ κ * E ^ s` multiplies the part of A_inf ⊗ C
  at a letter into the image of the standard module of level 0 of the extension.
* `New.Lift.KummerChart.PairingSide.pointsOver`: `S.pointsOver c i e o d` is the set of the vectors
  `x` of the Kisin module of the extension, with all φ^a E inverted, that lie over `p ^ e c` at `i`,
  have the orders `o` and have the depth `d`: every `g • x - x` with `g` in Γ' has exponents `d`.
* `New.Lift.raisedOrdersAtZero`: the orders `raisedOrdersAtZero t` are `-u` on the jump `u`, raised
  by `t` at E. The vectors with orders `raisedOrdersAtZero (-s)` have a pole of order at most `s` at
  E.
* `New.Lift.Pairing.IsSafeMoveFst`, `New.Lift.Pairing.IsSafeMoveSnd`: one side moves by a vector
  while the other rests at a point `x`. The move is safe for `κ` if, for all `g` in Γ', `p ^ κ`
  times the pairing of `g • x - x` with the move (for the second side, with `g` times the move) lies
  in the image of W(𝔪^♭).

## Relation to the literature

Take crystalline lattices with weights in short windows near 0 and near large weights, in the cases
of no small negative weight, two sizes, or sparse large weights. For these, an explicit power of p,
independent of the rank, makes crystalline classes cup to zero with those of congruent dual
lattices. This bounds the loss at the places above p in the Selmer bound. The case of small weights
and a rank-free factorial torsion bound by Sen operators are known in the literature. Related work:
Gao–Liu, Integral filtered Sen theory and applications, 2024; Iovita–Marmora, Continuity of the
finite Bloch–Kato cohomology, 2015; Y. Min, Congruences of first syntomic cohomology groups, 2026.
-/

namespace New.Lift.KummerChart

section SparseThickLetters

open _root_.GRHReadable.New.Period _root_.GRHReadable.Finset _root_.Finset

variable {p : ℕ} [j : ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ}

/-- The size conditions of the scheme of cuts, for shifts `s i`, far windows that start at `β i`
and a width `W`. The shifted far windows end at or below `2 b`, and `G` bounds `β + W` at the `J`
letters after a thin cut (`Letter.IsKillingCut.of_thin`). The number `n` bounds `G / (p - 1)`, and
`s₀` bounds `(β i + W) / (p - 3)` if `p ≥ 5`. The number `X` is the cost of one letter or level,
`δ` the cost of the depth `2 b`, and `p ^ κ` is the killer at a cut. Here `k.differentBound` is `0`
if the ramification index `k.e` is `1`, and `v_p(k.e) + 1` otherwise. -/
structure CutSizes (k : KummerChart Γ) (s β : k.Letter → ℕ) (W X δ κ b n J s₀ G : ℕ) : Prop where
  /-- The unit of cost `X` is large against `n`, `log_p (2 b)`, `W` and `G`. -/
  le_cost : n + p.log (2 * b) + (J + 1 + k.differentBound) * W + k.differentBound * G ≤ X
  /-- The exponent `κ` exceeds `12 ((J + 1) X + δ)`. -/
  cost_lt : 12 * ((J + 1) * X + δ) < κ
  /-- The depth `2 b` times the ramification index is at most `p ^ (J + 1) δ`. -/
  ramification_mul_le : k.e * (2 * b) ≤ p ^ (J + 1) * δ
  /-- The ramification index is at most `p ^ (J + 1) / 8`. -/
  ramification_le : 8 * k.e ≤ p ^ (J + 1)
  /-- The shifted far windows end at or below `2 b`. -/
  far_le : ∀ i : k.Letter, β i + s i + W ≤ 2 * b
  /-- The bound `G` is at most `(p - 1) n`. -/
  thin_le : G ≤ (p - 1) * n
  /-- For `p ≥ 5` the far windows end at or below `(p - 3) s₀`. -/
  far_le_of_five_le : 5 ≤ p → ∀ i : k.Letter, β i + W ≤ (p - 3) * s₀

end SparseThickLetters

end New.Lift.KummerChart
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Lifting.CupOrthogonalityBounds
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Lift.KummerChart end GRHReadable.New.Lift.KummerChart
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# From sides to lattices: few low jumps, b-letters and tame types

Bounds for the power of p that makes the crystalline cocycles `New.Period.crysCocycles` of a lattice
L orthogonal (`New.Lift.cupOrthogonal`, under cup product) to a class of lattices
`New.Lift.InClass`. The class is given by admissibility, jump sets and polynomials that kill
inertia. The estimates themselves are proved for sides (`New.Lift.KummerChart.PairingSide`) over a
Kummer chart `New.Lift.KummerChart`. This file passes to lattices.

* `New.Lift.KummerChart.universalSide`,
  `New.Lift.KummerChart.pow_smul_mem_cupOrthogonal_of_isScaledCupCoboundary`: the side of all
  crystalline cocycles of L, and orthogonality from the relation
  `New.Lift.Pairing.IsScaledCupCoboundary` for all paired sides.
* `New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le`: the defect `New.Lift.dualDefect` is 0
  if there is no small negative jump, and is bounded if there are few low jumps.
* `New.Lift.KummerChart.hasCupExponent_any_pattern`,
  `New.Lift.KummerChart.hasCupExponent_sparse_thick`: explicit exponents (`New.Lift.HasCupExponent`)
  for any pattern of b-letters and for sparse b-letters.
* `New.Lift.hasCupExponent_of_isTameType`: an explicit exponent for tame inertial types
  (`New.Lift.IsTameType`).

Jumps lie in windows `New.Lift.FitsWindows` = [−η, η] ∪ ε[b, b + W]. An embedding g of O lies
over the letter i if g ζ = θ(ω(i)), where ζ is a root of unity in O and ω(i) is the Teichmüller lift
of i. The jump set `New.Lift.KummerChart.letterJumps` at i collects 0 and the sets U g for the g
over i.

Notions from other files:
* `New.Lift.KummerChart.LetterRoot`: The elements ζ of O with ζ^q = 1, where q = p^f − 1 is the
  number of letters of the chart.
* `New.Lift.KummerChart.Letter`: The letters of a Kummer chart: the multiplicative group of the
  field with p^f elements in the tilt of the ring of integers of C_p.
* `New.Period.theta`: Fontaine's ring homomorphism θ from A_inf to the ring of integers of C_p,
  sending the Teichmüller lift [x] to x^♯.

## Relation to the literature

Over Q_p, take potentially crystalline lattices of tame inertial type with weights in two windows
small against p. For these, a power of p makes Bloch–Kato classes cup to zero with those of
congruent dual lattices. The exponent, used in the Selmer bound, depends on the sizes of the types
and windows but not on the ramification index. Small ramification, the tame potentially
Barsotti–Tate case and Kisin modules with descent data for generic tame types are treated in the
literature. Related work: Iovita–Marmora, Continuity of the finite Bloch–Kato cohomology, 2015;
Nekovář, Compatibility of arithmetic and algebraic local constants II, 2018; Le–Le Hung–Levin–Morra,
Local models for Galois deformation rings, 2023.

Work over unramified p-adic fields with p ≥ 5, where p divides no non-zero integer near 0 or the
large weights. There, crystalline classes modulo those cupping to zero with congruent dual lattices
have length O(1 + large weight/p) per low weight plus O(rank × (window width + 1)), times the
residue degree and the length of O/p, and zero length absent small negative weights. This bounds the
loss above p in the Selmer bound. No loss for weights below p−1, exact Breuil–Kisin sequences for
weights of one sign, and torsion located by weights modulo p are known in the literature. Related
work: Iovita–Marmora, Continuity of the finite Bloch–Kato cohomology, 2015; Čoupek–Gazaki–Marmora,
Exactness of Breuil–Kisin functors, 2026; Gao–Liu, Integral filtered Sen theory and applications,
2024.
-/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Lift.KummerChart _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.Function _root_.Function _root_.IsLocalRing _root_.Module.IsLocalRing _root_.Topology _root_.GRHReadable.New.Selmer _root_.Filter

variable {p : ℕ} [l : ThePrime p] [Γ : GroupOverGp p] {O : Type} [CommRing O] {r N : ℕ}
  [PadicIntegerRing O p] {L : GalLattice O Γ}
  {U U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} (k : KummerChart Γ) (ζ : k.LetterRoot O)

variable (p r N) in
/-- `K` holds for `X ^ e - 1`, with `e` the least common multiple of the `p ^ i - 1` for
`1 ≤ i ≤ r`, and for some monic polynomial over `ℤ_[p]` of degree at most `N`. -/
def IsTameType (K : O[X] → Prop) : Prop :=
  K (X ^ ((Icc 1 r).lcm fun i ↦ p ^ i - 1) - 1) ∧
  ∃ q : ℤ_[p][X], q.Monic ∧ q.natDegree ≤ N ∧ K (q.map (algebraMap ℤ_[p] O))

end New.Lift
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.AuxiliaryPrimes
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

namespace New

/-- For auxiliary prime data `l`: `P ≠ P̄` has norm `≡ 1 mod q` and lies outside `T`, `l.frob` is a
Frobenius and `l.tameGenerator` the chosen tame generator at the place `l.place` over `P`, and the
character `l.character` to `ℤ/q` comes from an idele class character of level `P` (`New.IsFromU1`
for `T` and `{P}`) and takes the value `1 ∈ ℤ/q` at `l.tameGenerator`. -/
structure IsAuxPrimeDataAt {E : Type} [Field E]
    [EmbeddedNumberField E] [NumberField.IsCMField E] (T : Set (FinPlace E))
    (P : FinPlace E) {q : ℕ} (l : Selmer.AuxPrimeData E q) :
      Prop extends IsFromU1 T {P} l.character where
  /-- The norm of `P` is congruent to `1` modulo `q`. -/
  norm_modEq : P.q ≡ 1 [MOD q]
  /-- The valuation subring `l.place` of `Ω` lies over `P`. -/
  isPlaceOver : IsPlaceOver l.place P
  /-- `l.frob` is an arithmetic Frobenius at `l.place`: it stabilises `l.place` and acts on residues
  as the power `P.q`. -/
  isFrob : IsFrob l.place P.q l.frob
  /-- The prime `P` does not lie in `T`. -/
  notMem : P ∉ T
  /-- The prime `P` is not its own conjugate. -/
  star_ne : star P ≠ P
  /-- `l.tameGenerator` lies in the inertia group of `l.place`, `l.character` sends it to
  `1 ∈ ℤ/q`, and it is the chosen generator of tame inertia at `l.place`. -/
  tame_gen :
      l.tameGenerator ∈ inertiaGroup Gal(Ω/E) l.place ∧
      l.character l.tameGenerator = Multiplicative.ofAdd 1 ∧
      isPlaceOver.tameGenerator = l.tameGenerator

end New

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

end
end GRHReadable
end


