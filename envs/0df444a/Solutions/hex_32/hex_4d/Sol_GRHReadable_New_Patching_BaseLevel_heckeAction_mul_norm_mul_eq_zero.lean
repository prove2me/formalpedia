-- Prove2me | solution 1 for GRHReadable.New.Patching.BaseLevel.heckeAction_mul_norm_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:15:38.786398+00:00
-- url     : https://prove2.me/submissions/4beb2e8c-7d9e-42a2-b532-d34abe51eac2

import Mathlib
import Definitions.hex_0c.hex_d1.Def_GRHReadableT185

section
-- module Solutions.GRHReadable.Lib.Adelic.Adeles.IdeleModulus
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsLocalRingSubtypePadicComplexMemSubringValRingCp _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Gf.atPlace_componentOn _root_.GRHReadable.New.Gf.atPlace_star_mem_iff _root_.GRHReadable.New.Gf.mem_supportedOn _root_.GRHReadable.New.Gf.mem_trivialOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_ofSplitPlaces _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.below_comap _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.ofSplitPlace_mem_stdLevel _root_.GRHReadable.New.ofSplitPlace_mem_supportedOn _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_idem_conjClosure _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.RingHom end GRHReadable.RingHom
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The module of an idele, Haar measure scaling and the norm map on finite adeles

This file studies the module of an idele of a number field `E`, its relation to Haar measure, and
its behaviour under norms. Here `New.𝔸 E` has one copy of `ℂ` for each infinite place. The module
`New.ideleAbs` is therefore the product of the squared norms at the infinite places and of the norms
at the finite places. The generalised index `New.genIndex a` of a finite idele, defined through the
scaling of Haar measure, is the inverse of its module; it is `[Ô : a Ô]` when `a` is integral. For
an extension `L / K` of number fields, the algebra norm `New.adeleNorm` on finite adeles preserves
the module.

## Main definitions and results

* `New.ideleAbs`: the module is multiplicative, and it is a continuous positive character
  (`New.continuous_ideleAbs`, `New.ideleAbs_pos`).
* `New.ideleAbs_toAdele`: the product formula for the diagonal embedding `New.toAdele`, for a
  totally complex `E`.
* `New.finIdeleAbs`: the module `∏ ‖x_w‖` of a finite idele; `New.finIdeleAbs_principalIdele` is the
  finite part of the product formula.
* `New.genIndex_eq_inv_finIdeleAbs`, `New.genIndex_eq_inv_norm`: for a finite idele, or an element
  of `E_wˣ`, the index `New.genIndex` is the inverse of its module.
* `New.map_mulVec_haar_finAdele`, `New.volume_map_mulVec_adele`, `New.volume_map_mul_mul_adele`:
  pushing Haar measure forward along `x ↦ a x` or `x ↦ a x b` divides it by the module of the
  determinant of that map.
* `New.finIdeleAbs_adeleNorm`: the norm keeps the module `New.finIdeleAbs` of a finite idele.

Notions from other files:
* `New.𝔸f E`, `New.Ô E`: the finite adeles of `E`, and the subring of those that are integral at
  every finite place.
* `New.FinPlace E`, `New.LocField w`: the finite places of `E` and the completion `E_w`; `w.q` is
  the order of the residue field at `w`, and `w.below K` is the place of a subfield `K` below `w`.
* `New.locIdele w x`: the finite idele with component `x` at `w` and `1` elsewhere.
* `New.idelesUnitOff S`: the finite ideles that are units at all places outside `S`.
* `New.genIndex a`: the inverse of the factor by which multiplication by a unit `a` scales Haar
  measure, and `0` for a non-unit.

## Relation to the literature

Known result: the module of an idele, the product formula and the scaling of Haar measure.

Part of a known result: functoriality of ideles under the norm map, restricted here to the module
and to supports.
-/

/-!
## The module of an idele and the product formula

* `New.ideleAbs_star`, `New.ideleAbs_eq_one_of_mem_unitary`: for a CM field, the module is invariant
  under conjugation, and unitary ideles have module `1`.
-/

/-!
## Scaling of Haar measure by the module

The index `New.genIndex` is first compared with the module. Both are multiplicative, so at a single
place `w` it is enough, by `New.eq_norm_inv_of_uniformizer`, to treat uniformisers, whose index is
the order `w.q` of the residue field.

Conventions: `v` is the multiplicative valuation, `exp (-1)` on uniformisers.
-/

section AdelicModulus

open _root_.NumberField _root_.Fintype _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod _root_.Measure _root_.MeasureTheory.Measure _root_.WithZero _root_.Valued _root_.LinearMap _root_.MeasureTheory.Measure.LinearMap _root_.Units _root_.NumberField.Units _root_.GRHReadable.Valuation _root_.Valuation _root_.Valuation.IsUniformizer _root_.Valuation.IsRankOneDiscrete _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.NumberField.FinitePlace _root_.Algebra

namespace New

variable {E n : Type*} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E}

/-! ### Valuations and absolute values at a finite place -/

/-! ### The module of a finite idele -/

/-! ### The generalised index as the inverse of the module -/

/-- The generalised index `genIndex` of an element of `E_wˣ`, the inverse of the factor by which it
scales Haar measure on `E_w`, is the inverse of its absolute value. -/
lemma genIndex_eq_inv_norm (a : (LocField w)ˣ) : genIndex a.val = ‖a.val‖⁻¹ := by
  -- A uniformiser `x` generates the maximal ideal of the local integers, so its index is the order
  -- of the residue field.
  refine eq_norm_inv_of_uniformizer (genIndex.toMonoidHom.comp (coeHom _)) fun {x} hx ↦ ?_
  change genIndex x.val = w.q
  have hx_int : x.val ∈ LocInt w := show v x.val ≤ 1 by simp +decide [hx]
  have h_max : IsLocalRing.maximalIdeal (LocInt w) = Ideal.span {⟨x.val, hx_int⟩} :=
    is_generator (π := ⟨x.val, hx_int⟩) <| show v.IsUniformizer x.val by
      simp [IsUniformizer.iff, generator_eq_exp_neg_one_of_mem_range ⟨x.val, hx⟩, hx]
  calc genIndex x.val = Nat.card (LocInt w ⧸ Ideal.span {(⟨x.val, hx_int⟩ : LocInt w)}) :=
      genIndex_eq_card (Valued.isOpen_valuationSubring _) (isCompact_LocInt w) hx_int x.isUnit
    _ = Nat.card (LocInt w ⧸ IsLocalRing.maximalIdeal (LocInt w)) := by rw [h_max]
    _ = w.q := Nat.cast_inj.2 (card_ResField w)

/-! ### Linear maps and Haar measure -/

end New

end AdelicModulus

/-!
## The generalised index of a field element

* `New.genIndex_natCast`: for a natural number `k` and a CM field `E` it is `(k ^ r) ^ 2`, with
  `r` the number of infinite places of `E`.
-/

/-!
## The norm map on finite adeles

For an extension `L / K` of number fields the finite adeles of `L` are a finite free module over
those of `K` (`New.adeleBasis`), so they have an algebra norm `New.adeleNorm`. It is continuous and
extends the field norm, so identities can be checked on the dense field.
-/

/-!
## Preservation of the module by the norm, and local norms

* `New.norm_localNorm`, `New.v_localNorm`: for an idele with one component `y` at `w`
  (`New.locIdele`), the norm at the place below has absolute value `‖y‖` and valuation `v y ^ f`,
  where `f` is the residue degree.

The local statements follow from the global one, which rests on the product formula and the
finiteness of the class group.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Hecke.ClassSums
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instIsSmoothRepSubtypeMemSubmoduleComplexSmoothVectorsSmoothVectorRep _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Class sums as integrals over Γ\G, orbit unfolding and means over compact subgroups

For subgroups `Γ`, `K` of a topological group `G`, `New.classSum Γ K f` is the sum of
`f g / #(Γ ∩ g K g⁻¹)` over representatives `g` of `Γ \ G / K`, where
`Γ ∩ g K g⁻¹ = New.classAut Γ K g`. The integral over `Γ \ G` with `vol K = 1` is defined from class
sums as the finite sum `New.classIntegral`, also called the mean (it is an average when `Γ = ⊥` and
`K` is the whole group). No measure theory is used. The mean `New.classIntegral` is used to average
smooth representations over compact subgroups.

## Main definitions and results

* `New.classIntegral`: the class sum at the level `rightStabilizer f ⊓ K`, divided by its index in
  `K`.
* `New.HasFiniteType`: finitely many classes and finite stabilisers, with `K` open and compact.
* `New.classSum_eq_relIndex_smul`: change of level, by double counting.
* `New.classIntegral_eq_classSum_mul`, `New.classIntegral_eq_inv_smul_classSum`: for left
  Γ-invariant f, the mean can be computed at a smaller open level that fixes f, or one whose
  conjugate by some a lies in K and fixes f (then for the right translate of f by a).
* `New.classIntegral_sum`: for smooth left Γ-invariant functions, the mean commutes with finite
  sums, additive maps and right translation.
* `New.compactMean ρ H`: the mean over H. It is invariant under H on both sides
  (`New.apply_compactMean`, `New.compactMean_apply`), projects onto the H-fixed vectors
  (`New.compactMean_mem_levelSpace`, `New.compactMean_eq_self`), and is self-adjoint for an
  invariant scalar product (`New.IsUnitary.compactMean_adjoint`).

Notions from other files:
* `Subgroup.FixesLeft`: `Γ.FixesLeft f` says that `f (γ * g) = f g` for all γ in Γ and g in G.
* `New.levelSpace π K χ`: For a representation π of G, a subgroup K and a character χ of K (by
  default trivial), the submodule of vectors v with π(k)v = χ(k)v for all k in K.

## Relation to the literature

Known result: weighted class sums for a pair (G,K), as in the theory of abstract Hecke operators and
of algebraic modular forms. They make sense for values in any rational vector space, without a Haar
measure. Source: G. Shimura, Introduction to the Arithmetic Theory of Automorphic Functions
(1971), ch. 3; B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93; M. Greenberg and
J. Voight, Lattice methods for algebraic modular forms on classical groups, arXiv 1209.2460.
-/

noncomputable section

/-! ## Linearity of the integral over `Γ \ G`, and smooth functions -/

/-!
## Unfolding class sums along an orbit

`New.classSum_card_orbit`: under `New.HasFiniteType`, if `G` acts on a set and `H` is the stabiliser
of a point `e`, the class sum of the number of points of `Γ e ∩ g K e` is the class sum of `1` for
the preimages of `Γ` and `K` in `H`.
-/

/-!
## Smooth and unitary representations and the mean over a compact subgroup

Averaging a smooth representation over a compact subgroup, without Haar measure: the mean is the
finite average `New.classIntegral` of a function that is fixed by a subgroup of finite index.

* `New.map_compactMean_of_const`: a semilinear map that is constant on the `H`-orbit of `x` takes
  the same value at the mean of `x`.
* `New.map_compactMean_of_factor`: the case of `φ ∘ ρ g` with `φ` invariant under a subgroup `K`
  and `H ⊆ (g⁻¹ K g) · Stab x`.
-/

section CompactMean

open _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Topology _root_.ComplexOrder _root_.DoubleCoset _root_.Module

namespace New

section Unitary

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

variable {ρ} in
/-- For a `ρ`-invariant scalar product `B`, the adjoint of `ρ g` is `ρ g⁻¹`. -/
lemma IsUnitary.adjoint_eq_inv {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsUnitary ρ B) (g : G) (x y : V) :
    B (ρ g x) y = B x (ρ g⁻¹ y) := by
  rw [← hB.map_map_eq g x, ρ.self_inv_apply]

end Unitary

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (H : Subgroup G) {x : V} [TopologicalSpace G]

variable [IsTopologicalGroup G] [IsSmoothRep ρ] [CompactSpace H]

variable {ρ H}

/-! ### Properties of the mean -/

/-- For `ρ` smooth with invariant scalar product `B`, the mean of `ρ` over a compact subgroup `H`
is self-adjoint for `B`. -/
lemma IsUnitary.compactMean_adjoint {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsUnitary ρ B) (x y : V) :
    B (compactMean ρ H x) y = B x (compactMean ρ H y) := by
  -- Both sides equal `B` of the two means: in each variable, `B` against an `H`-fixed vector is
  -- constant on `H`-orbits.
  have h_right : ∀ h ∈ H, B (compactMean ρ H x) (ρ h y) = B (compactMean ρ H x) y := fun h hh ↦ by
    rw [← hB.map_map_eq h _ y, apply_compactMean hh]
  have h_left : ∀ h ∈ H, B (ρ h x) (compactMean ρ H y) = B x (compactMean ρ H y) := fun h hh ↦ by
    rw [← hB.map_map_eq h x, apply_compactMean hh]
  calc B (compactMean ρ H x) y = B (compactMean ρ H x) (compactMean ρ H y) :=
        (map_compactMean_of_const (B (compactMean ρ H x)) h_right).symm
    _ = B x (compactMean ρ H y) := map_compactMean_of_const (B.flip (compactMean ρ H y)) h_left

end New

end CompactMean

/-!
## Sums over coset representatives

`New.sum_mul_out`: for `H` of finite index in `G` and `f` right `H`-invariant, the sum of `f` over
the chosen representatives `q.out` of the cosets `q` equals the sum of `f (a * q.out)`.
-/

/-!
## Commutation, integrality and a bound for class sums

Under `New.HasFiniteType`, the class sum commutes with a second class sum and with multiplication by
a constant.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.ParahoricStructure
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Parahoric and pro-p Iwahori subgroups of GL_n over a local field and U_t operators

This file develops the structure theory of `GL_n(F)` that is needed to describe representations by
their vectors of Iwahori level. Here `F` is a field with a discrete valuation and compact ring of
integers. The valuation `v` is multiplicative with values in `ℤᵐ⁰`, and `v x ≤ 1` means that `x` is
integral. The file defines the parahoric and pro-`p` Iwahori subgroups. For a complex representation
`ρ` of a group `G`, it also constructs the subrepresentation generated by a vector and the
subrepresentation of smooth vectors.

## Main definitions and results

* `New.blockParahoric`, `New.proIwahori`: parahoric subgroups and the pro-`p` Iwahori subgroup I₁.
  They are compact and open.
* `New.exists_iwasawa_bruhat`: the Iwasawa–Bruhat decomposition and the Iwahori factorisation.
* `New.iwahoriHeckeHom`: the operators `U_t` = (mean over I₁) ∘ `ρ(t)` on the I₁-fixed vectors are
  multiplicative in the dominant diagonal `t` (`New.dominantTorus`).
* `New.IsIwahoriEigen`, `New.IsExponent`: eigenvectors and eigenforms of the `U_t`. `New.torusChar`
  builds characters of the torus from characters of `Fˣ`.

Notions from other files:
* `New.IsSmoothRep`: The representation ρ is smooth: every vector is fixed by all g in some
  neighbourhood of 1.
* `New.intGL`: For a subring O of R, the subgroup GL_n(O) of GL_n(R): matrices with entries in O
  whose inverse has entries in O.
* `New.parabolic`: The subgroup of GL_n(R) of matrices that are block upper triangular for a given
  level function on the indices.
* `New.diagGL`: The homomorphism sending a family of units of R to the diagonal matrix in GL_n(R)
  with these entries.
* `New.unitriangular lev R`: the matrices in GL_n(R) that agree with the identity matrix at every
  entry `(i, j)` with `lev j ≤ lev i`; for `lev = id` these are the upper unitriangular matrices.

## Relation to the literature

Known result: Iwasawa–Bruhat decomposition of GL_n over a local field, and the Iwahori
factorisation. Only existence is proved here. By row operations, every element is a unitriangular
matrix times a monomial matrix times an element of the pro-p Iwahori group, and that group factors
into upper and lower parts. The statement does not use double cosets, and uniqueness is not proved.
Source: Iwahori–Matsumoto, Publ. IHES 25 (1965); Casselman, Introduction to admissible
representations of p-adic groups: GL_n (notes), §13.

The last section proves conjugacy in I₁ t I₁, twisted by an isometric automorphism of the field
(`New.exists_inv_mul_mul_map_eq_diagGL_mul`). Source: Görtz–Haines–Kottwitz–Reuman, Compositio 146
(2010), Thm 1.1.5 (conjugacy in I t I).

See also `Lib.LocalGL.Iwahori.HeckeDegrees`.
-/

noncomputable section

/-!
## Iwahori level structure of GL_n and the operators U_t

`New.compactMean` is the mean over a compact subgroup, and `New.levelSpace ρ K` is the space of
vectors fixed by `K`.
-/

section IwahoriDefs

open _root_.GRHReadable.Finset _root_.Finset _root_.Units _root_.Equiv _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.IsLocalRing _root_.PEquiv

namespace New

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (σ : Perm n) {O : Subring R}

/-! ### Permutation matrices and residues -/

variable {i j : n} (hij : i ≠ j) {F : Type*} [Field F] [Valued F ℤᵐ⁰]

variable {g : GL n F} [CompactSpace 𝒪[F]] (P : GL n F → Prop) [LinearOrder n]

/-! ### Parahoric and pro-`p` Iwahori subgroups -/

variable {P} (ρ : Rep ℂ (GL n F)) [IsSmoothRep ρ.ρ] (ξ : (n → Fˣ) →* ℂˣ) (l : ρ →ₗ[ℂ] ℂ)

/-! ### Eigenforms, eigenvectors and characters of the torus -/

variable {ρ} {t t' : n → Fˣ} {x : ρ}

/-! ### Membership in the pro-`p` Iwahori subgroup -/

omit [CompactSpace 𝒪[F]] in
/-- `New.exists_proIwahori_coe_eq_of_residue_unitriangular`, with the conditions below and on the
diagonal as one hypothesis `hM_tri`. -/
lemma exists_proIwahori_coe_eq (M : Matrix n n F) (hM_int : ∀ i j : n, v (M i j) ≤ 1)
    (hM_tri : (∀ i j : n, j < i → v (M i j) < 1) ∧ ∀ i : n, v (M i i - 1) < 1) :
    ∃ g ∈ proIwahori, g.val = M :=
  exists_proIwahori_coe_eq_of_residue_unitriangular M hM_int hM_tri.left hM_tri.right

section

omit [CompactSpace 𝒪[F]]

attribute [local simp] _root_.GRHReadable.New.residue_eq_one_iff_valuation_sub_one_lt_one
attribute [local simp] _root_.GRHReadable.New.mem_proIwahori
/-- An upper unitriangular matrix lies in `New.proIwahori` exactly when its entries above the
diagonal are integral. -/
lemma mem_proIwahori_iff_of_unitriangular (hg_tri : g ∈ unitriangular id F) :
    g ∈ proIwahori ↔ ∀ i j : n, i < j → v (g i j) ≤ 1 := by
  -- On and below the diagonal `g` agrees with the identity, so only the entries above it matter.
  have hg_one : ∀ a b : n, b ≤ a → g a b = (1 : Matrix n n F) a b := hg_tri
  rw [mem_proIwahori]
  refine ⟨fun ⟨hg_int, _⟩ i j _ ↦ hg_int i j,
    fun h_above ↦ ⟨fun i j ↦ ?_, fun i j h_lt ↦ ?_, fun i ↦ ?_⟩⟩
  · rcases lt_trichotomy i j with h_lt | rfl | h_gt
    · exact h_above i j h_lt
    · simp [hg_one i i le_rfl]
    · simp [hg_one i j h_gt.le, h_gt.ne']
  · simp [hg_one i j h_lt.le, h_lt.ne']
  · simp [hg_one i i le_rfl]

/-! ### Decompositions -/

/-! ### Conjugation by the torus and the operators `U_t` -/

end

end New

end IwahoriDefs

/-! ## Cyclic subrepresentations and smooth vectors -/

/-!
## Twisted conjugacy in the double cosets of the pro-p Iwahori subgroup

Twisted conjugacy in the double coset `K t K` (`New.iwahoriDoubleCoset`) of the pro-`p` Iwahori
subgroup `K = New.proIwahori` of `GL_N(F)`. Here `t` is diagonal and the valuations `v` of its
entries increase strictly.

* `New.exists_inv_mul_mul_map_eq_diagGL_mul`: every `g ∈ K t K` can be moved by `g ↦ k⁻¹ g σ(k)`,
  `k ∈ K`, to `t d` with `d` diagonal in `K`. Here `σ` is a continuous endomorphism of `F` that
  keeps `v` and is surjective on `GL_N(F)`; it may be the identity.
* `New.eventually_pow_mul_mem_dominantTorus`: for all large `k`, `t ^ k * s` is dominant
  (`New.dominantTorus`).
* `New.diagGL_mem_proIwahori`: a diagonal matrix lies in `K` if and only if each entry is congruent
  to `1` modulo the maximal ideal.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.LocalGlobal.LocalFormTypes
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.J_inv_eq_gradedGram _root_.GRHReadable.New.Grading.gradeOf_inl _root_.GRHReadable.New.Grading.gradeOf_inr _root_.GRHReadable.New.Grading.gradeOf_stringReversal _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.isMixedLaw_slice _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.dataInner_pairWeil _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.pairWeil_integrated_fin _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.Patching end GRHReadable.New.Patching
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local GL_N(E_w)-action on forms, parahoric types and labels at a split place

This file relates forms on a definite hermitian space `V` to the local theory of `GL_N(E_w)` at a
split place `w`. The action of `GL n (𝒪_w)` on a function on the finite adelic group is then
described through the finite group `GL n (k_w)`, in two ways: by parahoric types and by labels.

## Main definitions and results

* `New.Patching.localFormRep`: the local representation on forms. It is smooth, and the vectors
  fixed by the pro-`p` Iwahori subgroup `New.proIwahori` in the span of the translates of one form
  (`New.cyclicSpan`) are finite-dimensional; both are instances.
* `New.hasHeckePolyAt_iff_localFormRep`: the Hecke polynomial at `w` read in the local
  representation.
* `New.HasParahoricType`: `f` has a parahoric type: the parabolic subgroup with blocks `b` acts
  through characters of the determinant on all blocks but one, and on the remaining block through a
  character of the determinant times a function `F`.
* `New.HasProductLabel`: `f` has a label: the class function of `GL n (k_w)` built from a polynomial
  and characters does not kill `f` (`New.HasLabel`).
* `New.HasParahoricType.hasProductLabel`: a type gives a label.

Notions from other files:
* `New.ofSplitPlace`: For a split place w, the homomorphism GL_n(E_w) → G_f sending g to the unitary
  element with component g at w and 1 off w, w̄; `New.offPartComap` is the open subgroup of G_f
  pulled back along the map replacing the components of an element of G_f at w and w̄ by 1.
* `New.ResField`: The residue field of the completion E_w of E at the finite place w.
* `New.labelChar`: The multiplicative map sending `c` to the parabolic-induction product of the
  class functions attached to the monic irreducible factors of `c`, with multiplicity.

## Relation to the literature

Known; see `Lib.GaloisRep.LocalGlobal.LabelCompatibility` for sources.
-/

namespace New

/-!
## The local representation on forms and its Hecke polynomials

`New.IsEigenform f P` says `f ≠ 0` and `New.HasHeckePolyAt f w hw (P w)` at almost all places of
prime norm; `New.levelSpace π K` is the space of `K`-fixed vectors.
-/

section LocalTranslates

open _root_.GRHReadable.Set _root_.Set _root_.Fintype _root_.Submodule _root_.Module _root_.Module.End _root_.GRHReadable.New.Gf _root_.GRHReadable.New.Patching

variable {E n : Type _} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] {V : Space E n 1} {κ : Weight E} {w : FinPlace E} {hw : star w ≠ w}
  {x : localFormRep V κ hw}

/-- At a split place w, a form x has Hecke polynomial P if and only if, in the local
representation of GL_n(E_w) on forms, GL_n(O_w) fixes x, the j-th Hecke operator scales x by
t_j, and P = Σ (−1)^j q_w^{j(j−1)/2} t_j X^{n−j}. -/
lemma hasHeckePolyAt_iff_localFormRep {P : Polynomial ℂ} :
    HasHeckePolyAt x.val w hw P ↔
      x ∈ levelSpace (localFormRep V κ hw).ρ (localIntGL (Fin (card n)) w) ∧
      ∃ t : ℕ → ℂ,
        P = heckePoly w.q (card n) t ∧ ∀ j : ℕ, heckeGL (localFormRep V κ hw).ρ j x = t j • x := by
  -- Both sides agree after transport along the isomorphism `r` that renumbers the indices.
  let r : GL n (LocField w) ≃* GL (Fin (card n)) (LocField w) := reindexGL (equivFin n)
  have h_fixed : x ∈ levelSpace ((V.formTranslation κ).comp (ofSplitPlace hw)) (localIntGL n w) ↔
      x ∈ levelSpace (localFormRep V κ hw).ρ (localIntGL (Fin (card n)) w) := by
    simp [reindex_equiv r, r, reindex_equiv (equivFin n).symm, mem_intGL]
  -- `r` matches the maximal compact subgroups and the double cosets `basicDoubleCoset`, hence the
  -- Hecke operators, which `heckeFun_comp` transports along a surjective homomorphism.
  have h_hecke (hx : x ∈ levelSpace (localFormRep V κ hw).ρ (localIntGL (Fin (card n)) w)) (j : ℕ) :
      heckeSplit (V.formTranslation κ) hw j x = heckeGL (localFormRep V κ hw).ρ j x := by
    apply heckeFun_comp r.toMonoidHom _ hx (isHeckeFunction_basicDoubleCoset j).1 r.surjective
    · simp [r, reindex_equiv (equivFin n).symm, mem_intGL]
    · simp [r]
    · simp [r, indicator, basicDoubleCoset, reindex_equiv (equivFin n).symm]
    · simp
  rw [hasHeckePolyAt_iff, mem_sphericalAt_iff hw, h_fixed]
  refine and_congr_right fun hx ↦ ?_
  simp only [h_hecke hx]

end LocalTranslates

/-! ## Parahoric types and labels at a split place -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.QuadraticRelation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Quadratic relation and injectivity of U_t at pro-p Iwahori level

Let `ρ` be a smooth representation of `GL_N(F)`, where `F` has compact ring of integers and a
uniformiser `ϖ`. This file shows that conjugation by a monomial matrix carries one parahoric
subgroup into another. With this it proves the quadratic relation for a simple transposition.
It shows that some operator `U_t` with `t` strictly dominant is injective on the vectors fixed by
`New.proIwahori`. For an exponent, it shows that the mean over `New.proIwahori` in the defining
identity can be dropped at diagonal matrices of units and at certain monomial translates.

## Main definitions and results

* `New.quadratic_relation`: the quadratic relation for a simple transposition.
* `New.exists_iwahoriHeckeHom_injective`: some operator `U_t` with `t` strictly dominant is
  injective on the vectors fixed by `New.proIwahori`. Here `U_t = New.iwahoriHeckeHom ρ t` sends
  such a vector `x` to the mean over `New.proIwahori` of `ρ(diag t) x`.

Notions from other files:
* `New.proIwahori`: The pro-p Iwahori subgroup I₁ of GL_n(𝒪): matrices that are upper triangular
  with ones on the diagonal modulo the maximal ideal.
* `New.dominantTorus`: Dominant elements of the diagonal torus: the `t` with `v (t i) ≤ v (t j)` for
  `i ≤ j`.
* `New.IsExponent`: `l (ρ(t) (mean of x over proIwahori)) = ξ(t) l(x)` for all dominant diagonal `t`
  and all `x`.

## Relation to the literature

Known; see `Lib.LocalGL.Iwahori.SphericalExponents` for sources.
-/

/-!
## Monomial matrices and the quadratic relation

Conjugation by a monomial matrix carries one parahoric subgroup into another
(`New.conj_monomial_mem_blockParahoric`); with it the file proves the quadratic relation for a
simple transposition.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.Equiv _root_.GRHReadable.Finset _root_.Finset _root_.Equiv.Finset _root_.IsLocalRing _root_.GRHReadable.Function _root_.Function _root_.Units

attribute [local instance low] Fintype.ofFinite

variable {F W : Type*} [Field F] [Valued F ℤᵐ⁰] [AddCommGroup W] [Module ℂ W]
  {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)}
  {x : ρ} {c : ℕ → ℕ} {d : ℕ → ℕ} {g : GL (Fin N) F} {a b : Fin N} {φ : ρ →ₗ[ℂ] W}

/-- If `c j < c i` forces `j < i`, as it does for monotone `c`, then the pro-`p` Iwahori subgroup
lies in the parahoric subgroup for the blocks of `c`. -/
lemma proIwahori_le_blockParahoric {c : ℕ → ℕ} (hc : ∀ i j : ℕ, c j < c i → j < i) :
    (proIwahori : Subgroup (GL (Fin N) F)) ≤ blockParahoric c := by
  intro g hg
  -- The condition for the level function `id` implies the one for `c`, by `hc`.
  obtain ⟨h_int, h_below⟩ :=
    mem_blockParahoric.mp (mem_proIwahori_iff_blockParahoric.mp hg).left
  exact mem_blockParahoric.mpr ⟨h_int, fun i j hij ↦ h_below i j (hc i j hij)⟩

/-! ### The quadratic relation -/

end New

/-!
## Injectivity of some U_t, and invariance properties of exponents

Some `U_t` with `t` strictly dominant is injective. For an exponent, the mean over `New.proIwahori`
in its defining identity can be dropped in two cases: at diagonal matrices of units
(`New.IsExponent.apply_diagGL_unit`) and at certain monomial translates
(`New.IsExponent.apply_diagGL_apply_diagGL_mul_permGL`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.AllRanks
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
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

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] {V : Space E n 1} {κ : Weight E}
  {S : Finset (FinPlace E)} {a : V.forms κ →ₗ[ℂ] V.forms κ} {f : V.forms κ} {v w : FinPlace E}
  {t : ℕ → ℂ} {x : Isotypic V κ}

/-- The translation by an element `y` of `G_f` that is trivial at `w` commutes with every operator
`a` in the algebra generated by the translations supported at `w` and `w̄`. -/
lemma commute_of_mem_localGroupAlgebra (ha : a ∈ localGroupAlgebra w) {y : Gf E n}
    (hy : y ∈ trivialOn n {w}) :
    Commute (V.formTranslation κ y) a := by
  -- It suffices to check the generators, the translations by elements supported at `w` and `w̄`.
  refine commute_of_mem_adjoin_of_forall_mem_commute ha ?_
  rintro _ ⟨g, hg, rfl⟩
  exact (commute_supportedOn_trivialOn hg hy).symm.map (V.formTranslation κ)

/-- An operator `a` in `localGroupAlgebra v`, the algebra generated by the translations supported at
one place `v` and its conjugate, maps the isotypic space `x` into itself. -/
lemma Isotypic.map_mem (ha : a ∈ localGroupAlgebra v) (hf : f ∈ x.val) : a f ∈ x.val := by
  rw [mem_iff_eventually] at hf ⊢
  -- at a place `w` away from `v`, the operator `a` commutes with the translations supported at `w`
  filter_upwards [eventually_notMem_star_notMem 1 {v}, hf] with w hw hfw
  have h_comm (g : Gf E n) (hg : g ∈ supportedOn n {w}) :
      a (V.formTranslation κ g f) = V.formTranslation κ g (a f) := by
    have hg_off : g ∈ trivialOn n {v} := by grind [mem_supportedOn, mem_trivialOn, star_star]
    exact (LinearMap.congr_fun (commute_of_mem_localGroupAlgebra ha hg_off).eq f).symm
  -- hence it keeps the vectors fixed by `maxCompactAt n w` and the eigenspaces of the `T_{w,j}`
  refine mem_eigenformsAt_iff.mpr fun hw_split ↦ ?_
  obtain ⟨hf_sph, hf_eig⟩ := mem_eigenformsAt_iff.mp hfw hw_split
  refine ⟨?_, fun j ↦ ?_⟩
  · -- `maxCompactAt n w` is supported at `w`, so its elements commute with `a` on `f`
    simp_all [← h_comm]
  · rw [← map_heckeSplit _ _ a h_comm, hf_eig j, map_smul]

/-! ### Independence and the attached Galois representation -/

end New.Patching

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.TaylorWiles
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

/-! ### The base level and deeper levels -/

variable {V κ m} {D : BaseLevel V κ m} (L : J → FinPlace E)

namespace BaseLevel

/-- The forms of the base level, with no auxiliary places, are forms of every level `L`. -/
lemma formsOfLevel_base_le : D.formsOfLevel ![] ≤ D.formsOfLevel L := by
  -- The principal level at the places `L` lies in the level of the empty family of places.
  have h_le : (levelOf L ⊥ : Subgroup (Gf E n)) ≤ levelOf (![] : Fin 0 → FinPlace E) ⊥ :=
    -- The product of the groups over the empty family is trivial.
    fun g hg ↦ mem_levelOf.mpr
      ⟨levelOf_le_stdLevel hg, Subgroup.mem_bot.mpr (Subsingleton.elim _ _)⟩
  exact inf_le_inf_left D.forms (levelSpace_anti h_le)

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

/-! ### Operators at one place and the action of the finite groups -/

variable {D Q j}

private lemma residueRep_apply_coe (g : ∀ j : J, GL (Fin (card n)) (ResField (Q.place j)))
    (y : ↥(formsOfLevel Q.place)) :
    ((D.residueRep Q g).val y : V.forms κ) =
      D.repOff (liftResidue ((reindexResidueGL Q).toMonoidHom g)) y :=
  rfl

/-- A form of principal level at the auxiliary places has the maximal level `stdLevel` off
`D.places` and its conjugates exactly when it is fixed by the group ∏_j GL_N(k_{w_j}), N = |n|. -/
lemma mem_formsOfLevel_empty_iff_residueRep_fixed {y : ↥(formsOfLevel Q.place)} :
    ↑y ∈ D.formsOfLevel ![] ↔
      ∀ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), (D.residueRep Q g).val y = y := by
  obtain ⟨hy_Y, hy_level⟩ := Submodule.mem_inf.1 y.prop
  refine ⟨fun hy g ↦ Subtype.ext ?_, fun hy ↦ ⟨hy_Y, ?_⟩⟩
  · -- `D.residueRep Q g` acts through an element `k` of `stdLevel`, which is in the level of no
    -- places and so fixes a form of base level
    have hk_level : (liftResidue ((reindexResidueGL Q).toMonoidHom g) : Gf E n) ∈ levelOf ![] ⊥ :=
      mem_levelOf.2 ⟨(liftResidue _).prop, Subgroup.mem_bot.2 (funext nofun)⟩
    simpa [residueRep_apply_coe] using
      mem_levelSpace.1 (Submodule.mem_inf.1 hy).2 ⟨_, hk_level⟩
  · -- an element `k` of `stdLevel` acts on `y` as its reduction at the auxiliary places does
    rintro ⟨_, k, hk, rfl⟩
    have h_red : (D.residueRep Q ((reindexResidueGL Q).symm (reduceFamily Q.place k))).val y =
      D.repOff k y :=
      apply_liftResidue_eq (χ := 1) ⟨_, hy_level⟩ k ((reindexResidueGL Q).right_inv _).symm
    simpa [hy] using h_red.symm

/-- An operator at `w j` commutes with the operator of every element t of the Hecke algebra. -/
lemma localOperators.commute_heckeAction {a : integralEnd Q.place} (ha : a ∈ D.localOperators Q j)
    (t : heckeAlgebra Q.place) :
    Commute (heckeAction t) a := by
  -- test on forms `y` of one system `x`: `a` keeps these, and `heckeAction t` acts on them by a
  -- scalar
  obtain ⟨b, hb⟩ := ha
  refine Subtype.ext (formEnd_ext fun x y hy ↦ Subtype.ext ?_)
  have hby : b.val y ∈ (x : Isotypic V κ).val := Isotypic.map_mem b.prop hy
  simp [BaseLevel.heckeAction, systemAction, diagOp_apply _ x, hb, hy, hby]

/-! ### Auxiliary places off the level

In the results below, the hypothesis `hQ`, where it is assumed, says that every place `w j` is off
the base level: `w j` and its conjugate are not in `D.places`, `w j` is not above `ℓ`, and the forms
of base level in each system have its eigenvalues at `w j` (`New.Patching.BaseLevel.IsOffLevel`).
-/

/-- Let the places `w j` be off the base level. For an integral matrix `k` at `w j`, its reduction
placed at the index `j` acts on a form `y` of principal level as `k` does in the representation
`New.Patching.localFormRep` of GL_N(E_{w j}) on forms. -/
lemma residueRep_mulSingle [DecidableEq J] (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (k : localIntGL (Fin (card n)) (Q.place j)) (y : ↥(formsOfLevel Q.place)) :
    ((D.residueRep Q (Pi.mulSingle j (reduceGL k))).val y).val =
      localFormRep V κ (Q.apart.star_ne j j) k y := by
  -- `k'` is `k` with indices in `n`; `x` has component `k'` at `w j` and is `1` off `w j` and
  -- its conjugate, so `D.repOff` does not cut it
  have hk'_int : (reindexGL (equivFin n)).symm (k : GL (Fin (card n)) (LocField (Q.place j))) ∈
      localIntGL n (Q.place j) := by
    obtain ⟨m, hm⟩ := k.prop
    exact ⟨reindexGL (equivFin n).symm m, by rw [← hm]; rfl⟩
  let k' : localIntGL n (Q.place j) := ⟨(reindexGL (equivFin n)).symm k, hk'_int⟩
  let x : stdLevel E n := ⟨ofSplitPlace (Q.apart.star_ne j j) k', by simp⟩
  have x_red : reduceFamily Q.place x = reindexResidueGL Q (mulSingle j (reduceGL k)) :=
    (reduceFamily_ofSplitPlace j k').trans (Function.update_eq_iff.2 (by aesop))
  obtain ⟨h_w_notMem, h_star_w_notMem, -, -⟩ := hQ j
  have x_off : (x : Gf E n) ∈ trivialOn n D.places :=
    supportedOn_compl.le (supportedOn_mono (by simp [h_w_notMem, h_star_w_notMem])
      (ofSplitPlace_mem_supportedOn _ _))
  calc _ = D.repOff x y :=
        apply_liftResidue_eq (χ := 1) ⟨_, (Submodule.mem_inf.1 y.prop).2⟩ x x_red
    _ = V.formTranslation κ x y := by rw [repOff_eq_of_mem_trivialOn _ x_off]

/-- Let the places `w j` be off the base level. An element `g` of GL_N(k_{w j}), placed at the
index `j`, acts by an operator at `w j`. -/
lemma residueRep_mem_localOperators [DecidableEq J] (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (g : GL (Fin (card n)) (ResField (Q.place j))) :
    D.residueRep Q (Pi.mulSingle j g) ∈ D.localOperators Q j := by
  -- `g` is the reduction of an integral `k`, and acts as the translation by `k` at `w j`
  obtain ⟨k, rfl⟩ := reduceGL_surjective g
  exact ⟨⟨localFormRep V κ (Q.apart.star_ne j j) k, subset_adjoin ⟨_, by simp, rfl⟩⟩,
    residueRep_mulSingle hQ k⟩

end New.Patching.BaseLevel

end AuxPlaceOperators

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.HeckeDegrees
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_levelSpace_smoothFormRep _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Iwahori degrees, partial Hecke sums and Satake's formula

Let `F` be the completion at `w`, with ring of integers `𝒪`, uniformiser `ϖ` and residue field of
order `q`, and let `K0 = New.proIwahori` be the pro-`p` Iwahori subgroup of `GL_N(𝒪)`. An exponent
is a linear form that is an eigenform for the torus character
`New.torusChar θ = ∏ θ_i(t_i) |t_i| ^ (N - 1 - i)`. This file computes the Hecke operator of a
dominant double coset `K0 t K0` on `K0`-fixed vectors by counting its cosets. It defines partial
Hecke operators as sums over the `g` in `New.basicDoubleCoset` (`ϖ 𝒪^N ⊆ g 𝒪^N ⊆ 𝒪^N`,
colength `j`) whose lattice contains the first `r` basis vectors. A count of hyperplanes over the
residue field relates `r` and `r + 1` and gives Satake's formula for the eigenvalue on an exponent.
It also proves a duality of lattices for these operators.

## Main definitions and results

* `New.heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul`: the operator of a dominant double coset
  `K t K` (`K = proIwahori`) on `K`-fixed vectors, through the number `New.iwahoriDegree t` of its
  cosets.
* `New.partialCosets`, `New.partialHecke`: the lattices that contain the first `r` basis vectors,
  and the sum over them. It is the `j`-th Hecke operator for `r = 0`, and `0` for `r = N`, `0 < j`.
* `New.echelonRows`, `New.card_echelonRows_mem_residueKer`: the rows `(0, …, 0, 1, *, …, *)` over
  the residue field, and how many of them kill a lattice.
* `New.partialHecke_hyperplane_count`: a count of hyperplanes that relates `r` and `r + 1`.
* `New.IsExponent.apply_partialHecke`: Satake's formula for the eigenvalue on an exponent, by
  descent in `r`.

Notions from other files:
* `New.dominantTorus`: The diagonal t with `v (t i) ≤ v (t j)` for i ≤ j.
* `New.blockParahoric`: For a level function b on the indices, the g in GL_N(𝒪) with g_ij in the
  maximal ideal whenever b(j) < b(i).
* `New.IsExponent`: For a character ξ of the torus, the linear form l satisfies l(ρ(t) · mean of x
  over K0) = ξ(t) l(x) for all x and all dominant t.
* `New.heckeCoset`: The Hecke operator of the double coset KgK: the sum of ρ(h) over chosen
  representatives h of the cosets hK in KgK.
* `New.compactMean`: The mean of ρ(h)x over h in a compact subgroup H, for a smooth ρ.

## Relation to the literature

Known; see `Lib.LocalGL.Iwahori.SphericalExponents` for sources.
-/

noncomputable section

section HeckeCounts

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.WithZero _root_.Valued _root_.GRHReadable.Finset _root_.Finset _root_.DoubleCoset _root_.GRHReadable.Ideal _root_.Ideal _root_.Pi _root_.Finset.Pi _root_.Fin _root_.Matrix.Fin _root_.Quotient _root_.Module.Quotient _root_.Ideal.Quotient _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Function.HasFiniteSupport

namespace New

variable {E V : Type*} [Field E] [NumberField E] {w : FinPlace E} [AddCommGroup V] [Module ℂ V]
  {N j : ℕ} {ρ : Representation ℂ (GL (Fin N) (LocField w)) V} {ϖ : (LocField w)ˣ}
  {g k : GL (Fin N) (LocField w)} {m : ℕ} {x : V} (r : Fin N)

/-! ### Double cosets of the pro-`p` Iwahori subgroup -/

attribute [local simp] WithZero.exp_neg

/-- Multiplying on the left by an upper unitriangular `u` keeps the difference of the entries
`(i, l)` of two matrices whose columns `l` agree below row `i`. -/
lemma mul_apply_sub_mul_apply_of_unitriangular {u : GL (Fin N) (LocField w)}
    (hu : u ∈ unitriangular id (LocField w)) {A B : Matrix (Fin N) (Fin N) (LocField w)}
    {i l : Fin N} (h_below : ∀ a : Fin N, i < a → A a l = B a l) :
    (u.val * A) i l - (u.val * B) i l = A i l - B i l := by
  have h_entry (a : Fin N) (ha : a ≤ i) :
      u.val i a = (1 : Matrix (Fin N) (Fin N) (LocField w)) i a :=
    mem_agreeWithOneOn.mp hu i a ha
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib, sum_eq_single i _ (by simp)]
  · simp [h_entry i le_rfl]
  · intro a _ ha
    obtain ha | ha := ha.lt_or_gt
    · simp [h_entry a ha.le, ha.ne']
    · simp [h_below a ha]

/-- Let `t` be a torus element and `x` be fixed by `K = proIwahori`. If the `r c * t`, for `c` in a
finite type `C` and `r c ∈ K`, represent each coset of `K t K / K` exactly once, then the operator
of the double coset `K t K` sends `x` to `#C` times the mean over `K` of `ρ t x`. -/
private lemma heckeFun_iwahoriDoubleCoset_eq_card_smul [IsSmoothRep ρ] {t : Fin N → (LocField w)ˣ}
    {C : Type*} [Fintype C] {r : C → GL (Fin N) (LocField w)} (hr_mem : ∀ c : C, r c ∈ proIwahori)
    (h_unique : ∀ k ∈ proIwahori, ∃! c : C, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori)
    (hx : x ∈ levelSpace ρ proIwahori) :
    heckeFun ρ proIwahori ((iwahoriDoubleCoset t).indicator 1) x =
      (Fintype.card C : ℂ) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  set f : GL (Fin N) (LocField w) → ℂ := (iwahoriDoubleCoset t).indicator 1
  have hf : IsHeckeFunction proIwahori f := isHeckeFunction_doubleCoset isOpen_proIwahori (diagGL t)
  -- The `r c * t` represent the cosets of the double coset, each once.
  have h_distinct : Set.InjOn
      (fun c ↦ (↑(r c * diagGL t) : GL (Fin N) (LocField w) ⧸ proIwahori)) (univ : Finset C) :=
    fun c _ d _ hcd ↦
      (h_unique (r c) (hr_mem c)).unique (by simp [one_mem]) (QuotientGroup.eq.mp hcd)
  have h_cover (g : GL (Fin N) (LocField w)) (hg : f g ≠ 0) :
      ∃ c ∈ (univ : Finset C), (↑(r c * diagGL t) : GL (Fin N) (LocField w) ⧸ proIwahori) = g := by
    obtain ⟨k, hk, l, hl, rfl⟩ : ∃ k ∈ proIwahori, ∃ l ∈ proIwahori, g = k * diagGL t * l :=
      mem_doubleCoset.mp (Set.mem_of_indicator_ne_zero hg)
    obtain ⟨c, hc, -⟩ := h_unique k hk
    exact ⟨c, mem_univ c,
      (QuotientGroup.eq.mpr hc).symm.trans (QuotientGroup.mk_mul_of_mem _ hl).symm⟩
  have hf_one (c : C) : f (r c * diagGL t) = 1 :=
    Set.indicator_of_mem (mem_doubleCoset.mpr ⟨r c, hr_mem c, 1, one_mem _, (mul_one _).symm⟩) 1
  have h_sum : heckeFun ρ proIwahori f x = ∑ c : C, ρ (r c) (ρ (diagGL t) x) := by
    rw [(heckeFun_eq_sum (fun g k ↦ (hf.right g k.val k.prop).left) hx h_distinct h_cover).2]
    simp [hf_one]
  -- The left side is fixed by `K`, so it equals its mean.
  calc heckeFun ρ proIwahori f x
      = compactMean ρ proIwahori (heckeFun ρ proIwahori f x) :=
        (compactMean_eq_self _ (hf.heckeFun_mem hx)).symm
    _ = ∑ _c : C, compactMean ρ proIwahori (ρ (diagGL t) x) := by
        simp [h_sum, map_sum, compactMean_apply (hr_mem _)]
    _ = (Fintype.card C : ℂ) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
        simp [Nat.cast_smul_eq_nsmul]

/-- Let `t` be dominant, and let `r c ∈ K = proIwahori` have the matrix `unitriangularOfClasses c`
for each family `c` of classes. Then for each `k ∈ K` exactly one `c` has `(k t)⁻¹ (r c t) ∈ K`: the
cosets `r c * t * K` are those of the double coset `K t K`, each once. -/
private lemma existsUnique_inv_mul_mem_proIwahori {t : Fin N → (LocField w)ˣ}
    (ht : t ∈ dominantTorus) [Finite (UnitriangularClasses t ht)]
    {r : UnitriangularClasses t ht → GL (Fin N) (LocField w)}
    (hr_mem : ∀ c : UnitriangularClasses t ht, r c ∈ proIwahori)
    (hr : ∀ c : UnitriangularClasses t ht, (r c).val = unitriangularOfClasses c)
    (hr_tri : ∀ c : UnitriangularClasses t ht, r c ∈ unitriangular id (LocField w))
    {k : GL (Fin N) (LocField w)} (hk : k ∈ proIwahori) :
    ∃! c : UnitriangularClasses t ht, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori := by
  -- Replace `k` by an upper unitriangular `u` with `k t K = u t K`, and let `Ψ c` be the classes
  -- of the entries of `u⁻¹ * r c` above the diagonal.
  obtain ⟨u, ⟨hu_tri, hu_mem⟩, huk⟩ : ∃ u ∈ unitriangular id (LocField w) ⊓ proIwahori,
      (diagGL t)⁻¹ * (u⁻¹ * k) * diagGL t ∈ proIwahori :=
    exists_unipotent_conj_mem_proIwahori ht hk
  have h_entry_int (c : UnitriangularClasses t ht) (p : {p : Fin N × Fin N // p.fst < p.snd}) :
      (u⁻¹ * r c).val p.val.fst p.val.snd ∈ 𝒪[LocField w] :=
    (mem_proIwahori.mp (proIwahori.mul_mem (inv_mem hu_mem) (hr_mem c))).left _ _
  let Ψ (c : UnitriangularClasses t ht) : UnitriangularClasses t ht := fun p ↦
    Ideal.Quotient.mk _ ⟨(u⁻¹ * r c).val p.val.fst p.val.snd, h_entry_int c p⟩
  have h_iff (c : UnitriangularClasses t ht) :
      (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori ↔ Ψ c = 0 := by
    have h_conj_tri : (diagGL t)⁻¹ * (u⁻¹ * r c * diagGL t) ∈ unitriangular id (LocField w) := by
      rw [← mul_assoc]
      exact conj_mem_unitriangular (blockTriangular_diagonal _)
        (mul_mem (inv_mem hu_tri) (hr_tri c))
    rw [← mul_mem_cancel_left huk]
    -- Conjugation by `t` divides the entry `(i, j)` by `t i / t j`.
    simp only [mul_assoc, _root_.mul_inv_rev, mul_inv_cancel_left]
    rw [← mul_assoc u⁻¹, mem_proIwahori_iff_of_unitriangular h_conj_tri]
    simp [Ψ, UnitriangularClasses, funext_iff, Quotient.eq_zero_iff_dvd, diagGL, inv_mul_le_iff₀,
      le_div_iff₀, zero_lt_iff, (Valuation.integer.integers v).dvd_iff_le,
      Algebra.algebraMap_ofSubsemiring_apply]
  -- `Ψ` is injective: in each column compare the entries from the bottom up.
  have h_inj : Ψ.Injective := by
    refine fun c d hcd ↦ funext fun ⟨(i, j), hij⟩ ↦ ?_
    induction i using WellFoundedGT.induction with | ind i ih =>
    have h_below (a : Fin N) (ha : i < a) : (r c).val a j = (r d).val a j := by
      by_cases haj : a < j
      · simp [hr, unitriangularOfClasses, haj, ih a ha haj]
      · simp [hr, unitriangularOfClasses, haj]
    have h_sub : (r c).val i j - (r d).val i j = (u⁻¹ * r c).val i j - (u⁻¹ * r d).val i j :=
      (mul_apply_sub_mul_apply_of_unitriangular (inv_mem hu_tri) h_below).symm
    -- The representatives of `c` and `d` at `(i, j)` differ by the difference of the entries of
    -- `u⁻¹ * r c` and `u⁻¹ * r d`, which lies in the ideal as `Ψ c = Ψ d`.
    have h_out : (c ⟨(i, j), hij⟩).out - (d ⟨(i, j), hij⟩).out =
        ⟨(u⁻¹ * r c).val i j, h_entry_int c ⟨(i, j), hij⟩⟩ -
          ⟨(u⁻¹ * r d).val i j, h_entry_int d ⟨(i, j), hij⟩⟩ := by
      apply Subtype.ext
      simpa [hr, unitriangularOfClasses, show i < j from hij] using h_sub
    refine Quotient.out_equiv_out.mp ((Submodule.quotientRel_def _).mpr ?_)
    rw [h_out]
    exact Ideal.Quotient.eq.mp (congrFun hcd ⟨(i, j), hij⟩)
  exact (existsUnique_congr h_iff).mpr (h_inj.bijective_of_finite.existsUnique 0)

/-- Let `K = proIwahori` be the pro-`p` Iwahori subgroup (upper unitriangular modulo the maximal
ideal), `ρ` smooth, and `t` dominant (`v (t i) ≤ v (t j)` for `i ≤ j`). Then for `x` fixed by `K`,
the Hecke operator of the indicator of the double coset `K diag(t) K` sends `x` to `iwahoriDegree t`
times the mean over `K` of `ρ (diag t) x`. Here `iwahoriDegree t` is the product of `‖t j / t i‖`
over `i < j`, the number of cosets in `K t K / K`. -/
@[simp↓] lemma heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul [IsSmoothRep ρ]
    {t : Fin N → (LocField w)ˣ} (ht : t ∈ dominantTorus) (hx : x ∈ levelSpace ρ proIwahori) :
    heckeFun ρ proIwahori ((iwahoriDoubleCoset t).indicator 1) x =
      iwahoriDegree t • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  -- The cosets in `K t K / K` are those of `r c * t`, where `r c` is upper unitriangular with
  -- entries `(i, j)` running over `𝒪 / (t i / t j)`. There are `iwahoriDegree t` of them, and each
  -- contributes the same vector after the mean over `K`.
  let C : Type _ := UnitriangularClasses t ht
  have h_card : iwahoriDegree t = (Nat.card C : ℝ) := by
    -- `𝒪 / (a)` has `‖a‖⁻¹` elements.
    rw [Nat.card_pi, Nat.cast_prod]
    -- `↓` makes both rewrites fire before their subterms are simplified.
    simp [↓genIndex_eq_inv_norm, ↓← genIndex_eq_card (isOpen_integer _) (isCompact_LocInt _),
      prod_subtype _ mem_filter_univ]
  have h_card_ne : Nat.card C ≠ 0 := by
    have h_degree_ne : iwahoriDegree t ≠ 0 := by simp [prod_eq_zero_iff]
    rw [h_card] at h_degree_ne
    exact_mod_cast h_degree_ne
  have : Finite C := Nat.finite_of_card_ne_zero h_card_ne
  let : Fintype C := Fintype.ofFinite C
  -- An element `r c` of `K` with the matrix `unitriangularOfClasses c`.
  have hM_tri (c : C) : (∀ i j : Fin N, j < i → v (unitriangularOfClasses c i j) < 1) ∧
      ∀ i : Fin N, v (unitriangularOfClasses c i i - 1) < 1 := by
    simp +contextual [unitriangularOfClasses, lt_asymm, ne_of_gt]
  have h_lift (c : C) : ∃ g ∈ proIwahori, g.val = unitriangularOfClasses c :=
    exists_proIwahori_coe_eq (unitriangularOfClasses c)
      (fun i j ↦ (if h : i < j then (c ⟨(i, j), h⟩).out else diagonal 1 i j : 𝒪[LocField w]).2)
      (hM_tri c)
  choose r hr_mem hr using h_lift
  have hr_tri (c : C) : r c ∈ unitriangular id (LocField w) := by
    simp +contextual [hr, unitriangularOfClasses, not_lt_of_ge, apply_ite, Matrix.one_apply]
  have h_unique (k : GL (Fin N) (LocField w)) (hk : k ∈ proIwahori) :
      ∃! c : C, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori :=
    existsUnique_inv_mul_mem_proIwahori ht hr_mem hr hr_tri hk
  rw [heckeFun_iwahoriDoubleCoset_eq_card_smul hr_mem h_unique hx, h_card,
    Fintype.card_eq_nat_card, Complex.ofReal_natCast]

/-- For `N ≥ 1` and a uniformiser `ϖ` (`hϖ`), write `t = (ϖ, 1, …, 1)` and `K0 = proIwahori`.
Then (a) `t` is dominant; (b) on `K0`-fixed vectors the Hecke operator of `K0 t K0` is
`q ^ (N - 1)` times the mean over `K0` of `ρ t`, where `q` is the order of the residue field. -/
lemma heckeCoset_mulSingle_zero_eq (hϖ : v ϖ.val = exp (-1)) {x : V} [IsSmoothRep ρ] [NeZero N]
    (hx : x ∈ levelSpace ρ proIwahori) :
    let t : Fin N → (LocField w)ˣ := mulSingle 0 ϖ
    t ∈ dominantTorus ∧
    heckeCoset ρ proIwahori (diagGL t) x =
      (w.q : ℂ) ^ (N - 1) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  intro t
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  have h_dom : t ∈ dominantTorus := by
    simp +decide [t, dominantTorus, Monotone, hϖ, Fin.forall_fin_succ]
  -- Only the pairs `(0, j)` with `0 < j` contribute to the degree, each the factor `‖ϖ⁻¹‖ = q`.
  have h_deg : iwahoriDegree t = (w.q : ℂ) ^ n := by
    simp +decide [t, hϖ, norm_locField_eq_q_zpow, prod_filter, Fintype.prod_prod_type,
      Fin.prod_univ_succ]
  refine ⟨h_dom, ?_⟩
  rw [heckeCoset, heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul h_dom hx, h_deg,
    Nat.add_sub_cancel]

/-! ### Lattices that contain the first basis vectors -/

lemma hasFiniteCosets_partialCosets :
    HasFiniteCosets (A := ℂ) (localIntGL (Fin N) w) ((partialCosets m j).indicator 1) := by
  have h_sub : partialCosets m j ⊆ basicDoubleCoset (Fin N) w j := Set.sep_subset _ _
  refine (isHeckeFunction_basicDoubleCoset (A := ℂ) j).left.subset ?_
  -- The indicator of the smaller set vanishes wherever that of the larger one does.
  simpa using fun g hg ↦ h_sub hg

/-- For `r = 0` the condition on basis vectors is empty, and `New.partialHecke ρ 0 j` is the `j`-th
Hecke operator `New.heckeGL ρ j`. -/
lemma partialHecke_zero_eq_heckeGL : partialHecke ρ 0 j = heckeGL ρ j := by
  simp [partialHecke, partialCosets, heckeGL]

/-- Dividing row `r` by the uniformiser `ϖ` (`hϖ`): the product lies in `partialCosets (r + 1) j`
iff `g` lies in `partialCosets r (j + 1)` and row `r` of `g` vanishes modulo `ϖ`. -/
lemma inv_mul_mem_partialCosets_iff (hϖ : v ϖ.val = exp (-1)) (r : Fin N)
    (g : GL (Fin N) (LocField w)) :
    (diagGL (mulSingle r ϖ))⁻¹ * g ∈ partialCosets (r + 1) j ↔
      g ∈ partialCosets r (j + 1) ∧ g.val.map residueOrZero r = 0 := by
  simp [partialCosets, basicDoubleCoset, diagGL, apply_ite, funext_iff, hϖ, field,
    ← @lt_mul_exp_iff_le (exp 1 * _), mulSingle_apply, ite_apply, -coe_units_inv]
  -- Row `r` of the product is row `r` of `g` divided by `ϖ`: it is integral iff row `r` of `g` lies
  -- in the maximal ideal. Column `r` of the inverse gains the factor `ϖ`, the determinant `ϖ⁻¹`.
  have h_exp : (exp 1 : ℤᵐ⁰) ≤ exp 2 := exp_le_exp.mpr (by norm_num)
  grind

/-- Let `g` lie in `basicDoubleCoset (Fin N) w j`. The lattice of `g` contains the first `m` basis
vectors iff the rows that kill `g` modulo the maximal ideal vanish at the indices below `m`. -/
lemma mem_partialCosets_iff_residueKer (hg : g ∈ basicDoubleCoset (Fin N) w j) :
    g ∈ partialCosets m j ↔
      ∀ u ∈ residueKer (transposeGL g).val, ∀ i : Fin N, i.val < m → u i = 0 := by
  -- For integral `z`, `z * (gᵀ)⁻¹` is integral iff the kernel of `gᵀ` modulo the maximal ideal lies
  -- in that of `z`; take for `z` the projection to the first `m` coordinates.
  let z : Matrix (Fin N) (Fin N) (LocField w) := diagonal fun i ↦ if i.val < m then 1 else 0
  have h_integral_iff : (∀ a b : Fin N, v ((z * (transposeGL g)⁻¹.val) a b) ≤ 1) ↔
      (∀ a b : Fin N, v (z a b) ≤ 1) ∧ residueKer (transposeGL g).val ≤ residueKer z :=
    v_mul_inv_le_one_iff (transposeGL_mem_basicDoubleCoset.mpr hg)
  simpa [z, partialCosets, hg, SetLike.le_def, funext_iff, mulVec_diagonal, apply_ite,
    diagonal_apply, ite_apply, ← transpose_nonsing_inv] using h_integral_iff

/-- The rows of `echelonRows r` are those with entry `1` at `r` and `0` before it. -/
lemma mem_echelonRows {u : Fin N → ResField w} :
    u ∈ echelonRows r ↔ u r = 1 ∧ ∀ i < r, u i = 0 := by
  simp only [echelonRows, Fintype.mem_piFinset]
  refine ⟨fun hu ↦ ⟨?_, fun i hi ↦ ?_⟩, fun ⟨h_one, h_zero⟩ i ↦ ?_⟩
  · simpa using hu r
  · simpa [hi.asymm, hi.ne'] using hu i
  · obtain hi | rfl | hi := lt_trichotomy i r
    · simp [hi.asymm, hi.ne', h_zero i hi]
    · simp [h_one]
    · simp [hi]

/-- There are `q ^ (N - 1 - r)` rows `(0, …, 0, 1, *, …, *)` with the entry `1` at `r`, where `q` is
the order of the residue field. -/
lemma card_echelonRows : #(echelonRows (w := w) r) = w.q ^ r.rev.val := by
  simp [echelonRows, apply_ite card, prod_ite, card_ResField, filter_lt_eq_Ioi,
    tsub_add_eq_tsub_tsub_swap, Fintype.card_eq_nat_card]

open scoped _root_.Classical in
/-- Let `g` lie in `partialCosets r (j + 1)`: it is in the basic double coset of colength `j + 1`
and its lattice `g 𝒪^N` contains the first `r` standard basis vectors. Consider the rows `u` in
`echelonRows r` over the residue field, which are `(0, …, 0, 1, *, …, *)` with the `1` at index `r`.
The number of such `u` in the kernel of the transpose of `g` reduced modulo the maximal ideal is `0`
if `g` also lies in `partialCosets (r + 1) (j + 1)`, and `q ^ j` otherwise, where `q` is the order
of the residue field. -/
lemma card_echelonRows_mem_residueKer (hg : g ∈ partialCosets r (j + 1)) :
    #{u ∈ echelonRows r | u ∈ residueKer (transposeGL g).val} =
      if g ∈ partialCosets (r + 1) (j + 1) then 0 else w.q ^ j := by
  have hg_basic : g ∈ basicDoubleCoset (Fin N) w (j + 1) := hg.left
  have h_low : ∀ u ∈ residueKer (transposeGL g).val, ∀ i : Fin N, i.val < r → u i = 0 :=
    (mem_partialCosets_iff_residueKer hg_basic).mp hg
  rw [mem_partialCosets_iff_residueKer hg_basic]
  set L : Submodule (ResField w) (Fin N → ResField w) := residueKer (transposeGL g).val
  split_ifs with hL
  · rw [Finset.card_eq_zero, filter_eq_empty_iff]
    intro u hu huL
    simpa [hL u huL r (Nat.lt_succ_self r)] using ((mem_echelonRows r).mp hu).left
  -- The coordinate `r` is a nonzero linear form on `L`, which has dimension `j + 1`.
  let p : Dual (ResField w) L := L.dualRestrict (.proj r)
  have hp_ne : p ≠ 0 := by
    refine fun hp ↦ hL fun u hu i hi ↦ ?_
    obtain hi | hi := Nat.lt_succ_iff_lt_or_eq.mp hi
    · exact h_low u hu i hi
    · rw [Fin.ext hi]
      exact LinearMap.congr_fun hp ⟨u, hu⟩
  have h_dim_L : finrank (ResField w) L = j + 1 :=
    finrank_residueKer (transposeGL_mem_basicDoubleCoset.mpr hg_basic)
  have h_dim : finrank (ResField w) p.ker = j :=
    Nat.succ_injective ((p.finrank_ker_add_one_of_ne_zero hp_ne).trans h_dim_L)
  -- The vectors counted form the fibre of `p` over `1`, a translate of the kernel.
  have h_mem (u : L) : u.val ∈ echelonRows r ↔ u.val r = 1 :=
    (mem_echelonRows r).trans (and_iff_left (h_low u u.prop))
  have h_fibre : Nat.card (p.toAddMonoidHom ⁻¹' {1}) = w.q ^ j := by
    rw [Nat.card_congr (p.toAddMonoidHom.fiberEquivKerOfSurjective (p.surjective hp_ne) 1)]
    exact (natCard_eq_pow_finrank (K := ResField w) (V := p.ker)).trans
      (by rw [card_ResField, h_dim])
  -- `erw`: the count of the filter is that of the fibre of `p` over `1` only up to unfolding
  -- `p` and the coercions of `L`.
  erw [← card_subtype, ← Nat.subtype_card _ (p := fun u ↦ u.val r = 1) (by simpa using h_mem),
    h_fibre]

/-- If `x` is fixed by `GL_N(𝒪)` (`hx`), then `partialHecke ρ m j x` is fixed by the parahoric
subgroup whose blocks are given by the level function `i ↦ i + 1 - m` (truncated subtraction). -/
lemma partialHecke_mem_levelSpace {x : V} (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) :
    partialHecke ρ m j x ∈ levelSpace ρ (blockParahoric fun i : ℕ ↦ i + 1 - m) := by
  classical
  simp_all [partialHecke, heckeFun_mem_levelSpace hasFiniteCosets_partialCosets, Set.indicator]

/-- Every lattice of colength `0` is `𝒪^N` and contains all basis vectors, so
`partialHecke ρ m 0` fixes a vector `x` fixed by `GL_N(𝒪)`. -/
lemma partialHecke_zero_right {x : V} (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) :
    partialHecke ρ m 0 x = x := by
  -- Every `g ∈ basicDoubleCoset (Fin N) w 0` is integral with unit determinant, so `g⁻¹` is
  -- integral too.
  have h_cosets : partialCosets m 0 = basicDoubleCoset (Fin N) w 0 :=
    Set.sep_eq_self_iff_mem_true.mpr fun g ⟨hg_int, _, hg_det⟩ b a _ ↦
      (mem_intGL_iff_det.mpr ⟨hg_int, hg_det⟩).isIntMatrix_inv a b
  rw [partialHecke, h_cosets]
  exact heckeGL_zero hx

/-- Let `b` be diagonal with `ϖ` at `r` and `1` elsewhere, and for each row
`u = (0, …, 0, 1, *, …, *)` let `n u ∈ proIwahori` have row `r` equal to `u` modulo the maximal
ideal. Then the sum over these `u` of the indicator of `partialCosets (r + 1) j` at
`((n u)⁻¹ * b)⁻¹ * g` is `q ^ j` times the indicator of `partialCosets r (j + 1)` minus that of
`partialCosets (r + 1) (j + 1)`, at `g`. -/
private lemma sum_echelonRows_indicator_partialCosets_eq (hϖ : v ϖ.val = exp (-1)) (r : Fin N)
    {n : (Fin N → ResField w) → GL (Fin N) (LocField w)}
    (hn_mem : ∀ u : Fin N → ResField w, n u ∈ proIwahori)
    (hn_row : ∀ u ∈ echelonRows r, (n u).val.map residueOrZero r = u)
    (g : GL (Fin N) (LocField w)) :
    ∑ u ∈ echelonRows r,
        (partialCosets (r + 1) j).indicator 1 (((n u)⁻¹ * diagGL (mulSingle r ϖ))⁻¹ * g) =
      (w.q ^ j : ℂ) * ((partialCosets r (j + 1)).indicator 1 g -
        (partialCosets (r + 1) (j + 1)).indicator 1 g) := by
  classical
  set b : GL (Fin N) (LocField w) := diagGL (mulSingle r ϖ)
  have h_shift (g' : GL (Fin N) (LocField w)) : b⁻¹ * g' ∈ partialCosets (r + 1) j ↔
      g' ∈ partialCosets r (j + 1) ∧ g'.val.map residueOrZero r = 0 :=
    inv_mul_mem_partialCosets_iff hϖ r g'
  have hn_fix (u : Fin N → ResField w) :
      n u * g ∈ partialCosets r (j + 1) ↔ g ∈ partialCosets r (j + 1) :=
    mul_mem_partialCosets_iff.left (proIwahori_le_blockParahoric (by lia) (hn_mem u))
  by_cases hg : g ∈ partialCosets r (j + 1)
  · -- `g` is integral, as a member of `basicDoubleCoset`.
    obtain ⟨hg_int, -, -⟩ : g ∈ basicDoubleCoset (Fin N) w (j + 1) := Set.sep_subset _ _ hg
    have h_kills (u : Fin N → ResField w) (hu : u ∈ echelonRows r) :
        (n u * g).val.map residueOrZero r = 0 ↔ u ∈ residueKer (transposeGL g).val := by
      simp [map_residueOrZero_mul (hn_mem u).1.isIntMatrix hg_int, mul_apply_eq_vecMul,
        transpose_map, hn_row u hu]
    simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, Set.indicator, h_shift, hn_fix, hg,
      true_and, Pi.one_apply, sum_boole, filter_congr h_kills,
      card_echelonRows_mem_residueKer r hg]
    split_ifs <;> simp
  · have hg_succ : g ∉ partialCosets (r + 1) (j + 1) := fun ⟨h_basic, h_cols⟩ ↦
      hg ⟨h_basic, fun c a hc ↦ h_cols c a (hc.trans (Nat.lt_succ_self r))⟩
    simp [mul_assoc, h_shift, hn_fix, hg, hg_succ]

/-- The count of hyperplanes. Let `ϖ` be a uniformiser (`v ϖ = exp (-1)`), `q = w.q`, `x` a vector
fixed by `GL_N(𝒪_w)` (`localIntGL`), and `T r j = partialHecke ρ r j`, the sum of `ρ g` over the
cosets in `partialCosets r j`. Let `b` be diagonal with `ϖ` at the index `r` (counted from `0`) and
`1` elsewhere, and let the linear map `ψ` be invariant under `ρ k` for every `k` in the pro-`p`
Iwahori subgroup `proIwahori` whose off-diagonal entries vanish outside row `r`. Then
`q ^ (N - 1 - r) ψ (ρ b (T (r + 1) j x)) = ψ (q ^ j (T r (j + 1) x - T (r + 1) (j + 1) x))`. -/
lemma partialHecke_hyperplane_count_of_invariant (hϖ : v ϖ.val = exp (-1)) {x : V}
    (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) (r : Fin N) {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ψ : V →ₗ[ℂ] W}
    (hψ : ∀ k ∈ proIwahori, (∀ i ≠ r, ∀ l ≠ i, k.val i l = 0) → ∀ z : V, ψ (ρ k z) = ψ z) (j : ℕ) :
    (w.q ^ r.rev.val : ℂ) • ψ (ρ (diagGL (mulSingle r ϖ)) (partialHecke ρ (r + 1) j x)) =
      ψ ((w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x)) := by
  classical
  -- Write `q ^ (N - 1 - r) • ψ ∘ ρ b` as `ψ ∘ ∑ u, ρ ((n u)⁻¹ * b)`, where `n u ∈ proIwahori` has
  -- row `r` congruent to `u = (0, …, 0, 1, *, …, *)` and the other rows of `1`. In this sum a
  -- lattice of `partialCosets r (j + 1)` occurs once for each `u` that kills it modulo `ϖ`: never
  -- if it contains the basis vector `r`, and `q ^ j` times otherwise.
  set b : GL (Fin N) (LocField w) := diagGL (mulSingle r ϖ)
  -- `M u` is the identity matrix with row `r` replaced by representatives of `u` right of `r`.
  let M (u : Fin N → ResField w) : Matrix (Fin N) (Fin N) (LocField w) :=
    of fun i k ↦ (if k ≤ i ∨ i ≠ r then diagonal 1 i k else (u k).out : LocInt w).val
  have hM_tri (u : Fin N → ResField w) :
      (∀ i k : Fin N, k < i → v (M u i k) < 1) ∧ ∀ i : Fin N, v (M u i i - 1) < 1 := by
    simp_all [M, le_of_lt, ne_of_gt]
  have h_lift (u : Fin N → ResField w) : ∃ g ∈ proIwahori, g.val = M u :=
    exists_proIwahori_coe_eq (M u)
      (fun i k ↦ (if k ≤ i ∨ i ≠ r then diagonal 1 i k else (u k).out : LocInt w).2) (hM_tri u)
  choose n hn_mem hn_val using h_lift
  have hn_row (u : Fin N → ResField w) (hu : u ∈ echelonRows r) :
      (n u).val.map residueOrZero r = u := by
    obtain ⟨h_one, h_zero⟩ := (mem_echelonRows r).mp hu
    ext i
    simp only [hn_val, M, Matrix.map_apply, of_apply, residueOrZero_coe]
    split
    · have hi : u i = if r = i then 1 else 0 := by grind
      simp [hi, apply_ite (IsLocalRing.residue _), diagonal_apply]
    · exact (u i).out_eq
  have hψ_inv (u : Fin N → ResField w) (z : V) : ψ (ρ (n u)⁻¹ z) = ψ z := by
    have h_diag : ∀ i ≠ r, ∀ l ≠ i, (n u).val i l = 0 := by
      simp +contextual [hn_val, M, eq_comm]
    simpa using (hψ (n u) (hn_mem u) h_diag (ρ (n u)⁻¹ z)).symm
  -- The coefficient of the coset of `g` on the two sides.
  have h_coeff (g : GL (Fin N) (LocField w)) :
      ∑ u ∈ echelonRows r, (partialCosets (r + 1) j).indicator 1 (((n u)⁻¹ * b)⁻¹ * g) =
        (w.q ^ j : ℂ) * ((partialCosets r (j + 1)).indicator 1 g -
          (partialCosets (r + 1) (j + 1)).indicator 1 g) :=
    sum_echelonRows_indicator_partialCosets_eq hϖ r hn_mem hn_row g
  -- `ρ y` turns the operator of a function `f` into that of `g ↦ f (y⁻¹ * g)`.
  have h_translate (y : GL (Fin N) (LocField w)) :
      heckeFun ρ (localIntGL (Fin N) w) (fun g ↦ (partialCosets (r + 1) j).indicator 1 (y⁻¹ * g)) x
        =
        ρ y (heckeFun ρ (localIntGL (Fin N) w) ((partialCosets (r + 1) j).indicator 1) x) :=
    heckeFun_comp_inv_mul hasFiniteCosets_partialCosets (by simp [Set.indicator]) hx y
  have h_finite (y : GL (Fin N) (LocField w)) : HasFiniteCosets (localIntGL (Fin N) w)
      (fun g ↦ (partialCosets (r + 1) j).indicator (1 : GL (Fin N) (LocField w) → ℂ) (y⁻¹ * g)) :=
    hasFiniteCosets_partialCosets.comp_inv_mul (by simp [Set.indicator]) y
  have h_sum : ∑ u ∈ echelonRows r, ρ ((n u)⁻¹ * b) (partialHecke ρ (r + 1) j x) =
      (w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x) := by
    -- Write both sides as sums over cosets and compare coefficients.
    unfold partialHecke
    -- Each `ρ ((n u)⁻¹ * b)` moves into the operator, as a left translate of the function.
    simp only [← h_translate]
    -- Both sides become one sum over cosets, each term a coefficient times `ρ g`.
    simp only [heckeFun, ← LinearMap.sum_apply, ← LinearMap.sub_apply,
      ← LinearMap.smul_apply, ← finsum_sum_comm, smul_finsum, ← finsum_sub_distrib,
      fun_smul_left hasFiniteCosets_partialCosets, fun_smul_left (h_finite _), implies_true,
      ← sum_smul]
    congr with g
    rw [h_coeff, mul_smul, sub_smul]
  -- `ψ` does not see `(n u)⁻¹`, and there are `q ^ (N - 1 - r)` rows `u`.
  rw [← h_sum]
  simp [hψ_inv, card_echelonRows, ← Nat.cast_smul_eq_nsmul ℂ]

/-! ### The hyperplane count, Satake's formula and the duality of lattices -/

/-- The count of hyperplanes of `partialHecke_hyperplane_count_of_invariant`, for `ψ` invariant
under `ρ k⁻¹` whenever `k⁻¹ ∈ proIwahori` and `k` has no off-diagonal entry outside row `r`. Write
`T r j` for `partialHecke ρ r j` and `b` for the diagonal matrix with `ϖ` at `r` and `1` elsewhere:
`q ^ (N - 1 - r) ψ (ρ b (T (r + 1) j x)) = ψ (q ^ j (T r (j + 1) x - T (r + 1) (j + 1) x))`. -/
lemma partialHecke_hyperplane_count (hϖ : v ϖ.val = exp (-1)) {x : V}
    (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) (r : Fin N) {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ψ : V →ₗ[ℂ] W}
    (hψ : ∀ k : GL (Fin N) (LocField w), (∀ i ≠ r, ∀ l ≠ i, k.val i l = 0) →
      k⁻¹ ∈ proIwahori → ∀ z : V, ψ (ρ k⁻¹ z) = ψ z)
    (j : ℕ) :
    (w.q ^ r.rev.val : ℂ) • ψ (ρ (diagGL (mulSingle r ϖ)) (partialHecke ρ (r + 1) j x)) =
      ψ ((w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x)) := by
  refine partialHecke_hyperplane_count_of_invariant hϖ hx r (fun k hk h_diag z ↦ ?_) j
  -- apply the invariance to `k⁻¹ ∈ proIwahori` and the vector `ρ k z`
  simpa using (hψ k h_diag (inv_mem hk) (ρ k z)).symm

/-- Duality of lattices. Let `ϖ` be a uniformiser, `x` a vector fixed by `GL N (𝒪)`, and
`m + i + j = N`. The operator `partialHecke _ m j` of the representation `g ↦ ρ (gᵀ)⁻¹` sends `x`
to `partialHecke ρ m i x` followed by the diagonal matrix with `m` entries `1` and then `ϖ⁻¹`. -/
lemma partialHecke_dual (hϖ : v ϖ.val = exp (-1)) {m : ℕ} {x : V}
    (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) (i : ℕ) (h_sum : m + (i + j) = N) :
    partialHecke (ρ.comp invTransposeGL.toMonoidHom) m j x =
      ρ (diagGL fun a : Fin N ↦ if a.val < m then 1 else ϖ⁻¹) (partialHecke ρ m i x) := by
  classical
  set c := diagGL fun a : Fin N ↦ if a.val < m then 1 else ϖ⁻¹
  -- `g ↦ c⁻¹ * invTransposeGL g` matches the cosets of `partialCosets m j` with those of
  -- `partialCosets m i`: both conditions unfold to the same bounds on the entries of `g`, `g⁻¹` and
  -- the same valuation of `det g`.
  have dual (g : GL (Fin N) (LocField w)) :
      g ∈ partialCosets m j ↔ c⁻¹ * invTransposeGL g ∈ partialCosets m i := by
    subst h_sum
    have h_det : v g.val.det ≠ 0 := by simp [g.det_ne_zero]
    simp [c, invTransposeGL, partialCosets, basicDoubleCoset, diagGL, apply_ite, hϖ,
      Fin.prod_univ_add, field, ← g⁻¹.val_det_apply, transposeGL, ite_apply, -coe_units_inv]
    grind [le_of_lt, lt_mul_exp_iff_le one_ne_zero]
  -- The two side conditions of `heckeFun_comp` are the right invariance of the translated
  -- indicator and `dual` read on indicators.
  calc
    _ = heckeFun ρ (localIntGL (Fin N) w) (fun g ↦ (partialCosets m i).indicator 1 (c⁻¹ * g)) x :=
      heckeFun_comp _ (by simp [← mul_assoc, Set.indicator]) hx hasFiniteCosets_partialCosets
        invTransposeGL.surjective invTransposeGL_mem_intGL (fun _ ↦ rfl)
        (by simp [dual, Set.indicator_apply])
    _ = _ := heckeFun_comp_inv_mul hasFiniteCosets_partialCosets (by simp [Set.indicator]) hx c

end New

end HeckeCounts

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.SphericalChainLemma
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.TestFunction.isSmoothRep_conjugate _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.finite_levelSpace_smoothFormRep _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_heckeGenEigenspace _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Chains of roots of the Hecke polynomial of a spherical vector

Let ρ be a smooth representation of GL_N(E_w) with an invariant scalar product B, q = `w.q` the norm
of w, and x ≠ 0 a vector fixed by GL_N(O_w) = `localIntGL` with eigenvalues t_j for the Hecke
operators `heckeGL ρ j`. Its Hecke polynomial is P = `heckePoly q N t`, where
`heckePoly q m t` = Σ_{j ≤ m} (−1)^j q^(j(j−1)/2) t_j X^(m−j).

* `New.Patching.HasRootChain`: P(dX) is (X − 1)(X − q)⋯(X − q^(t−1)) times a divisor of a given
  polynomial.
* `New.Patching.isRoot_chain_of_norm`: a root c with |c|² q^k = q^N starts a chain c, cq, …,
  cq^(k−1) of roots.
* `New.Patching.pairing_aeval_heckeCoset_eq_zero`: of a chain of roots, the operator U of diag(ϖ, 1,
  …, 1) at the level `proIwahori` sees only the top one. If P is a chain with top root c' times S,
  then x is orthogonal to (U − c') S(U) y for every y fixed by `proIwahori`.
* `New.Patching.chain_lemma`: the common source of both results, with a lower bound for the top root
  of a chain (`New.Patching.le_norm_sq_of_isRoot_of_not_isRoot_mul`).

Notions from other files:
* `New.heckeGL`: The j-th Hecke operator on a representation π of GL_n(E_w): the action
  (`New.heckeFun`) of the indicator function of `New.basicDoubleCoset` j, for K = GL_n(O_w).
* `New.proIwahori`: The pro-p Iwahori subgroup of GL_n(O_w): matrices that are upper triangular with
  ones on the diagonal modulo the maximal ideal. `New.partialHecke ρ r m x` is a partial Hecke sum
  of translates of x, with `partialHecke ρ 0 m x = heckeGL ρ m x` and `partialHecke ρ r 0 x = x`.

## Relation to the literature

Known result: the Satake parameters of unitary unramified representations of GL_N come in chains.
Both statements follow from Tadić's classification of the unitary dual and the geometric lemma of
Bernstein and Zelevinsky. The file proves them directly, by two counts of hyperplanes: a root c with
cq not a root has |c|² ≥ q^(N−2), and with the symmetry y ↦ q^(N−1)/ȳ of the roots this gives the
chain; the same counts let the roots of a chain below the top one be cancelled one at a time.
Source: Tadić, Classification of unitary representations in irreducible representations of general
linear group (non-archimedean case), Ann. ENS 19 (1986); Bernstein, P-invariant distributions on
GL(N), LNM 1041 (1983) for the inequality at the ends of segments.
-/

open _root_.ComplexOrder _root_.GRHReadable.Finset _root_.Finset _root_.Module _root_.GRHReadable.New _root_.Pi _root_.Finset.Pi _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Valued _root_.Complex

variable {E : Type _} [Field E] [NumberField E] {w : FinPlace E} {N : ℕ} [NeZero N]
  {ρ : Rep ℂ (GL (Fin N) (LocField w))} [IsSmoothRep ρ.ρ]
  {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} {x : ρ} {P : ℂ[X]} {t : ℕ → ℂ}

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- If `U'` is adjoint to `U` on a set `S` that `U` keeps, then on `S` the conjugate of `G`,
evaluated at `U'`, is adjoint to `G (U)`. -/
lemma New.Patching.adjoint_aeval_map_starRingEnd {U U' : End ℂ ρ} (S : Set ρ)
    (adj : ∀ y ∈ S, U y ∈ S ∧ ∀ a : ρ, B (U' a) y = B a (U y)) (G : ℂ[X]) (a : ρ) :
    ∀ y ∈ S, B (aeval U' (G.map (starRingEnd ℂ)) a) y = B a (aeval U G y) := by
  induction G using recOnHorner generalizing a with
  | M0 => simp
  | MC G c _ _ ih => simp_all
  | MX G _ ih => simp_all [mul_comm]

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- Let `x` be fixed by `GL_N(O_w)` and `ϖ` a uniformiser. Then `x` is the translate by
`diag(ϖ⁻¹, …, ϖ⁻¹)` of the top partial Hecke sum `partialHecke ρ 0 N x`. -/
private lemma New.Patching.eq_apply_partialHecke_zero_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) :
    x = ρ.ρ (diagGL fun _ : Fin N ↦ ϖ⁻¹) (partialHecke ρ.ρ 0 N x) := by
  let ρ' : Representation ℂ (GL (Fin N) (LocField w)) ρ := ρ.ρ.comp invTransposeGL.toMonoidHom
  have hx' : x ∈ levelSpace ρ' (localIntGL (Fin N) w) := by simp_all [ρ']
  have h_sum : 0 + (N + 0) = N := by simp
  have h_dual :
      partialHecke ρ' 0 0 x = ρ.ρ (diagGL fun _ : Fin N ↦ ϖ⁻¹) (partialHecke ρ.ρ 0 N x) := by
    simpa [ρ'] using partialHecke_dual hϖ hx N h_sum
  rw [← h_dual, partialHecke_zero_right hx']

omit [IsSmoothRep ρ.ρ] in
/-- Let `x` be fixed by `GL_N(O_w)` and `ϖ` a uniformiser. Then `x` is the translate by
`diag(1, ϖ⁻¹, …, ϖ⁻¹)` of the top partial Hecke sum `partialHecke ρ 1 (N - 1) x`. -/
private lemma New.Patching.eq_apply_partialHecke_one_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) :
    x = ρ.ρ (diagGL fun i : Fin N ↦ if i = 0 then 1 else ϖ⁻¹)
      (partialHecke ρ.ρ 1 (N - 1) x) := by
  let ρ' : Representation ℂ (GL (Fin N) (LocField w)) ρ := ρ.ρ.comp invTransposeGL.toMonoidHom
  have hx' : x ∈ levelSpace ρ' (localIntGL (Fin N) w) := by simp_all [ρ']
  have h_sum : 1 + (N - 1 + 0) = N := by grind [NeZero.ne N]
  have h_dual : partialHecke ρ' 1 0 x =
      ρ.ρ (diagGL fun i : Fin N ↦ if i = 0 then 1 else ϖ⁻¹) (partialHecke ρ.ρ 1 (N - 1) x) := by
    simpa [ρ', Nat.lt_one_iff, Fin.val_eq_zero_iff] using partialHecke_dual hϖ hx (N - 1) h_sum
  rw [← h_dual, partialHecke_zero_right hx']

/-- Let `x` be fixed by `GL_N(O_w)`, let `ϖ` be a uniformiser (valuation `exp (-1)`), and let `a` be
the inverse of `ρ(diag(ϖ, 1, …, 1))`. Write `M(y)` for the mean of `ρ` over `proIwahori` applied to
`y`, and let `partialHecke ρ r m x` be the partial Hecke sum of `ρ g x` over the cosets in
`New.partialCosets r m`. If `1 + (i + 1 + j) = N`, the count of `New.partialHecke_hyperplane_count`,
read in the dual representation, gives `q^(N-1) • M(a (partialHecke ρ 1 (i+1) x)) = q^j • (M(a
(partialHecke ρ 0 (i+1) x)) - partialHecke ρ 1 i x)`, where `q = w.q`. -/
lemma New.Patching.compactMean_apply_inv_partialHecke_one_succ
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) {i j : ℕ} (h_sum : 1 + (i + 1 + j) = N) :
    (w.q ^ (N - 1) : ℂ) • compactMean ρ.ρ proIwahori
        (ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ (partialHecke ρ.ρ 1 (i + 1) x)) =
      (w.q ^ j : ℂ) • (compactMean ρ.ρ proIwahori
          (ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ (partialHecke ρ.ρ 0 (i + 1) x)) -
        partialHecke ρ.ρ 1 i x) := by
  let ρ' : Representation ℂ (GL (Fin N) (LocField w)) ρ := ρ.ρ.comp invTransposeGL.toMonoidHom
  have hx' : x ∈ levelSpace ρ' (localIntGL (Fin N) w) := by simp_all [ρ']
  -- `diagGL c₀` and `diagGL c₁` are the matrices of `partialHecke_dual` for `m = 0` and `m = 1`
  let c₀ (_ : Fin N) : (LocField w)ˣ := ϖ⁻¹
  let c₁ (i : Fin N) : (LocField w)ˣ := if i = 0 then 1 else ϖ⁻¹
  have single_eq : mulSingle 0 ϖ = c₀⁻¹ * c₁ := by aesop
  have dual₀ (i : ℕ) {j : ℕ} (h_sum : 0 + (i + j) = N) :
      partialHecke ρ' 0 j x = ρ.ρ (diagGL c₀) (partialHecke ρ.ρ 0 i x) := by
    simpa [ρ', c₀] using partialHecke_dual hϖ hx i h_sum
  have dual₁ (i : ℕ) {j : ℕ} (h_sum : 1 + (i + j) = N) :
      partialHecke ρ' 1 j x = ρ.ρ (diagGL c₁) (partialHecke ρ.ρ 1 i x) := by
    simpa [ρ', c₁, Nat.lt_one_iff, Fin.val_eq_zero_iff] using partialHecke_dual hϖ hx i h_sum
  -- the map `φ` is admissible because `diagGL c₁` conjugates `invTransposeGL k⁻¹` into
  -- `proIwahori`
  let φ : End ℂ ρ := compactMean ρ.ρ proIwahori * ρ.ρ (diagGL c₁⁻¹)
  have hφ (k : GL (Fin N) (LocField w)) (h_row : ∀ i ≠ (0 : Fin N), ∀ l ≠ i, k.val i l = 0)
      (hk : k⁻¹ ∈ proIwahori) (z : ρ) : φ (ρ' k⁻¹ z) = φ z := by
    have conj_mem :
        (permGL 1 * diagGL c₁)⁻¹ * invTransposeGL k⁻¹ * (permGL 1 * diagGL c₁) ∈ proIwahori := by
      obtain ⟨-, -, hk_diag⟩ := mem_proIwahori.mp (inv_mem hk)
      obtain ⟨hk_int, -⟩ := hk
      have hk_dual : invTransposeGL k⁻¹ ∈ localIntGL (Fin N) w :=
        (invTransposeGL_mem_intGL _).mpr hk_int
      refine mem_proIwahori_iff_blockParahoric.mpr
        (conj_monomial_mem_blockParahoric c₁ 1 _ (d := 0) ⟨⟨hk_dual, nofun⟩, hk_diag⟩ ?_)
      -- the valuation condition on the entries, row by row
      suffices h_log : ∀ a b : Fin N, k.val b a = 0 ∨
          ((if b = 0 then (0 : ℤ) else 1) + if b < a then 1 else 0) ≤ if a = 0 then 0 else 1 by
        simpa [c₁, invTransposeGL, transposeGL,
          apply_ite fun u : (LocField w)ˣ ↦ WithZero.log (v u.val), hϖ] using h_log
      grind
    simpa [φ, ρ'] using compactMean_apply (ρ := ρ.ρ) conj_mem (ρ.ρ (diagGL c₁⁻¹) z)
  have h_count : (w.q : ℂ) ^ (Fin.rev (0 : Fin N)).val •
        φ (ρ' (diagGL (mulSingle 0 ϖ)) (partialHecke ρ' ((0 : Fin N).val + 1) j x)) =
      φ ((w.q : ℂ) ^ j • (partialHecke ρ' (0 : Fin N).val (j + 1) x -
        partialHecke ρ' ((0 : Fin N).val + 1) (j + 1) x)) :=
    partialHecke_hyperplane_count hϖ hx' 0 hφ j
  rw [Fin.val_zero, dual₁ _ h_sum, dual₀ (i + 1) (by lia : 0 + (i + 1 + (j + 1)) = N),
    dual₁ i (by lia : 1 + (i + (j + 1)) = N)] at h_count
  have inv_diag (t : Fin N → (LocField w)ˣ) :
      invTransposeGL (diagGL t) = diagGL (t⁻¹ : Fin N → (LocField w)ˣ) :=
    Units.ext (Matrix.diagonal_transpose _)
  -- `partialHecke ρ.ρ 1 i x` is fixed by `proIwahori`, so the mean leaves it unchanged
  have h_fixed : compactMean ρ.ρ proIwahori (partialHecke ρ.ρ 1 i x) = partialHecke ρ.ρ 1 i x :=
    compactMean_eq_self _ (levelSpace_anti (proIwahori_le_blockParahoric fun _ _ h ↦ by omega)
      (partialHecke_mem_levelSpace hx))
  simpa [φ, ρ', single_eq, inv_diag, h_fixed] using h_count

omit [IsSmoothRep ρ.ρ] in
/-- Let `x` be fixed by `GL_N(O_w)` and `ϖ` a uniformiser. The inverse of `ρ(diag(ϖ, 1, …, 1))`
carries the top partial Hecke sum `partialHecke ρ 0 N x` to `partialHecke ρ 1 (N - 1) x`. -/
lemma New.Patching.apply_inv_partialHecke_zero_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) :
    ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ (partialHecke ρ.ρ 0 N x) = partialHecke ρ.ρ 1 (N - 1) x := by
  -- both sides are translates of `x`
  let c₀ (_ : Fin N) : (LocField w)ˣ := ϖ⁻¹
  let c₁ (i : Fin N) : (LocField w)ˣ := if i = 0 then 1 else ϖ⁻¹
  have single_eq : mulSingle 0 ϖ = c₀⁻¹ * c₁ := by aesop
  have h_top : ρ.ρ (diagGL c₀) (partialHecke ρ.ρ 0 N x) =
      ρ.ρ (diagGL c₁) (partialHecke ρ.ρ 1 (N - 1) x) :=
    (eq_apply_partialHecke_zero_top hx hϖ).symm.trans (eq_apply_partialHecke_one_top hx hϖ)
  simpa [single_eq, ρ.ρ.inv_apply_eq_iff] using h_top

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- Let `x` be fixed by `GL_N(O_w)` and `ϖ` a uniformiser. The top partial Hecke sum
`partialHecke ρ 0 N x` vanishes only for `x = 0`. -/
lemma New.Patching.eq_zero_of_partialHecke_zero_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1))
    (h_top : partialHecke ρ.ρ 0 N x = 0) : x = 0 := by
  rw [eq_apply_partialHecke_zero_top hx hϖ, h_top, map_zero]

variable (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) in
include hx in
/-- Let x be fixed by GL_N(O_w) (`hx`) and ϖ a uniformiser, and let a be the inverse of ρ(diag(ϖ, 1,
…, 1)). Then (a) the count of `New.partialHecke_hyperplane_count`, read in the dual representation,
gives, for i + 1 + j = N − 1, a recursion between the mean over `proIwahori` of a applied to the
partial Hecke sums `partialHecke ρ 0` and `partialHecke ρ 1`; (b) a carries `partialHecke ρ 0 N x`
to `partialHecke ρ 1 (N - 1) x`; (c) `partialHecke ρ 0 N x` vanishes only for x = 0. -/
lemma New.Patching.partialHecke_hyperplane_count_dual {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) :
    let a : ρ →ₗ[ℂ] ρ := ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹
    -- (a)
    (∀ i j : ℕ, 1 + (i + 1 + j) = N →
      (w.q ^ (N - 1) : ℂ) • compactMean ρ.ρ proIwahori (a (partialHecke ρ.ρ 1 (i + 1) x)) =
        (w.q ^ j : ℂ) •
          (compactMean ρ.ρ proIwahori (a (partialHecke ρ.ρ 0 (i + 1) x)) -
            partialHecke ρ.ρ 1 i x)) ∧
    -- (b)
    a (partialHecke ρ.ρ 0 N x) = partialHecke ρ.ρ 1 (N - 1) x ∧
    -- (c)
    (partialHecke ρ.ρ 0 N x = 0 → x = 0) := by
  intro a
  exact ⟨fun i j h_sum ↦ compactMean_apply_inv_partialHecke_one_succ hx hϖ h_sum,
    apply_inv_partialHecke_zero_top hx hϖ, eq_zero_of_partialHecke_zero_top hx hϖ⟩

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- Suppose that `P (U)` kills `y`, and that `(P / (X - c)) (U)` still kills `y` for every root
`c ≠ 0` of `P` for which `q * c` is also a root. Let `P = (∏ i < k, (d X - q ^ i)) * R`. If
`q ^ k / d` is a root of `P`, then `R (U)` kills `y`: the chain `q ^ i / d`, `i < k`, cancels. -/
lemma New.Patching.aeval_cofactor_eq_zero {U : End ℂ ρ} {y : ρ} {P : ℂ[X]} {q d : ℂ} (hq : 1 < q)
    (aeval_P : aeval U P y = 0)
    (two_roots :
      ∀ {c : ℂ} (F : ℂ[X]), (X - C c) * F = P → P.IsRoot (q * c) → c ≠ 0 → aeval U F y = 0)
    (hd : d ≠ 0) (k : ℕ) (R : ℂ[X]) (hroot : P.IsRoot (q ^ k / d))
    (hP : P = (∏ i ∈ range k, (C d * X - C (q ^ i))) * R) :
    aeval U R y = 0 := by
  induction k generalizing R with
  | zero => simpa [hP] using aeval_P
  | succ k ih =>
    simp only [prod_range_succ, mul_assoc, pow_succ', mul_div_assoc] at hP hroot
    -- `U` scales `R (U) y` by `q ^ k / d`, and the shorter product `Q` at `U` kills it.
    have h_root_k : P.IsRoot (q ^ k / d) := by simp [hP, field]
    have eigen_R : U (aeval U R y) = (d⁻¹ * q ^ k) • aeval U R y := by
      -- `-map_pow` is needed: without it the normal forms of `ih` and of the goal differ.
      simpa [sub_eq_zero, ← eq_inv_smul_iff₀ hd, smul_smul, -map_pow] using ih _ h_root_k hP
    set Q : ℂ[X] := ∏ i ∈ range k, (C d * X - C (q ^ i))
    have cancel : (X - C (q ^ k / d)) * (d • Q * R) = P :=
      Polynomial.funext fun a ↦ by simp [hP, field]
    have killed : aeval U Q (aeval U R y) = 0 := by
      simpa [hd] using two_roots _ cancel hroot (by simp [(one_pos.trans hq).ne', hd])
    -- `Q` does not vanish at that scalar, as `1 < q`.
    have eval_ne : Q.eval (d⁻¹ * q ^ k) ≠ 0 := by
      simp +contextual [Q, eval_prod, prod_eq_zero_iff, hd, sub_eq_zero,
        (pow_lt_pow_right₀ hq _).ne']
    rwa [End.aeval_apply_of_mem_apply_eq_smul eigen_R, smul_eq_zero_iff_right eval_ne] at killed

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- If `R (U)` kills every `T j` and the adjoint `U'` of `U` keeps the span of `T 0, …, T n`, then
the conjugate of `R`, evaluated at `U'`, kills `T 0`. -/
lemma New.Patching.aeval_conj_eq_zero {U U' : End ℂ ρ} {T : ℕ → ρ} {R : ℂ[X]} {n : ℕ} {a : ℂ}
    {b c : ℕ → ℂ} (hB : ∀ f ≠ (0 : ρ), 0 < B f f) (adj : ∀ y z : ρ, B (U' y) z = B y (U z))
    (kills_T : ∀ j : ℕ, aeval U R (T j) = 0) (U'_first : U' (T 0) = a • T n)
    (rec_U' : ∀ i < n, U' (T i.succ) = b i • (c i • U' (T 0) - T i)) :
    aeval U' (R.map (starRingEnd ℂ)) (T 0) = 0 := by
  have kills_span (F : ℂ[X]) : ∀ j ≤ n, aeval U R (aeval U' F (T j)) = 0 := by
    induction F using recOnHorner with
    | M0 => simp
    | MC F a _ _ ih => simp +contextual [ih, kills_T]
    | MX F _ ih =>
      rintro (_ | j) hj
      · simp [U'_first, ih]
      · simp [rec_U' j hj, U'_first, ih n, ih j (by lia)]
  -- The vector of the statement lies in that span, so it is orthogonal to itself.
  refine by_contra fun hne ↦ (hB _ hne).ne' ?_
  rw [adjoint_aeval_map_starRingEnd ⊤ (fun y _ ↦ ⟨trivial, fun z ↦ adj z y⟩) R _ _ trivial,
    kills_span _ 0 (Nat.zero_le n), map_zero]

/-- The Hecke polynomial of degree `m + 1` is `X` times that of degree `m`, plus the constant
`(-1) ^ (m + 1) * q ^ ((m + 1).choose 2) * t (m + 1)`. -/
private lemma New.Patching.heckePoly_succ (q m : ℕ) :
    heckePoly q (m + 1) t =
      X * heckePoly q m t + ((-1) ^ (m + 1) * q ^ (m + 1).choose 2 * t (m + 1)) • 1 := by
  ext k
  cases k with
  | zero => simp [coeff_one]
  | succ k => simp [coeff_one]

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- Let `U (T j) = q ^ j • (t (j + 1) • T 0 - T (j + 1))` for all `j`, and `t 0 • T 0 = T 0`. Then
the Hecke polynomial of degree `m`, evaluated at `U`, sends `T 0` to
`(-1) ^ m * q ^ (m.choose 2)` times `T m`. -/
private lemma New.Patching.aeval_heckePoly_apply (U : End ℂ ρ) (T : ℕ → ρ) {q : ℕ}
    (ht_zero : t 0 • T 0 = T 0)
    (rec_U : ∀ j : ℕ, U (T j) = (q : ℂ) ^ j • (t j.succ • T 0 - T j.succ)) (m : ℕ) :
    aeval U (heckePoly q m t) (T 0) = ((-1) ^ m * q ^ m.choose 2 : ℂ) • T m := by
  induction m with
  | zero => simpa [heckePoly] using ht_zero
  | succ m ih =>
    -- write the next polynomial by `heckePoly_succ`; `U (T m)` is given by `rec_U`
    suffices h_lin :
        ((-1) ^ m * (q : ℂ) ^ m.choose 2) • (q : ℂ) ^ m • (t (m + 1) • T 0 - T (m + 1)) +
        ((-1) ^ (m + 1) * (q : ℂ) ^ (m + m.choose 2) * t (m + 1)) • T 0 =
        ((-1) ^ (m + 1) * (q : ℂ) ^ (m + m.choose 2)) • T (m + 1) by
      simpa [heckePoly_succ, ih, rec_U, Nat.choose] using h_lin
    module

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- The action of `U'` on the quotient of a Hecke polynomial by `X - c`. Let `p m` be the Hecke
polynomial of degree `m`, with `p m (U) (T 0) = (-1) ^ m * q ^ (m.choose 2) • T m`, let
`T (n + 1) = 0`, and let `U' (T (i + 1)) = q ^ (n - i - 1) • ((t (i + 1) / q ^ n) • U' (T 0) - T i)`
for `i < n` and `U' (T 0) = q ^ n • (t (n + 1))⁻¹ • T n`, as in
`New.Patching.chain_lemma_of_adjoint`. For `m ≤ n + 1` and `c : ℂ` there is a polynomial `D` with
`(X - c) * D = p m - p m (c)` and `U' ((c • D + p m) (U) (T 0)) = (p m (q * c) / q ^ m) • U' (T 0) +
(q ^ n / q) • D (U) (T 0)`. -/
private lemma New.Patching.exists_mul_eq_sub_eval_and_apply (U U' : End ℂ ρ) (T : ℕ → ρ) {q n : ℕ}
    (q_ne : (q : ℂ) ≠ 0) (ht_last : t n.succ ≠ 0) (T_last : T (n + 1) = 0)
    (rec_U' : ∀ i < n,
      U' (T i.succ) = (q : ℂ) ^ (n - i.succ) • ((t i.succ / q ^ n) • U' (T 0) - T i))
    (U'_first : U' (T 0) = (q : ℂ) ^ n • (t n.succ)⁻¹ • T n)
    (aeval_p : ∀ m : ℕ, aeval U (heckePoly q m t) (T 0) = ((-1) ^ m * q ^ m.choose 2 : ℂ) • T m)
    (m : ℕ) (hm : m ≤ n.succ) (c : ℂ) :
    ∃ D : ℂ[X], (X - C c) * D = heckePoly q m t - C ((heckePoly q m t).eval c) ∧
      U' (aeval U (c • D + heckePoly q m t) (T 0)) =
        ((heckePoly q m t).eval (q * c) / q ^ m) • U' (T 0) +
          (q ^ n / q : ℂ) • aeval U D (T 0) := by
  induction m with
  | zero => exact ⟨0, by simp [heckePoly]⟩
  | succ m ih =>
    obtain ⟨D, hD, hU'⟩ := ih (Nat.lt_of_succ_le hm).le
    refine ⟨c • D + heckePoly q m t, ?_, ?_⟩
    · suffices h_poly : (X - C c) * (C c * D + heckePoly q m t) =
          X * heckePoly q m t - C c * C (eval c (heckePoly q m t)) by
        simpa [heckePoly_succ, smul_eq_C_mul] using h_poly
      linear_combination C c * hD
    · -- express everything by the `T j` and use the recursion for `U'`, or its end if `m = n`
      rw [map_add, LinearMap.add_apply, aeval_p]
      obtain rfl | hm : m = n ∨ m < n := by lia
      · simp [heckePoly_succ, T_last, U'_first, aeval_p, Nat.choose] at hU' ⊢
        linear_combination (norm := match_scalars <;> field) c • hU'
      · simp [heckePoly_succ, rec_U' m hm, aeval_p, Nat.choose, pow_sub₀ _ q_ne hm] at hU' ⊢
        linear_combination (norm := match_scalars <;> field) c • hU'

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- The root bound behind `New.Patching.chain_lemma_of_adjoint`. Let `B` be positive definite, `U'`
adjoint to `U`, `x ≠ 0`, `1 < q` and `a ≠ 0`. Let `z` be an eigenvector of `U` for `c` with
`c • U' z = (a / q ^ (n + 1)) • U' x + (q ^ n / q) • z` and
`c * B x z * (q ^ (n + 1) - 1) = a * B x x`. Then `q ^ (n + 1) / q ^ 2 ≤ ‖c‖ ^ 2`. -/
private lemma New.Patching.le_norm_sq_of_pairing {U U' : End ℂ ρ} {x z : ρ} {c a : ℂ} {q n : ℕ}
    (hB : ∀ f ≠ (0 : ρ), 0 < B f f) (adj : ∀ a y : ρ, B (U' a) y = B a (U y)) (hq : 1 < (q : ℂ))
    (hx_ne : x ≠ 0) (ha : a ≠ 0) (U_z : U z = c • z)
    (U'_z : c • U' z = (a / q ^ (n + 1)) • U' x + (q ^ n / q : ℂ) • z)
    (pair_x : c * B x z * (q ^ (n + 1) - 1) = a * B x x) :
    (q : ℝ) ^ n.succ / q ^ 2 ≤ ‖c‖ ^ 2 := by
  have pow_sub_pos : 0 < (q : ℂ) ^ (n + 1) - 1 := sub_pos.mpr (one_lt_pow₀ hq n.succ_ne_zero)
  have x_pos : 0 < B x x := hB x hx_ne
  -- `z ≠ 0`, as `a ≠ 0`
  have z_pos : 0 < B z z := hB z fun hz ↦ ha (by simpa [hz, x_pos.ne'] using pair_x)
  -- Pair the formula for `U' z` with `z`.
  have pair_z : (‖c‖ ^ 2 - q ^ n / q) * B z z = starRingEnd ℂ a / q ^ (n + 1) * (c * B x z) := by
    have paired : starRingEnd ℂ c * (c * B z z) =
        starRingEnd ℂ a / q ^ (n + 1) * (c * B x z) + q ^ n / q * B z z := by
      simpa [adj, U_z] using congrArg (fun y : ρ ↦ B y z) U'_z
    linear_combination paired - B z z * mul_conj' c
  have gap : (‖c‖ ^ 2 - q ^ (n + 1) / q ^ 2 : ℂ) =
      ‖a‖ ^ 2 * B x x / q ^ (n + 1) / ((q ^ (n + 1) - 1) * B z z) := by
    rw [eq_div_iff (mul_pos pow_sub_pos z_pos).ne', ← mul_conj' a]
    linear_combination (norm := field) (q ^ (n + 1) - 1) * pair_z +
      starRingEnd ℂ a / q ^ (n + 1) * pair_x
  have gap_nonneg : 0 ≤ (‖c‖ ^ 2 - q ^ (n + 1) / q ^ 2 : ℂ) := gap.ge.trans' (by positivity)
  exact real_le_real.mp (by simpa using gap_nonneg)

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- The linear algebra of the chain lemma. Let `B` be a positive definite sesquilinear form, and let
`U`, `U'` be mutually adjoint for `B`. Let `P = heckePoly q (n+1) t` with `1 < q`, `T 0 ≠ 0`,
`t 0 • T 0 = T 0` and `t (n+1) ≠ 0`, and suppose `U (T j) = q^j • (t (j+1) • T 0 - T (j+1))`, `U' (T
(i+1)) = q^(n-i-1) • ((t (i+1) / q^n) • U' (T 0) - T i)` for `i < n`,
`U' (T 0) = q^n • t (n+1)⁻¹ • T n` and `U (T n) = q^n • t (n+1) • T 0`. Then (a) every root `c` of
`P` such that `q * c` is not a root satisfies `q^(n+1) / q^2 ≤ ‖c‖^2`; and (b) if `d ≠ 0`, `q^k / d`
is a root of `P`, and `P = (∏_{i<k} (d X - q^i)) * R`, then `R` with complex-conjugated
coefficients, evaluated at `U'`, kills `T 0`. -/
lemma New.Patching.chain_lemma_of_adjoint (U U' : End ℂ ρ) (T : ℕ → ρ)
    (hB : ∀ f ≠ (0 : ρ), 0 < B f f)
    (adj : ∀ a y : ρ, B (U' a) y = B a (U y)) (adj' : ∀ a y : ρ, B (U a) y = B a (U' y)) {q n : ℕ}
    (hP_def : P = heckePoly q n.succ t) (hq : 1 < (q : ℂ)) (hT_ne : T 0 ≠ 0)
    (ht_zero : t 0 • T 0 = T 0) (ht_last : t n.succ ≠ 0)
    (rec_U : ∀ j : ℕ, U (T j) = (q : ℂ) ^ j • (t j.succ • T 0 - T j.succ))
    (rec_U' : ∀ i < n,
      U' (T i.succ) = (q : ℂ) ^ (n - i.succ) • ((t i.succ / q ^ n) • U' (T 0) - T i))
    (U'_first : U' (T 0) = (q : ℂ) ^ n • (t n.succ)⁻¹ • T n)
    (U_last : U (T n) = (q : ℂ) ^ n • t n.succ • T 0) :
    -- the top root of a chain is large
    (∀ c : ℂ, P.IsRoot c → ¬P.IsRoot (q * c) → q ^ n.succ / q ^ 2 ≤ ‖c‖ ^ 2) ∧
    -- a chain that goes on by one more root can be cancelled
    ∀ d ≠ (0 : ℂ), ∀ (k : ℕ) (R : ℂ[X]), P.IsRoot (q ^ k / d) →
      P = (∏ i ∈ range k, (C d * X - C (q ^ i : ℂ))) * R →
      aeval U' (R.map (starRingEnd ℂ)) (T 0) = 0 := by
  -- Write `x = T 0` and `p m` for the Hecke polynomial cut at degree `m`. Each `p m (U) x` is a
  -- multiple of `T m`. For a root `c` of `P`, the vector `z c = (P / (X - c))(U) x` satisfies
  -- `U (z c) = c • z c`, and the recursion for `U'` computes `U' (z c)`; pairing it with `U' x` and
  -- with `z c` gives the bound, and shows `z c = 0` when `q c` is a root too.
  have q_ne : (q : ℂ) ≠ 0 := (one_pos.trans hq).ne'
  have pow_sub_pos : 0 < (q : ℂ) ^ (n + 1) - 1 := sub_pos.mpr (one_lt_pow₀ hq n.succ_ne_zero)
  have T_last : T (n + 1) = 0 := by simpa [rec_U, q_ne] using U_last
  set x : ρ := T 0
  have aeval_p (m : ℕ) : aeval U (heckePoly q m t) x = ((-1) ^ m * q ^ m.choose 2 : ℂ) • T m :=
    aeval_heckePoly_apply U T ht_zero rec_U m
  have aeval_P : aeval U P x = 0 := by simpa [← hP_def, T_last] using aeval_p n.succ
  -- The formula for `U'` on the quotient `D c` of `P - P (c)` by `X - c`.
  have quot (c : ℂ) : ∃ D : ℂ[X], (X - C c) * D = P - C (P.eval c) ∧
      U' (aeval U (c • D + P) x) =
        (P.eval (q * c) / q ^ n.succ) • U' x + (q ^ n / q : ℂ) • aeval U D x := by
    simpa only [← hP_def] using exists_mul_eq_sub_eval_and_apply U U' T q_ne ht_last T_last rec_U'
      U'_first aeval_p n.succ le_rfl c
  choose D hD hU' using quot
  let z (c : ℂ) : ρ := aeval U (D c) x
  have U'_z (c : ℂ) :
      c • U' (z c) = (P.eval (q * c) / q ^ (n + 1)) • U' x + (q ^ n / q : ℂ) • z c := by
    simpa [aeval_P] using hU' c
  have U_z (c : ℂ) (hc : P.IsRoot c) : U (z c) = c • z c := by
    simpa [aeval_P, hc.eq_zero, sub_eq_zero] using congrArg (aeval U · x) (hD c)
  -- Pair the formula for `U' (z c)` with `U' x`, and use `U (U' x) = q ^ (2 n) x`.
  have pair_U' (y : ρ) : B (U' x) (U' y) = q ^ n * q ^ n * B x y := by
    simp [← adj', U'_first, U_last]
    field_simp [ht_last]
  have pair_x (c : ℂ) (hc : P.IsRoot c) :
      c * B x (z c) * (q ^ (n + 1) - 1) = P.eval (q * c) * B x x := by
    have paired : B (U' x) (c • U' (z c)) =
        B (U' x) ((P.eval (q * c) / q ^ (n + 1)) • U' x + (q ^ n / q : ℂ) • z c) := by rw [U'_z c]
    simp only [map_add, map_smul, pair_U', adj _ (z c), U_z c hc, smul_eq_mul] at paired
    linear_combination (norm := field) q / q ^ n * paired
  refine ⟨fun c hc hqc ↦
    -- Pair the formula for `U' (z c)` with `z c`, which is not `0` as `P (q c) ≠ 0`.
    le_norm_sq_of_pairing hB adj hq hT_ne hqc (U_z c hc) (U'_z c) (pair_x c hc), ?_⟩
  -- If `c ≠ 0` and `q c` are roots, then `U' (z c)` is a multiple of `z c`, and `z c` is
  -- orthogonal to `x`, hence to every `G (U) x`, itself included.
  have two_roots {c : ℂ} (F : ℂ[X]) (hF : (X - C c) * F = P) (hqc : P.IsRoot (q * c)) (hc : c ≠ 0) :
      aeval U F x = 0 := by
    have root : P.IsRoot c := by simp [← hF]
    obtain rfl : F = D c :=
      mul_left_cancel₀ (X_sub_C_ne_zero c) (by simp [hF, hD, root.eq_zero])
    have eigen_z : U' (z c) = c⁻¹ • (q ^ n / q : ℂ) • z c := by
      simpa [eq_inv_smul_iff₀ hc, hqc.eq_zero] using U'_z c
    have orth_x : B x (z c) = 0 := by simpa [hqc.eq_zero, hc, pow_sub_pos.ne'] using pair_x c root
    have orth (G : ℂ[X]) : B (aeval U G x) (z c) = 0 := by
      induction G using recOnHorner with
      | M0 => simp
      | MC G a _ _ ih => simp [ih, orth_x]
      | MX G _ ih => simp [← X_mul, adj', eigen_z, ih]
    exact by_contra fun hz ↦ (hB _ hz).ne' (orth _)
  intro d hd k R hroot hP
  have kills_x : aeval U R x = 0 := aeval_cofactor_eq_zero hq aeval_P two_roots hd k R hroot hP
  refine aeval_conj_eq_zero hB adj (fun j ↦ ?_) (U'_first.trans (smul_smul _ _ (T n))) rec_U'
  -- `T j` is a multiple of `p j (U) x` for the Hecke polynomial `p j` of degree `j`, and `R (U)`
  -- commutes with `p j (U)`.
  simpa [aeval_p, kills_x, q_ne] using congrArg (aeval U · x) (mul_comm R (heckePoly q j t))

/-- Let x ≠ 0 be a spherical eigenvector with Hecke polynomial P in a smooth unitary representation
of GL_N(E_w), q the norm of w, ϖ a uniformiser.
* Root bound: if P(c) = 0 and P(qc) ≠ 0, then |c|² ≥ q^(N−2), written q^N / q² to avoid subtraction.
* Orthogonality: let U be the Hecke operator of diag(ϖ, 1, …, 1) for the group `proIwahori`. If
d ≠ 0 and P(X/d) = ∏_{i ≤ k} (X − q^i) · S with S dividing R, so that c, cq, …, cq^k are roots for
c = 1/d, then x is orthogonal to ((dX − q^k) · R(dX))(U) y for every y fixed by `proIwahori`.

The root bound also follows from Tadić's classification of unitary spherical representations of
GL_N; the proof here is direct and does not use the classification. -/
lemma New.Patching.chain_lemma (hB : IsUnitary ρ.ρ B)
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w))
    (hx_ne : x ≠ 0) (hP_eq : P = heckePoly w.q N t) (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x)
    {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = WithZero.exp (-1)) :
    -- root bound: the top root of a chain is large
    (∀ c : ℂ, P.IsRoot c → ¬P.IsRoot (w.q * c) → w.q ^ N / w.q ^ 2 ≤ ‖c‖ ^ 2) ∧
    -- orthogonality to `x`, once all roots but the top one of a chain of `k + 1` are cancelled
    ∀ d ≠ (0 : ℂ), ∀ (k : ℕ) (R : ℂ[X]),
      HasRootChain P R w.q d⁻¹ (k + 1) →
      ∀ y ∈ levelSpace ρ.ρ proIwahori,
        B x
          (aeval (heckeCoset ρ.ρ proIwahori (diagGL (mulSingle 0 ϖ)))
            (((X - C (w.q ^ k : ℂ)) * R).comp (C d * X)) y) = 0 := by
  -- Apply `chain_lemma_of_adjoint` to `T j = partialHecke ρ.ρ 1 j x`, `U = u ϖ` and `U' = u ϖ⁻¹`,
  -- where `u g` is `q ^ (N - 1)` times `ρ (diag (g, 1, …, 1))` between two means over `proIwahori`.
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  let u (g : (LocField w)ˣ) : End ℂ ρ :=
    (w.q : ℂ) ^ n •
      (compactMean ρ.ρ proIwahori * ρ.ρ (diagGL (mulSingle 0 g)) * compactMean ρ.ρ proIwahori)
  let T (j : ℕ) : ρ := partialHecke ρ.ρ 1 j x
  have avg_T (j : ℕ) : compactMean ρ.ρ proIwahori (T j) = T j :=
    compactMean_eq_self _
      (levelSpace_anti (proIwahori_le_blockParahoric fun _ _ h ↦ by omega)
        (partialHecke_mem_levelSpace hx))
  have T_zero : T 0 = x := partialHecke_zero_right hx
  have avg_x : compactMean ρ.ρ proIwahori x = x := by simpa only [T_zero] using avg_T 0
  have adj (g : (LocField w)ˣ) (y z : ρ) : B (u g⁻¹ y) z = B y (u g z) := by
    simp [u, mulSingle_inv, hB.adjoint_eq_inv, hB.compactMean_adjoint]
  -- The count of hyperplanes (row `0`, tested by the mean) is the recursion for `U`.
  have rec_U (j : ℕ) : u ϖ (T j) = (w.q : ℂ) ^ j • (t j.succ • x - T j.succ) := by
    simpa [u, T, partialHecke_zero_eq_heckeGL, ht, avg_T, avg_x] using
      partialHecke_hyperplane_count hϖ hx 0 (fun _ _ ↦ compactMean_apply) j
  -- The dual count gives the recursion for `U'`, its top degree, and `t N ≠ 0`.
  obtain ⟨dual, dual_last, dual_ne⟩ := partialHecke_hyperplane_count_dual hx hϖ
  have t_last : t n.succ ≠ 0 := by simpa [partialHecke_zero_eq_heckeGL, ht, hx_ne] using dual_ne
  replace dual_last : t n.succ • ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ x = T n := by
    simpa [partialHecke_zero_eq_heckeGL, ht] using dual_last
  have rec_U' (i : ℕ) (hi : i < n) :
      u ϖ⁻¹ (T i.succ) = (w.q : ℂ) ^ (n - i.succ) • ((t i.succ / w.q ^ n) • u ϖ⁻¹ x - T i) := by
    simpa [u, T, mulSingle_inv, partialHecke_zero_eq_heckeGL, ht, avg_T, avg_x, smul_smul] using
      dual i (n - i.succ) (by lia)
  have U'_x : u ϖ⁻¹ x = (w.q : ℂ) ^ n • (t n.succ)⁻¹ • T n := by
    rw [← avg_T, ← dual_last]
    simp [u, mulSingle_inv, avg_x, t_last]
  have U_last : u ϖ (T n) = (w.q : ℂ) ^ n • t n.succ • x := by
    simp only [u, LinearMap.smul_apply, End.mul_apply, avg_T]
    simp [← dual_last, avg_x]
  have ht_zero : t 0 • x = x := by rw [← ht, heckeGL_zero hx]
  have linear := chain_lemma_of_adjoint (u ϖ) (u ϖ⁻¹) T hB.pos (adj ϖ) (adj ϖ⁻¹) hP_eq (by simp)
  rw [T_zero] at linear
  obtain ⟨root_bound, kills⟩ := linear hx_ne ht_zero t_last rec_U rec_U' U'_x U_last
  refine ⟨root_bound, ?_⟩
  rintro d hd k _ ⟨S, hS, F, rfl⟩ y hy
  have hP : P = (∏ i ∈ range (k + 1), (C d * X - C (w.q ^ i : ℂ))) * S.comp (C d * X) :=
    Polynomial.funext fun a ↦ by simpa [hd, eval_prod] using congrArg (eval (d * a)) hS
  -- On `proIwahori`-fixed vectors the Hecke operator `H` is `U`, so its adjoint is `U'`.
  set H : End ℂ ρ := heckeCoset ρ.ρ proIwahori (diagGL (mulSingle 0 ϖ))
  have hecke_adj (z : ρ) (hz : z ∈ levelSpace ρ.ρ proIwahori) :
      H z ∈ levelSpace ρ.ρ proIwahori ∧ ∀ a, B (u ϖ⁻¹ a) z = B a (H z) := by
    have hecke_z : H z = u ϖ z := by
      simp [H, u, (heckeCoset_mulSingle_zero_eq hϖ hz).right, hz]
    rw [hecke_z]
    exact ⟨by simp [u], fun a ↦ adj ϖ a z⟩
  -- The cofactor of the first `k` roots, conjugated and evaluated at `U'`, kills `x`.
  set G : ℂ[X] := (C d * X - C (w.q ^ k : ℂ)) * S.comp (C d * X)
  have h_root : P.IsRoot ((w.q : ℂ) ^ k / d) := by simp [hP, prod_range_succ, field]
  have h_factor : P = (∏ i ∈ range k, (C d * X - C (w.q ^ i : ℂ))) * G := by
    rw [hP, prod_range_succ, mul_assoc]
  have killed : aeval (u ϖ⁻¹) (G.map (starRingEnd ℂ)) x = 0 := kills d hd k G h_root h_factor
  have factor : ((X - C (w.q ^ k : ℂ)) * (S * F)).comp (C d * X) = F.comp (C d * X) * G := by
    simp [G]
    ring
  rw [factor, ← adjoint_aeval_map_starRingEnd _ hecke_adj _ x y hy]
  simp [killed]

/-- Of a chain of roots, U sees only the top root. Let x ≠ 0 be a spherical Hecke eigenvector in a
smooth unitary representation of GL_N(E_w), with Hecke polynomial P, and let U be the Hecke operator
of diag(ϖ, 1, …, 1) for the group `proIwahori`. If d ≠ 0 and P(X/d) = ∏_{i ≤ k} (X − q^i) · S with S
dividing R, then x is orthogonal to ((dX − q^k) · R(dX))(U) y for every y fixed by `proIwahori`. -/
lemma New.Patching.pairing_aeval_heckeCoset_eq_zero (hB : IsUnitary ρ.ρ B)
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) (hx_ne : x ≠ 0) (hP_eq : P = heckePoly w.q N t)
    (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) {d : ℂ} (hd : d ≠ 0) {k : ℕ} {R : ℂ[X]}
    (h_chain : HasRootChain P R w.q d⁻¹ (k + 1)) {y : ρ} (hy : y ∈ levelSpace ρ.ρ proIwahori) :
    B x (aeval (heckeCoset ρ.ρ proIwahori (diagGL (mulSingle 0 ϖ)))
      (((X - C (w.q ^ k : ℂ)) * R).comp (C d * X)) y) = 0 := by
  obtain ⟨-, orthogonal⟩ := chain_lemma hB hx hx_ne hP_eq ht hϖ
  exact orthogonal d hd k R h_chain y hy
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.OnePrime
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.SplitTameChar.tameLocalChar _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Norms, logarithms and first-order deformations of the norm

The algebra behind the family of operators at the auxiliary places. A finite group maps to a ring
`R`, and a congruence `a ≡ b` is an equality `σ a = σ b` after a ring map `σ`. The file treats the
norm `Nm` (the sum of the group elements), the coefficients of a product of first-order deformations
`Nm j + α j ∂ j` of the norms `Nm j` of the factors of a product group (the `α j` are variables
and `∂ j ∈ R`), the first entry on the stabiliser of a line in `GL_N`, and logarithms, that is,
norms weighted by a homomorphism to `ℤ/m`.

## Main definitions and results

* `New.Patching.familyCoeff`, `New.Patching.exists_empty_eq_sum_and_insert_eq_mul`: the coefficients
  of `∏ (Nm j + α j ∂ j)` and their properties.
* `New.Patching.map_top_coeff_mul_C_sub_X_mul_C_eq_zero`,
  `New.Patching.exists_map_pow_mul_family_eq_mul_norm`: this product times any multiple of
  `t - α j r` has top coefficient `≡ 0` when `Nm j t = 0` and `∂ j t ≡ Nm j r`, and suitable
  multiples of the coefficients factor through the norm.
* `New.Patching.transfer_firstEntry`: over a finite field, the transfer to `GL_N` of the first entry
  on the stabiliser of a line is the determinant.
* `New.Patching.map_cosetNorm_mul_weightedSum_mul_cosetNormInv`,
  `New.Patching.map_sub_one_mul_weightedSum_valMinAbs`,
  `New.Patching.exists_map_valMinAbs_mul_sub_one`: three congruences for logarithms.
* `New.Patching.map_valMinAbs_eq_zero_of_shift`: a map on weights that kills all differences
  `f (· - k) - f` kills the logarithm modulo `m / (2 k)`.
* `New.Patching.cosetDerivative`, `New.Patching.exists_map_nsmul_mul_sub_one_eq_sum_mul`: the
  operator `∂` built from a logarithm on a subgroup; `n ∂ (g - 1)` is congruent to a multiple of the
  norm.

Notions from other files:
* `New.LocField w`, `New.LocInt w`, `New.ResField w`: for a finite place `w` of a number field, the
  completion `E_w`, its ring of integers `O_w` and its residue field, which has `w.q` elements.
* `New.localIntGL n w`: the subgroup `GL_n(O_w)` of `GL_n(E_w)`.
-/

/-!
## Congruences, norms and the family
-/

section NormsAndFamily

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Subgroup.IsComplement _root_.MulAction _root_.Subgroup.leftTransversals _root_.ZMod

namespace New.Patching

universe u

section Norms

variable {Γ R : Type*} [Group Γ] [Fintype Γ] [Ring R] (ρ : Γ →* R) {Ψ : R} {n : ℕ}

/-- The norm `∑ ρ h` is fixed by left multiplication with `ρ g`. -/
lemma mul_sum_monoidHom (g : Γ) : ρ g * ∑ h : Γ, ρ h = ∑ h : Γ, ρ h := by
  simp only [mul_sum, ← map_mul]
  exact Equiv.sum_comp (.mulLeft g) ρ

end Norms

end New.Patching

end NormsAndFamily

/-!
## The first entry on the stabiliser of a line

The transfer of the first entry over a finite field; then the first entry and the determinant of
the reduction of an integral matrix, and the logarithm on the residue units.
-/

section LineStabiliserLog

open _root_.Valued _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Matrix.GeneralLinearGroup _root_.SpecialLinearGroup _root_.Matrix.SpecialLinearGroup

namespace New.Patching

section Residue

variable {E : Type} [Field E] [NumberField E] {w : FinPlace E}

/-- If `g ∈ GL_N(O_w)` lies in the pro-`p` Iwahori subgroup (its reduction is upper triangular with
ones on the diagonal), then the reduction has determinant `1` and first entry `1`. -/
lemma det_firstEntry_reduceGL_eq_one_of_mem_proIwahori {N : ℕ} [NeZero N] {g : localIntGL (Fin N) w}
    (hg : (g : GL (Fin N) (LocField w)) ∈ proIwahori) :
    GeneralLinearGroup.det (reduceGL g) = 1 ∧
      ∀ h_mem : reduceGL g ∈ residueLineStabilizer (ResField w) N,
        firstEntry ⟨reduceGL g, h_mem⟩ = 1 := by
  have entries : ∀ i j : Fin N, j ≤ i →
      reduceGL g i j = (1 : Matrix (Fin N) (Fin N) (ResField w)) i j :=
    (reduceGL_mem_iff_mem_residuePreimage.2 hg : reduceGL g ∈ unitriangular id (ResField w))
  exact ⟨Units.ext (det_eq_one_of_unitriangular entries),
    fun _ ↦ Units.ext ((entries 0 0 le_rfl).trans (one_apply_eq 0))⟩

end Residue

end New.Patching

end LineStabiliserLog

/-!
## Logarithms
-/

section Logarithms

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Subgroup.IsComplement _root_.MulAction _root_.Subgroup.leftTransversals _root_.ZMod

namespace New.Patching

variable {Γ R S : Type*} [Group Γ] [Fintype Γ] [Ring R] [Ring S]

variable {m : ℕ} (ρ : Γ →* R) {σ : R →+* S}

lemma weightedSum_apply (c : Γ →* Multiplicative (ZMod m)) (f : ZMod m → ℤ) :
    weightedSum ρ c f = ∑ g : Γ, f (c g).toAdd • ρ g := rfl

/-- Left multiplication by `ρ g` shifts the weight of the weighted norm `∑ f (c h) ρ h` by
`c g`. -/
lemma mul_weightedSum (c : Γ →* Multiplicative (ZMod m)) (f : ZMod m → ℤ) (g : Γ) :
    ρ g * weightedSum ρ c f = weightedSum ρ c (fun x : ZMod m ↦ f (x - (c g).toAdd)) := by
  have shift (h : Γ) :
      ρ g * f (c h).toAdd • ρ h = f ((c (g * h)).toAdd - (c g).toAdd) • ρ (g * h) := by
    rw [map_mul c, map_mul ρ, toAdd_mul, add_sub_cancel_left, mul_smul_comm]
  rw [weightedSum_apply, weightedSum_apply, mul_sum]
  exact Fintype.sum_equiv (.mulLeft g) _ _ shift

end New.Patching

end Logarithms
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.FirstOrder.TiedTraces
attribute [-instance] _root_.GRHReadable.New.Data.instFactPrimeLevelPrime _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsStdERowIndexSpaceWM _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.isStd_spaceY_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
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

namespace New.Patching.BaseLevel

set_option synthInstance.maxHeartbeats 200000

section BaseData

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν))

omit [Nonempty n] in
/-- If the auxiliary places `w j = Q.place j` are off the base level, the Hecke algebra commutes
with `D.residueRep Q`, the action of `∏ GL_n(𝔽_{w j})` on the forms of principal level. -/
lemma commute_heckeAction_residueRep (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd]
    [WeilData E] (s : D.heckeAlgebra Q.place)
      (g : ∀ j : J, GL (Fin (card n)) (ResField (Q.place j))) :
    Commute (heckeAction s) (D.residueRep Q g) := by
  -- The elements that commute with `s` form a submonoid that contains each factor.
  suffices g ∈ (Submonoid.centralizer {heckeAction s}).comap (D.residueRep Q) by
    simpa [Submonoid.mem_centralizer_iff, commute_iff_eq] using this
  refine Submonoid.pi_mem_of_mulSingle_mem g fun j ↦ ?_
  simpa [Submonoid.mem_centralizer_iff, commute_iff_eq] using
    localOperators.commute_heckeAction (residueRep_mem_localOperators hQ (g j)) s

section Parahoric

variable {Q}

/-- Let the auxiliary places be off the base level. An element `k` of the parahoric subgroup
of the line in `GL_n(E_w)`, `w = Q.place j` (blocks of sizes `1` and `n - 1`), acts on forms of
principal level through its reduction, which stabilises the line. On the left, `localFormRep` is
the action of `GL_n(E_w)` on all forms; on the right, `lineRep` is that of the stabiliser. -/
lemma localFormRep_apply_eq_lineRep (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd]
    [WeilData E] {j : J} {k : GL (Fin (card n)) (LocField (Q.place j))}
    (hk : k ∈ blockParahoric (min 1)) (y : D.formsOfLevel Q.place) :
    localFormRep V κ (Q.apart.star_ne j j) k y =
      (D.lineRep Q j ⟨reduceGL ⟨k, hk.1⟩, reduceGL_mem_residueLineStabilizer_iff.2 hk⟩).1 y :=
  (residueRep_mulSingle hQ ⟨k, hk.1⟩ y).symm

/-- Let `V` be the standard hermitian space (`IsStd`), let `E` carry Weil representation data
(`WeilData`), and let the auxiliary places be off the base level. If the elements of the stabiliser
of the line in `GL_n(𝔽_w)`, `w = Q.place j`, with first entry and determinant `1` fix a form `y` of
weight `κ`, then the pro-unipotent Iwahori subgroup `proIwahori` of `GL_n(E_w)` fixes it: `y` lies
in the space `levelSpace` of its fixed vectors for the action `localFormRep` of `GL_n(E_w)` on
forms. -/
lemma mem_levelSpace_proIwahori (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j)) [V.IsStd] [WeilData E]
    {j : J} {y : D.formsOfLevel Q.place}
    (hy : ∀ k : residueLineStabilizer (ResField (Q.place j)) (card n),
      firstEntry k = 1 → Matrix.GeneralLinearGroup.det k.1 = 1 →
      (D.lineRep Q j k).1 y = y) :
    y.1 ∈ levelSpace (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori := by
  rintro ⟨g, hg_iw⟩
  have hg : g ∈ blockParahoric (min 1) := proIwahori_le_blockParahoric (by omega) hg_iw
  obtain ⟨det_one, entry_one⟩ :=
    det_firstEntry_reduceGL_eq_one_of_mem_proIwahori (g := ⟨g, hg.1⟩) hg_iw
  have fixed : localFormRep V κ (Q.apart.star_ne j j) g y = y :=
    (localFormRep_apply_eq_lineRep hQ hg y).trans
      (congrArg Subtype.val (hy _ (entry_one _) det_one))
  simpa using fixed

end Parahoric

/-! ### The Hecke algebra: characteristic polynomials, traces and the tied relations -/

end BaseData

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type} [Field E] [CMType E]
  [Algebra E Ω] {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {V : Space E n 1} {κ : Weight E} {J : Type} [Fintype J] [DecidableEq J] {ν c : ℕ}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν)) {N : Isotypic V κ → GalRep ℓ E n}
  [V.IsStd] [WeilData E] {a : Gal(Ω/E) →* EllAdicIntegers}

section OnePlace

variable {Q} {j : J}

/-- Let the auxiliary places be off the base level and `w = Q.place j`. The norm over the stabiliser
of a line in `GL_n(𝔽_w)` (acting by `lineRep`) with weight `f ∘ P.indLine` has values fixed by the
pro-unipotent Iwahori subgroup of `GL_n(E_w)`. -/
lemma weightedSum_indLine_mem_levelSpace (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (P : Q.LocalChoice j) (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place) :
    ((weightedSum (D.lineRep Q j) P.indLine f).val y : V.forms κ) ∈
      levelSpace (localFormRep V κ (Q.apart.star_ne j j)).ρ proIwahori :=
  mem_levelSpace_proIwahori hQ fun k hk _ ↦ by
    change (D.lineRep Q j k * weightedSum (D.lineRep Q j) P.indLine f).1 y = _
    rw [mul_weightedSum]
    simp [hk]

variable {P : Q.LocalChoice j} {p : EllAdicIntegers[X]}
  {B : (ZMod (ℓ ^ ν) → ℤ) →+ D.integralEnd Q.place}

/-- Let the auxiliary places `w i = Q.place i` be off the base level (`hQ`), and let `P` be a local
choice at `w j` for an index `j`, with uniformiser `ϖ` and Frobenius element `φ`, and let `q` be the
order of the residue field at `w j`. Let `U' = B 1` be `p(Ũ)` after the norm over the stabiliser of
the line (`hB`), where `p = (X - q ^ t) H`, `Ũ = a(φ) U` and `U` is the Hecke operator of
`diag (ϖ, 1, …, 1)`, and let `U'` be made of translates at `w j` (`hB_mem`). Let `δ` be in the Hecke
algebra, and suppose that the Hecke polynomial at `w j` of every base system where `δ` does not
vanish is, after scaling by `1 / a(φ)`, a chain of `t + 1` roots `1, q, …, q ^ t` times a divisor of
`H` (`HasRootChain`). Then `δ Nm U' = 0`, where `Nm` is the sum over `∏ GL_n(𝔽_{w i})`. -/
lemma heckeAction_mul_norm_mul_eq_zero_oai (hQ : ∀ j : J, D.IsOffLevel ![] (Q.place j))
    (hB : ∀ (f : ZMod (ℓ ^ ν) → ℤ) (y : D.formsOfLevel Q.place), ((B f).val y : V.forms κ) =
      aevalHecke V κ P a p ((weightedSum (D.lineRep Q j) P.indLine f).val y))
    (hB_mem : B 1 ∈ D.localOperators Q j) {H : EllAdicIntegers[X]} {t : ℕ}
    (hp : p = (X - C ((Q.place j).q ^ t : EllAdicIntegers)) * H) (δ : D.heckeAlgebra Q.place)
    (h_chain : ∀ x : D.Eigensystem Q.place, x.val ∈ D.Eigensystem ![] → δ.val x ≠ 0 →
      HasRootChain (x.val.heckePolyAt (Q.place j)) (H.map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ (t + 1)) :
    heckeAction δ * (∑ g : (j : J) → GL (Fin (card n)) (ResField (Q.place j)), D.residueRep Q g) *
      B 1 = 0 := by
  obtain ⟨-, -, -, h_sys⟩ := hQ j
  obtain ⟨F, F_pos, F_inv⟩ := V.exists_isUnitary_formTranslation κ
  have unitary : IsUnitary (localFormRep V κ (Q.apart.star_ne j j)).ρ F :=
    ⟨F_pos, fun _ _ _ ↦ F_inv ..⟩
  -- The values of `S = Nm U'` have base level. We show that `δ S y` is orthogonal to all `δ w` with
  -- `w` of base level, hence to itself.
  let S : D.integralEnd Q.place := (∑ g, D.residueRep Q g) * B 1
  have S_base (y : D.formsOfLevel Q.place) : (S.1 y).1 ∈ D.formsOfLevel ![] := by
    refine mem_formsOfLevel_empty_iff_residueRep_fixed.2 fun g ↦ ?_
    rw [← Module.End.mul_apply, ← Subalgebra.coe_mul, ← mul_assoc, mul_sum_monoidHom]
  -- A form `w` of base level in a system where `δ` does not vanish is orthogonal to the values of
  -- `U'` by the chain lemma, and the finite groups fix it.
  have orth (x : D.Eigensystem Q.place) (hx : x.1 ∈ D.Eigensystem ![]) (hδ : δ.1 x ≠ 0)
      (w : V.forms κ) (hw : w ∈ x.1.1 ⊓ D.formsOfLevel ![]) (y : D.formsOfLevel Q.place) :
      F w (S.1 y).1 = 0 := by
    rcases eq_or_ne w 0 with rfl | w_ne
    · simp
    obtain ⟨w_sph, ev, poly_eq, w_eigen⟩ := hasHeckePolyAt_iff_localFormRep.1
      (hasHeckePolyAt_of_mem_eigenformsAt (h_sys _ hx hw) (Q.apart.star_ne j j))
    have orth_B : F w ((B 1).1 y).1 = 0 := by
      rw [hB, aevalHecke, ← aeval_map_algebraMap ℂ]
      simpa [hp, H.map_comp] using pairing_aeval_heckeCoset_eq_zero unitary w_sph w_ne poly_eq
        w_eigen P.v_ϖ (((isUnit _).map a).map _).ne_zero (h_chain x hx hδ)
        (weightedSum_indLine_mem_levelSpace hQ P 1 y)
    have term (g : ∀ j, GL (Fin (card n)) (ResField (Q.place j))) :
        F w ((D.residueRep Q g).1 ((B 1).1 y)).1 = 0 := by
      have w_fixed : ((D.residueRep Q g).1 ⟨w, formsOfLevel_base_le _ hw.2⟩).1 = w :=
        congrArg Subtype.val (mem_formsOfLevel_empty_iff_residueRep_fixed.1 hw.2 g)
      rw [← w_fixed]
      exact (F_inv ..).trans orth_B
    simp [S, term]
  have comm : Commute (heckeAction δ) S :=
    .mul_right (.sum_right _ _ _ fun g _ ↦ commute_heckeAction_residueRep Q hQ δ g)
      (localOperators.commute_heckeAction hB_mem δ)
  rw [mul_assoc]
  ext y : 3
  have orth_base :
      D.formsOfLevel ![] ≤ (F.flip ((heckeAction δ * S).1 y).1 ∘ₛₗ diagOp δ.1).ker := by
    refine formsOfLevel_le_of_eigensystem ?_
    rintro ⟨x, f, ⟨hf, hf_base⟩, hf_ne⟩ w hw
    -- The system `x` of base level, read at the auxiliary level.
    let ξ : D.Eigensystem Q.place := ⟨x, f, ⟨hf, formsOfLevel_base_le _ hf_base⟩, hf_ne⟩
    by_cases hδ : δ.1 ξ = 0
    · simp [diagOp_apply _ ξ hw.1, hδ]
    · simp [diagOp_apply _ ξ hw.1, comm.eq, orth ξ ⟨f, ⟨hf, hf_base⟩, hf_ne⟩ hδ w hw]
  by_contra δS_ne
  exact (F_pos _ δS_ne).ne' (orth_base (S_base y))

end OnePlace

end New.Patching.BaseLevel
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Patching.BaseLevel.heckeAction_mul_norm_mul_eq_zero_oai := @GRHReadable.New.Patching.BaseLevel.heckeAction_mul_norm_mul_eq_zero_oai
