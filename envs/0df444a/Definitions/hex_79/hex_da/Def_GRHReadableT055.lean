-- Prove2me | Definitions.hex_79.hex_da.Def_GRHReadableT055
-- name    : GRHReadableT055
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:19:07.53617+00:00
-- url     : https://prove2.me/theorems/79daf7ce-4b9a-5c77-b22b-4205dc3df0d0
-- title:
--   Definitions bundle GRHReadableT055 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 47 declarations of that development: 20 definitions, 5 instances and 22 theorems. The definitions and types are `GRHReadable.New.Lift.wittOfMaxIdeal`, `GRHReadable.New.Variety.PadicTest.nearZeros`, `GRHReadable.New.Variety.PadicTest.tiltNearZeros`, `GRHReadable.New.Variety.PerfectLine.tiltPointsSum`, `GRHReadable.New.Variety.almostCoeff`, `GRHReadable.New.Variety.frobModPd`, `GRHReadable.New.Variety.genericTestOver`, `GRHReadable.New.Variety.homTiltIso`, `GRHReadable.New.Variety.locConstToTilt`, `GRHReadable.New.Variety.oFlatLocConst`, `GRHReadable.New.Variety.perfectAlmostCoeff`, `GRHReadable.New.Variety.primitiveMap`, `GRHReadable.New.Variety.primitivePeriodMap`, `GRHReadable.New.Variety.unitVanishingIdeal`, `GRHReadable.New.Variety.wittIncludeRight`, `GRHReadable.New.Variety.wittLocConst`, `GRHReadable.New.Variety.wittLocConstBaseChange`, `GRHReadable.New.Variety.wittLocConstCancelIso`, `GRHReadable.New.Variety.wittLocConstToPeriodAlg`, `GRHReadable.New.Variety.wittToPeriodAlg`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.ProjectiveLine.ChernClass`, `Lib.Cohomology.ProjectiveLine.PerfectLine`, `Lib.Cohomology.ProperBaseChange.Theorem`, `Lib.General.Algebra.PerfectAlgebras`, `Lib.General.Geometry.PointsOfProperSchemes`, `Lib.PadicComparison.Crystalline.DividedPowerEnvelope`, `Lib.PadicComparison.Descent.AlmostDescent`, `Lib.PadicComparison.Descent.TestCovers`, `Lib.PadicComparison.HodgeTate.GaloisWeight`, `Lib.PadicComparison.HodgeTate.GenericFibre`, `Lib.PadicComparison.Primitive.PeriodCoefficients`, `Lib.PadicComparison.Primitive.Periods`, `Lib.PadicHodge.ArtinSchreierSequence`.
--
--   **Imports.** It imports the bundles `GRHReadableT032`, `GRHReadableT035`, `GRHReadableT038`, `GRHReadableT039` and `GRHReadableT040` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT069`, `GRHReadableT070`, `GRHReadableT071`, `GRHReadableT072`, `GRHReadableT073` and `GRHReadableT075`; the statement `GRHReadable_New_DiscreteModule_local_duality_card_dvd`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8e.hex_87.Def_GRHReadableT032
import Definitions.hex_75.hex_d6.Def_GRHReadableT035
import Definitions.hex_3a.hex_a5.Def_GRHReadableT038
import Definitions.hex_a0.hex_10.Def_GRHReadableT039
import Definitions.hex_10.hex_d5.Def_GRHReadableT040

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.ChernClass
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.projLine end GRHReadable.New.Variety.projLine
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tate module, Kummer sequence and the first Chern class of O(1) on the projective line

Let `g` be a functor from `C` to tests over a ring `A`, and let `ℓ` be a prime. The Tate module `𝕋`
of `G_m` along `g` sits in the Kummer sequence. When `A` is local and absolutely integrally closed
and `ℓ` is invertible in `A`, a section `ε` of `𝕋` makes `𝕋` act on every coefficient `M`
(`New.Variety.TorsionCoeff`: killed by `ℓ`, with Zariski descent). On the projective line `ℙ¹`, the
cocycle of `O(1)` and the Kummer class give the first Chern class `η ∈ H²(ℙ¹, 𝕋)`, and the
projective line formula `H(ℙ¹ × S) = H(S) ⊕ η H(S)` is stated as a property of a coefficient.

## Main definitions and results

* `New.Variety.shortExact_kummerSeq`: the Kummer sequence 0 → 𝕋 → Hom(ℚ, G_m) → G_m → 0 is exact.
* `New.Variety.tateGen`, `New.Variety.isCohomEquiv_tensorPoint_tateGen`: a section ε of 𝕋 such that
  S → S ⊗ 𝕋, x ↦ x ⊗ ε, is bijective on Ext(−, F) for S killed by ℓ and F with Zariski descent. Here
  A is local and absolutely integrally closed, and the prime ℓ is invertible in A
  (`New.Variety.InvertsPrime`).
* `New.Variety.TorsionCoeff.tateAction`: the class in Ext⁰(M ⊗ 𝕋, M) inverse to x ↦ x ⊗ ε; it
  commutes with all classes between coefficients (`New.Variety.TorsionCoeff.tateAction_comm`).
* `New.Variety.TorsionCoeff.mulClass`: the product y · ξ of a class y in M with a class ξ in 𝕋,
  natural in M.
* `New.Variety.etaClass`: the class `η ∈ H²(ℙ¹, 𝕋)`, the cocycle class times the Kummer class.
* `New.Variety.TorsionCoeff.etaAt`, `New.Variety.TorsionCoeff.HasLineFormula`: product with `η`;
  `H(ℙ¹ × S) = H(S) ⊕ η H(S)`.

Notions from other files:
* `New.Variety.IsTest`: a test ring A is reduced and absolutely integrally closed, and any a, b ∈ A
  admit an idempotent e with a ∣ eb and b ∣ (1 − e)a.
* `New.Variety.TestOver`: The category of tests over A: the full subcategory of commutative
  A-algebras whose underlying rings are test rings.
* `New.Variety.H`: The group Ext^n(N,F) in the category of functors from C to abelian groups.
* `New.Variety.Cocycle`: A 1-cocycle from F to G: homomorphisms D(f): F(c) → G(d) for f: c → d with
  D(gf) = G(g)D(f) + D(g)F(f). It defines an extension of F by G.

## Relation to the literature

Known; see `Lib.Cohomology.ProjectiveLine.ConstantLineFormula` and
`Lib.PadicComparison.Duality.GoodPairs` for sources.
-/

noncomputable section

namespace New.Variety

/-!
## Kummer sequence, Tate module and its action on torsion coefficients

`New.Variety.TotalH N F` is total Ext(N, F), `New.Variety.TotalH.comp` the Yoneda product in diagram
order, and `New.Variety.abTensor` the pointwise tensor product over ℤ.
-/

/-!
## The projective line, the class η and the line formula

The projective line `New.Variety.projLine` sends a ring `B` to the points `(1 + u v : v)`. Along a
ring map the chosen rows change by units, and these units form a cocycle from `ℤ[ℙ¹]` to `𝔾_m`
(`New.Variety.projLine.cocycle`), the cocycle of `O(1)`. For a coefficient `M`, the product with `η`
at a point is `New.Variety.TorsionCoeff.etaAt`; the projective line formula
(`New.Variety.TorsionCoeff.HasLineFormula`) says that `1` and `η` are a basis over the cohomology of
every `S`.

Here `g : C ⥤ TestOver A` is a functor to tests over `A`, `New.Variety.ringOf g` gives the ring of
`g c`, `New.Variety.freeAb` is `Y ↦ ℤ[Y]`, and `New.Variety.H N F n` is `Extⁿ(N, F)` of functors
`C ⥤ Ab`.
-/

section EtaProduct

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddCommGrpCat _root_.GRHReadable.CategoryTheory.Abelian _root_.CategoryTheory.Abelian _root_.GRHReadable.New.Variety.TotalH _root_.FreeAbelianGroup _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Variety.projLine

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  {g : C ⥤ TestOver A} {S : AbFunctor C} {Y : C ⥤ Type 1} (φ : C' ⥤ C)

namespace TorsionCoeff

variable [InvertsPrime A ℓ]
  (M K : TorsionCoeff g) (M' : TorsionCoeff (φ ⋙ g)) (T : TotalH (φ ⋙ K.functor) M'.functor)

/-- For `S` with flat values, the product of every class `y` from `S` to `M` with `η` at the base
point of the line is zero. -/
lemma comp_etaAt_basePt [HasFlatValues S] (y : TotalH S M.functor) :
    comp y (M.etaAt (freeAbSectionMap (basePt g))).toTotalH = 0 := by
  -- The row of the base point has a unit as first coordinate, so `η` pulls back to zero.
  have h_zero : pullbackAlong (freeAbSectionMap (basePt g)) (etaClass g).toTotalH = 0 :=
    pullbackAlong_etaClass_eq_zero_of_isUnit (sectionMap (basePt g)) fun _ _ ↦
      isUnit_unimodularRow_affinePt_iff.mpr isUnit_one
  have h_mul_zero : M.mulClass (0 : TotalH (freeAb (onePointFunctor C)) (tateModule g)) y = 0 := by
    simp [mulClass]
  -- With `ρ = 𝟙`, the product with `η` at the base point is the product with `0`.
  rw [← M.mulClass_eq_comp_etaAt
      (pullbackAlong (freeAbSectionMap (basePt g)) (etaClass g).toTotalH)
      (𝟙 (freeAb (onePointFunctor C))) pullbackAlong_id y,
    h_zero, h_mul_zero, map_zero]

end TorsionCoeff

end EtaProduct

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCovers
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesObjFunctorTypeAbFreeAb _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Adic end GRHReadable.New.Adic
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Envelope end GRHReadable.New.Variety.Envelope
namespace GRHReadable.New.Variety.HasBaseChange end GRHReadable.New.Variety.HasBaseChange
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# p-adic tests: tilts, Fontaine's map, covers by tests and flat base change

A cell is a p-complete, absolutely integrally closed valuation ring in which p is neither zero nor a
unit. A p-adic test c is a non-empty product S = `c.ProdRing` of cells over O_C. Its tilt is
S♭ = `c.TiltRing`. ξ generates the kernel of Fontaine's map θ : W(S♭) → S, and
π = `New.Variety.pFlat` is ξ mod p. The file computes the tilt and the kernel of θ for tests. For
perfect b, it identifies algebra maps b → S♭ with algebra maps O_C ⊗ W(b) → S (`wittFunctor` sends b
to W(b) over A_inf, and `algBaseChange OC` is O_C ⊗_{A_inf} –), so tilting is fully faithful on
tests. It also produces cells over primes and covers by tests, and proves flat base change for
ℤ[Y∘ι], for ι full, faithful and with covering points, when Y is affinely covered.

## Main definitions and results

* `New.Variety.PadicTest.tiltPiEquiv`, `New.Variety.PadicTest.isPerfectTorsionFree_tilt`: S♭ is the
  product of the tilts of the cells; it is perfect and has no π-torsion.
* `New.Variety.PadicTest.ker_theta`: the kernel of Fontaine's θ : W(S♭) → S is generated by ξ.
* `New.Variety.PadicTest.thetaIso`: O_C ⊗_{A_inf} W(S♭) ≅ S, naturally in the test.
* `New.Variety.homTiltIso`: for perfect `b`, algebra maps `b → c.TiltRing` correspond to algebra
  maps `O_C ⊗ W(b) → c.ProdRing` by `f ↦ θ ∘ W(f)`, naturally in the test `c`.
* `New.Variety.hasCoveringPoints_padic`: if an algebra has a point in some test, then all its points
  in tests factor through a single point.
* `New.Variety.IsAffinelyCovered.hasFlatBaseChange`, `New.Variety.hasFlatBaseChange_of_iso_reprBy`:
  ℤ[Y∘ι] has flat base change (`New.Variety.HasFlatBaseChange`: its base change maps are bijective
  in all degrees) for affinely covered Y, when ι is full, faithful and has covering points. ℤ[Y] has
  flat base change for Y isomorphic to the points of an O_C-algebra.

Notions from other files:
* `New.OC`: The ring of integers O_C of the field C_p of p-adic complex numbers.
* `New.Variety.PadicTest.algFunctor`: The functor from p-adic tests to commutative O_C-algebras
  sending a test to its product ring S with its structure map; `reprBy B` is the functor of points
  R ↦ (algebra maps B → R), and `Sigma F` is the type of pairs (c, point of `F c`).
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A).
* `New.Variety.IsAffinelyCovered`: `X` is separated and, after restriction along `ι`, covered by one
  affine: there are a `k`-algebra `B` and a point `y` of `X(B)` such that, for every object `c`,
  each point of `X(ι c)` is the image of `y` under some map `B → ι c`.

## Relation to the literature

Known result: Tilting and untilting for products of perfectoid valuation rings over O_C. Only
products of p-complete absolutely integrally closed valuation rings over O_C are treated, and such a
ring is recovered from the Witt vectors of its tilt. Tilting is fully faithful, and maps from a
perfect algebra to the tilt are maps from its untilt. Source: B. Bhatt, M. Morrow, P. Scholze,
Integral p-adic Hodge theory, Publ. Math. IHES 128 (2018), Lemma 3.10; P. Scholze, Perfectoid
spaces, Publ. Math. IHES 116 (2012), Theorem 5.2.

See also `Lib.PadicComparison.Descent.AlmostDescent` and `Lib.Cohomology.Etale.FilteredLimits`.
-/

noncomputable section

namespace New.Variety

/-!
## Tilts of tests and the kernel of Fontaine's map

* `New.Variety.PadicTest.exists_isQuotientByElem`: the quotient of S by an idempotent e ≠ 1 is again
  a test.
-/

section TestProperties

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Period _root_.CategoryTheory.ConcreteCategory _root_.Perfection _root_.WittVector _root_.RingHom

variable {p : ℕ} [ThePrime p] (c : PadicTest)

namespace PadicTest

/-- The isomorphism `thetaIso` sends `1 ⊗ x` to `θ x`. -/
lemma thetaIso_hom_one_tmul (x : (wittFunctor (WittVector p OFlat)).obj (tilt.obj c)) :
    thetaIso.hom c (1 ⊗ₜ x) = x.fontaineTheta c.ProdRing p :=
  one_smul OC _

end PadicTest

end TestProperties

/-! ## Maps into the tilt and full faithfulness of tilting -/

section TiltAdjunction

open _root_.NeZero _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.Function _root_.Function _root_.CategoryTheory.ConcreteCategory _root_.WittVector _root_.Perfection _root_.GRHReadable.New.Variety.PadicTest _root_.GRHReadable.New.Period _root_.CharP

variable {p : ℕ} [ThePrime p]

/-- For a perfect algebra `b` over the tilt `OFlat` of `OC`: algebra maps `b → c.TiltRing` over
`OFlat` correspond to algebra maps `OC ⊗ W(b) → c.ProdRing` over `OC` (tensor product over
`W(OFlat)`), naturally in the `p`-adic test `c`. The map `f` goes to the map induced by
`θ ∘ W(f)`. -/
noncomputable def homTiltIso {b : CommAlg OFlat} [PerfectRing b p] :
    tilt ⋙ reprBy b ≅ algFunctor ⋙ reprBy ((wittFunctor ⋙ algBaseChange OC) b) :=
  isoOfAppBijective
    (whiskerLeft tilt
        (pointMap (Y := wittFunctor (WittVector p OFlat) ⋙ algBaseChange OC ⋙ reprBy _) ⟨𝟙 _⟩) ≫
      whiskerRight thetaIso.hom (reprBy _))
    fun c ↦ by
      -- By the adjunction `algBaseChangeAdj` a map from `OC ⊗ W(b)` is an algebra map
      -- `g : W(b) → c.ProdRing`; in these terms the transformation sends `f` to `θ ∘ W(f)`.
      -- `erw`: the points of the base change match the adjunction's hom-set only after unfolding.
      erw [← (Equiv.ulift.trans (algBaseChangeAdj.homEquiv ..)).comp_bijective,
        bijective_iff_existsUnique]
      rintro ⟨g : WittVector p b →+* c.ProdRing, hg⟩
      -- `b` is not zero, as `W(b)` maps to the nonzero `c.ProdRing`, so it has characteristic `p`.
      have h_nontrivial : Nontrivial b :=
        domain_nontrivial (fun x ↦ g (teichmuller p x)) (by simp) (by simp)
      have h_charP : CharP b p := of_ringHom_of_ne_zero (algebraMap OFlat b) p out
      obtain ⟨f, rfl, h_unique⟩ := theta_comp_bijective.existsUnique g
      -- `f` is a map of algebras, since that may be tested after applying `θ ∘ W(–)`.
      have h_alg : f.comp (algebraMap OFlat b) = tiltMap c.structureMap :=
        theta_comp_bijective.injective
          (RingHom.ext fun x ↦ (hg x).trans (fontaineTheta_map_tiltMap c.structureMap x).symm)
      refine ⟨⟨ofHom ⟨f, (f.comp _).congr_fun h_alg⟩⟩, ?_, fun ⟨f'⟩ hf' ↦ ?_⟩
      · exact ext_apply fun _ ↦ c.thetaIso_hom_one_tmul _
      · -- `f'` and `f` have the same image under `θ ∘ W(–)`, read off from `hf'` at `1 ⊗ x`.
        have h_eq : f'.hom.toRingHom = f := h_unique _ <| RingHom.ext fun x ↦
          (c.thetaIso_hom_one_tmul _).symm.trans (congrArg (fun φ ↦ φ.hom x) hf')
        exact congrArg _ (ext_apply (RingHom.congr_fun h_eq))

/-- Tilting is full: every map between the tilts of two tests is the tilt of a map of tests. -/
instance instFullPadicTestCommAlgOFlatTilt : tilt.Full where
  map_surjective {X Y} f := by
    -- Conjugating `OC ⊗ W(f)` by `thetaIso` gives a map `g` of tests. By naturality `tilt.map g`
    -- and `f` have the same image under the bijection `homTiltIso`.
    let g : X ⟶ Y :=
      (thetaIso.inv.app X ≫ (wittFunctor ⋙ algBaseChange _).map f ≫ thetaIso.hom.app Y).hom
    have h_same_image :
        (wittFunctor ⋙ algBaseChange OC).map (tilt.map g) ≫ thetaIso.hom.app Y =
          (wittFunctor ⋙ algBaseChange OC).map f ≫ thetaIso.hom.app Y :=
      (thetaIso.hom.naturality g).trans (thetaIso.hom_inv_id_app_assoc ..)
    exact ⟨g, congrArg ULift.down <| (homTiltIso (b := .of OFlat (PreTilt X.ProdRing p))).app Y
      |>.toEquiv.injective (congrArg ULift.up h_same_image)⟩

end TiltAdjunction

/-!
## Cells over primes, covers by tests and flat base change

* `New.Variety.IsAffinelyCovered.devissage_bijective`: dévissage from representable to affinely
  covered functors.
-/

section TestCover

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Ideal _root_.Ideal _root_.ValuationRing _root_.Pi _root_.CategoryTheory.Pi _root_.Filter _root_.Germ _root_.Filter.Germ _root_.GRHReadable.New.Variety.Envelope _root_.Quot _root_.GRHReadable.New.Adic _root_.IsLocalization _root_.GRHReadable.Function _root_.Function _root_.Pi.Function _root_.GRHReadable.New.Variety.HasBaseChange _root_.GRHReadable.New.Variety.PadicTest

variable {p : ℕ}

/-! ### Cells and universal covers -/

variable [ThePrime p]

variable {C : Type _} [Category C] {A : Type} [CommRing A] {ι : C ⥤ CommAlg A}

/-! ### Flat base change for affinely covered functors -/

variable [ι.Full] [ι.Faithful] [HasCoveringPoints ι] {Y : CommAlg A ⥤ Type 1}

open _root_.CategoryTheory.Limits _root_.CommAlgCat _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.CategoryTheory.ShortComplex

/-- If a functor Y on p-adic tests is isomorphic to the points of an O_C-algebra B, then ℤ[Y] has
flat base change. -/
lemma hasFlatBaseChange_of_iso_reprBy {B : CommAlg OC} {Y : PadicTest ⥤ Type 1}
    (e : algFunctor ⋙ reprBy B ≅ Y) :
    HasFlatBaseChange (freeAb Y) :=
  (HasFlatBaseChange.isClosedClass.iff_of_isIso (freeAb.map e.hom)).mp
    (isAffinelyCovered_reprBy B).hasFlatBaseChange

end TestCover

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.PerfectAlgebras
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Perfect algebras, étale algebras over perfect rings, and constant Laurent polynomials

Fix a prime p (the class `ThePrime p`). An algebra is perfect when x ↦ x^p is bijective; for hp :
p = 0, `frobPow hp 1` is this map x ↦ x^p as a ring endomorphism, and O♭ denotes the tilt of the
ring of integers of ℂ_p. The file constructs perfections of quotients and perfected blow-up charts,
and it shows that étale algebras lift along surjections and are perfect over a perfect base in which
p = 0. It also proves that a Laurent polynomial that is a polynomial both in T and in T⁻¹ is
constant.

## Main definitions and results

* `New.Variety.perfectRing_monoidAlgebra`: O♭[G] is perfect when G is a module over the non-negative
  rationals.
* `New.Variety.PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape`,
  `New.Variety.perfectRing_tensor`: if p = 0 in S, perfect S-algebras are closed under wide
  pushouts, so, for perfect S, under tensor products.
* `New.Variety.exists_perfection_quotient`: the perfection of B/t, for p = 0 in the base.
* `New.Variety.exists_perfect_blowup_charts`: for f, g in a perfect algebra B over a perfect ring
  with p = 0, perfected charts B₁ (where g ∣ f) and B₂ (where f ∣ g) form an exact sequence
  B → B₁ × B₂ → B₀ → 0; the proof splits Laurent polynomials by
  `New.Variety.surjective_toLaurent_add_invert`.
* `New.Variety.exists_etale_lift`: an étale algebra over a quotient of C lifts to an étale algebra
  over C.
* `New.Variety.perfectRing_of_etale`: an étale algebra over a perfect ring in which p = 0 is
  perfect.

Notions from other files:
* `New.Variety.PadicTest.tilt`: The functor from p-adic tests to commutative O^♭-algebras sending a
  test S to its tilt S^♭.

## Relation to the literature

Known; see `Lib.PadicComparison.Descent.AlmostDescent` for sources.
-/

noncomputable section

/-! ## Constant Laurent polynomials -/

namespace New.Variety

variable {p : ℕ}
/-!
## Perfect algebras, tensor products and blow-up charts

The category `New.Variety.PerfectAlg S` of perfect S-algebras, mostly for a ring S with p = 0. The
tilt of a p-adic test (`New.Variety.PadicTest`) is a perfect O♭-algebra.
-/

section PerfectAlgebras

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.PerfectClosure _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.AlgHom _root_.Polynomial _root_.Fact _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.New.Period _root_.GRHReadable.Function _root_.Function _root_.NeZero _root_.Algebra.TensorProduct _root_.CategoryTheory.ObjectProperty _root_.CharP

/-! ### Perfect algebras and Frobenius -/

variable {S : Type} [CommRing S] [ThePrime p]

lemma bijective_frobPow_one (hp : (p : S) = 0) [PerfectRing S p] : Bijective (frobPow hp 1) := by
  simpa only [coe_frobPow_one] using PerfectRing.bijective_frobenius

open _root_.LaurentPolynomial hiding C

/-! ### Algebras over a ring with p = 0: colimits and perfection -/

/-- If p = 0 in the reduced ring S and every element is a p-th power, then S is perfect. -/
lemma perfectRing_of_pow_surjective (hp : (p : S) = 0) [IsReduced S]
    (h_surj : Surjective fun x : S ↦ x ^ p) : PerfectRing S p := by
  -- Frobenius is a ring homomorphism, and its kernel consists of nilpotent elements.
  have h_inj : Injective (frobPow hp 1) := (injective_iff_map_eq_zero _).2 (by simp [ne])
  exact ⟨by rwa [coe_frobPow_one] at h_inj, h_surj⟩

/-! ### Tensor products and blow-up charts -/

end PerfectAlgebras

/-! ## Étale algebras over quotients and over perfect rings -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.AlmostDescent
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesModuleCoeffOfCharZero _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCharZeroLocField _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.HasBaseChange end GRHReadable.New.Variety.HasBaseChange
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Almost coefficients, v-descent for perfect algebras and acyclicity of tilt points

The tilt O♭ (`New.Period.OFlat`) has maximal ideal 𝔪 (`New.Variety.MaxIdealFlat`) and contains p♭
(`New.Variety.pFlat`); N is an O♭-module killed by p♭. The coefficient functor
`New.Variety.almostCoeff N` sends an O♭-algebra b to b ⊗ N ⊗ 𝔪, a case of
`New.Variety.tensorCoeff`.
For these coefficients, a map of perfect O♭-algebras that is onto on points in tilts of tests is a
cover. By Čech descent, the points of a perfect algebra in tilts are acyclic. Auxiliary results
treat 𝔪² = 𝔪 and Witt vectors of O♭-algebras.

## Main definitions and results

* `New.Variety.isCover_of_points`: if p^♭ kills N, a map b → b' of perfect O^♭-algebras that is onto
  on points with values in tilts of tests is a cover (`New.Variety.IsCover`) for the coefficients
  D ↦ D ⊗ N ⊗ 𝔪.
* `New.Variety.isAcyclicAt_perfectTilt`: for N killed by p♭, the points of a perfect O♭-algebra in
  tilts of tests are acyclic (`New.Variety.IsAcyclicAt`) for the coefficients b ↦ b ⊗ N ⊗ 𝔪. This
  holds on the category of perfect O♭-algebras.
* `New.Variety.isAcyclicOnPerfect_almostCoeff`: the same on all O♭-algebras, for b perfect.

Notions from other files:
* `New.Period.OFlat`: The ring O^♭, the inverse limit of O_C/p along x ↦ x^p, where O_C is the ring
  of integers of C_p.
* `New.Variety.moduleCoeff`, `New.Variety.tensorWith`: A functor Φ to S-modules regarded as
  coefficients for cohomology, and M ⊗_S Φ for an S-module M.
* `New.Variety.pFlat`: The element p^♭ = ξ mod p of O^♭ = A_inf/p, the zeroth Witt coefficient of
  the generator ξ of the kernel of θ.
* `New.Variety.PadicTest`: A non-empty family of cells (`New.Variety.IsCell`) with a ring map from
  O_C = `New.OC` to their product; `TiltRing` is the tilt of the product.

## Relation to the literature

Known result: Almost acyclicity of the structure sheaf for the v-topology. The statement holds for
any perfect algebra over the tilt of O_C, as cohomology on products of complete absolutely
integrally closed valuation rings modulo p♭, with the maximal ideal put into the coefficients so
that the result is exact. The proof passes to a valuation ring. Source: P. Scholze, Étale cohomology
of diamonds, arXiv 1709.07343 (2017), Theorem 8.7, Proposition 8.8; for perfect rings B. Bhatt, P.
Scholze, Projectivity of the Witt vector affine Grassmannian, Invent. Math. 209 (2017), Theorem 4.1;
points argument O. Gabber, S. Kelly, Points in algebraic geometry, J. Pure Appl. Algebra 219 (2015),
Theorem 2.3.
-/

noncomputable section

namespace New.Variety

/-!
## Almost coefficient functors and idempotence of 𝔪

`New.Variety.MaxIdealFlat.exists_smul_eq` is a sharp form of 𝔪² = 𝔪: every element of 𝔪 is s • k
with k in 𝔪 and s nilpotent modulo a given t ≠ 0.
-/

section AlmostCoefficients

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.New.Period

variable {p : ℕ} [ThePrime p]

/-- For an O^♭-module N, the functor b ↦ b ⊗ N ⊗ 𝔪 from commutative O^♭-algebras to O^♭-modules,
𝔪 the maximal ideal of O^♭ and tensor products over O^♭. -/
noncomputable abbrev almostCoeff (N : Type) [AddCommGroup N] [Module OFlat N] :
    CommAlg OFlat ⥤ ModuleCat OFlat :=
  tensorCoeff (ModuleCat.of OFlat (N ⊗[OFlat] MaxIdealFlat))

/-- For m in the maximal ideal 𝔪 of O^♭ and t ≠ 0 in O^♭, one can write m = s·k with k in 𝔪 and
s in O^♭ such that t divides a power of s. -/
lemma MaxIdealFlat.exists_smul_eq (m : MaxIdealFlat) {t : OFlat} (ht_ne : t ≠ 0) :
    ∃ (s : OFlat) (k : MaxIdealFlat), s • k = m ∧ ∃ n : ℕ, t ∣ s ^ n := by
  -- Take `s = k` a square root of `m`; it is not a unit, and every `t ≠ 0` divides a power of a
  -- non-unit (`OFlat.exists_dvd_pow`).
  obtain ⟨s, hs_sq⟩ : ∃ s : OFlat, s ^ 2 = m := OFlat.isAbsIntegrallyClosed.exists_pow_eq 2 m
  have hs_nonunit : ¬IsUnit s := fun hs_unit ↦
    (IsLocalRing.mem_maximalIdeal _).mp m.property (by simpa only [hs_sq] using hs_unit.pow 2)
  exact ⟨s, ⟨s, hs_nonunit⟩, Subtype.ext ((sq s).symm.trans hs_sq),
    OFlat.exists_dvd_pow hs_nonunit ht_ne⟩

end AlmostCoefficients

/-!
## The zeroth Witt coefficient and p-torsion-freeness

An O^♭-algebra b is an algebra over A_inf = W(O^♭) through the zeroth Witt coefficient.
-/

/-!
## v-descent for almost coefficients

* Suppose a relative class z with coefficients E ⊗ D ⊗ N ⊗ 𝔪 is nonzero, of least degree. It is
  pushed along maps E → E' (`New.Variety.tensorPush`) and stays nonzero up to a valuation ring V
  (`New.Variety.exists_maximal_tensorPush_ne_zero`,
  `New.Variety.exists_perfect_valuationRing_factor`);
* `New.Variety.exists_faithfullyFlat_padicTest`, `New.Variety.tensorPush_quotient_ne_zero`: to a
  quotient of V over which the tilt of a test is faithfully flat;
* `New.Variety.faithfullyFlat_descent`: there it vanishes, as this point of b lifts to b'.

`New.Variety.PerfectAlg` S is the category of perfect S-algebras, `New.Variety.H` K F n is Ext^n(K,
F) for functors to abelian groups, and `New.Variety.relFreeAb` U = ℤ[Y]/ℤ[U], for a subfunctor U of
Y, gives relative cohomology. For an object X, h_X = Hom(X, −).
-/

section VDescent

open _root_.RingHom hiding mk
open _root_.LinearMap hiding lTensor rTensor mk ker rTensor_tensor
open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.Ideal.Quotient _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Period _root_.ValuationRing _root_.Module _root_.NeZero _root_.Algebra _root_.TensorProduct.Algebra _root_.Ideal.Algebra _root_.ULift _root_.IsLocalRing _root_.Module.IsLocalRing _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.TensorProduct.AlgebraTensorModule _root_.CategoryTheory.ConcreteCategory _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.HasBaseChange _root_.Filter _root_.Localization _root_.CategoryTheory.Localization _root_.CategoryTheory.MonoidalCategory _root_.Module.Flat _root_.WittVector _root_.AlgHom
open _root_.ModuleCat hiding ofHom

variable {p : ℕ} [ThePrime p] {S M : Type}
  {M' M'' V A : Type _} [CommRing S] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [CommRing V] [CommRing A]
  (N : Type) [AddCommGroup N] [Module OFlat N] [Algebra OFlat S] [Module S M] [Module S M']
  [Module S M''] {a b d : PerfectAlg S} (φ : b ⟶ d) {C : Type 1} [Category C]
  {K : AbFunctor C} {n : ℕ} {Φ : C ⥤ ModuleCat S} {z : H K (moduleCoeff (Φ ⋙ tensorWith S M)) n}
  {f : M →ₗ[S] M'} {g : M' →ₗ[S] M''}

/-! ### Two facts of commutative algebra over O^♭ -/

/-- For a reduced commutative O^♭-algebra S, the O^♭-module 𝔪 ⊗_{O^♭} S is torsion-free, where
𝔪 is the maximal ideal of O^♭. -/
instance MaxIdealTensor.isTorsionFree_of_isReduced [IsReduced S] :
    IsTorsionFree OFlat (MaxIdealFlat ⊗[OFlat] S) := by
  refine ⟨fun t ht ↦ ?_⟩
  -- `m ⊗ x = 0` for `t`-torsion `x`: write `m = s • k` with `k ∈ 𝔪` and `t ∣ s ^ n`; then `s • x`
  -- is nilpotent, so zero.
  have h_ker :
      LinearMap.lTensor MaxIdealFlat (LinearMap.ker (LinearMap.lsmul OFlat S t)).subtype = 0 := by
    refine ext' fun m ⟨x, (htx : t • x = 0)⟩ ↦ ?_
    obtain ⟨s, k, rfl, n, d, hd : s ^ n = t * d⟩ := m.exists_smul_eq ht.ne_zero
    have h_nilpotent : (s • x) ^ (n + 1) = 0 := by grind [smul_pow, Algebra.smul_def]
    have hsx : s • x = 0 := IsReduced.eq_zero _ ⟨n + 1, h_nilpotent⟩
    rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, smul_tmul, hsx, tmul_zero,
      LinearMap.zero_apply]
  -- As `𝔪` is flat, the kernel of `t` on `𝔪 ⊗ S` is the image of the map in `h_ker`.
  have h_inj :
      Function.Injective (LinearMap.lTensor MaxIdealFlat (DistribSMul.toLinearMap OFlat S t)) :=
    (injective_iff_eq_zero_of_exact
      (lTensor_exact MaxIdealFlat (lsmul OFlat S t).exact_subtype_ker_map)).mpr h_ker
  rwa [lTensor_smul_action] at h_inj

/-- Let V be a perfect O^♭-algebra that is a valuation domain, in which p^♭ is neither zero nor a
unit. Then there are a p-adic test c and an O^♭-algebra map φ from V to the tilt `c.TiltRing` of c
such that the induced map V / ker φ → `c.TiltRing` is faithfully flat and p^♭ divides every element
of the kernel of φ. Here a p-adic test is a non-empty family of cells together with a ring map from
O_C to their product. -/
lemma exists_faithfullyFlat_padicTest (V : CommAlg OFlat) [IsDomain V] [ValuationRing V]
    [PerfectRing V p] (h_ne : algebraMap OFlat V pFlat ≠ 0)
    (h_nonunit : ¬IsUnit (algebraMap OFlat V pFlat)) :
    ∃ (c : PadicTest) (φ : V →ₐ[OFlat] c.TiltRing),
      φ.kerLift.FaithfullyFlat ∧
      ∀ v : V, φ v = 0 → algebraMap OFlat V pFlat ∣ v := by
  -- Take a map `ρ` from `OC ⊗ W(V)` to a cell `W` that sends the kernel of the map `π` to the
  -- residue field of `V` to nonunits; `φ` is the corresponding map from `V` to the tilt of `W`.
  -- `π` is defined because the kernel of `theta` is generated by `xi`, which reduces to `pFlat`,
  -- a nonunit of `V`.
  have h_theta (a : Ainf) (ha : theta a = 0) : algebraMap Ainf (ResidueField V) a = 0 := by
    have h_dvd : algebraMap OFlat V pFlat ∣ algebraMap Ainf V a :=
      map_dvd (algebraMap OFlat V) (map_dvd constantCoeff (theta_eq_zero_iff_xi_dvd.mp ha))
    exact eq_zero_iff_mem.mpr fun h_unit ↦ h_nonunit (isUnit_of_dvd_unit h_dvd h_unit)
  let π : OC ⊗[Ainf] wittFunctor.obj V →ₐ[Ainf] ResidueField V :=
    TensorProduct.productMap
      (.liftOfSurjective (ofId Ainf OC) theta_surjective (ofId Ainf (ResidueField V)) h_theta)
      ⟨.comp (residue V) constantCoeff, fun _ ↦ rfl⟩
  -- The ring `OC ⊗ W(V)` has no `p`-torsion, as `pFlat` is regular on the domain `V`, and `ker π`
  -- is a prime ideal that contains `p`.
  have hp_reg : IsSMulRegular (OC ⊗[Ainf] wittFunctor.obj V) p :=
    isSMulRegular_tensor_witt (.of_ne_zero (NeZero.ne p))
      ⟨inferInstance, (isSMulRegular_algebraMap_iff _).mp (.of_ne_zero h_ne)⟩
  have hp_mem : (p : OC ⊗[Ainf] wittFunctor.obj V) ∈ ker π := by
    simp [natCast_eq_zero_of_algebra_oFlat]
  obtain ⟨W, hW_ring, hW_cell, ρ, hρ⟩ : ∃ (W : Type) (_ : CommRing W) (_ : IsCell p W)
      (ρ : OC ⊗[Ainf] wittFunctor.obj V →+* W), ∀ x ∈ ker π, ¬IsUnit (ρ x) :=
    exists_cell_over (ker_isPrime π) hp_reg hp_mem
  -- `c.fst` is the test with the one cell `W` and `c.snd` the point `ρ`. By `homTiltIso` this
  -- point is induced by `θ ∘ W(φ)` for an algebra map `φ` from `V` to the tilt.
  let c : Sigma (PadicTest.algFunctor ⋙ reprBy ((wittFunctor ⋙ algBaseChange OC).obj V)) :=
    cellPoint ((wittFunctor ⋙ algBaseChange OC).obj V) fun _ : Unit ↦ ρ
  obtain ⟨⟨φ : V →+* c.fst.TiltRing, hφ_alg⟩, hφ⟩ :=
    surjective_of_epi (homTiltIso.hom c.fst) c.snd
  -- The ring `c.fst.ProdRing ≃ W` of the test is a valuation ring, hence so is its tilt
  -- `c.fst.TiltRing`. The image of `V` in the tilt is a valuation ring too, so the inclusion is
  -- flat.
  have e_prod : c.fst.ProdRing ≃+* W := .piUnique fun () ↦ W
  have h_prod_domain : IsDomain c.fst.ProdRing := e_prod.injective.isDomain
  have h_prod_valuationRing : ValuationRing c.fst.ProdRing :=
    e_prod.symm.surjective.valuationRing e_prod.symm.toRingHom
  have h_ker_prime : (ker φ).IsPrime := ker_isPrime φ
  have h_quot_valuationRing : ValuationRing (V ⧸ ker φ) := (mkₐ_surjective V (ker φ)).valuationRing
  algebraize [φ.kerLift]
  have h_torsionFree : IsTorsionFree (V ⧸ ker φ) c.fst.TiltRing :=
    isTorsionFree_iff_algebraMap_injective.mpr φ.kerLift_injective
  -- `φ` is local: if `φ v` is a unit then so is `ρ (1 ⊗ [v])`, its untilt, and by `hρ` the element
  -- `1 ⊗ [v]` is not in the kernel of `π`.
  have h_local (v : V) (hv : IsUnit (φ v)) : IsUnit v := by
    by_contra hv_nonunit
    have h_mem : (1 ⊗ₜ teichmuller p v : OC ⊗[Ainf] wittFunctor.obj V) ∈ ker π :=
      eq_zero_iff_mem.mpr (mul_mem_left _ _ hv_nonunit)
    apply hρ (1 ⊗ₜ teichmuller p v) h_mem
    -- The equation `hφ` of points, evaluated at `1 ⊗ [v]`.
    have h_point : PadicTest.thetaIso.hom c.fst (1 ⊗ₜ WittVector.map φ (teichmuller p v)) =
        fun _ ↦ ρ (1 ⊗ₜ teichmuller p v) :=
      congrArg (fun q ↦ q.down.hom (1 ⊗ₜ teichmuller p v)) hφ
    have h_untilt :
        (teichmuller p (φ v)).fontaineTheta c.fst.ProdRing p () = ρ (1 ⊗ₜ teichmuller p v) := by
      rw [← map_teichmuller]
      exact congrFun ((c.fst.thetaIso_hom_one_tmul _).symm.trans h_point) ()
    rw [← h_untilt]
    exact ((hv.map (teichmuller p)).map (fontaineTheta c.fst.ProdRing p)).apply ()
  have h_kerLift_local : IsLocalHom φ.kerLift :=
    ⟨Quot.ind fun v hv ↦ (h_local v hv).map (mkₐ V _)⟩
  refine ⟨c.fst, ⟨φ, hφ_alg⟩, .of_flat_of_isLocalHom, fun v (hφv : φ v = 0) ↦ ?_⟩
  -- If `v` divided `pFlat`, then `pFlat` would vanish in the tilt, where it is regular.
  have h_tilt_ne : algebraMap OFlat c.fst.TiltRing pFlat ≠ 0 :=
    IsLeftRegular.ne_zero (R := c.fst.TiltRing) c.fst.isPerfectTorsionFree_tilt.right
  rcases dvd_total (algebraMap OFlat V pFlat) v with h_dvd | h_dvd
  · exact h_dvd
  · have h_img_dvd : φ v ∣ φ (algebraMap OFlat V pFlat) := map_dvd φ h_dvd
    rw [hφv, zero_dvd_iff] at h_img_dvd
    exact absurd ((hφ_alg pFlat).symm.trans h_img_dvd) h_tilt_ne

attribute [local instance] GRHReadable.New.Variety.instIsScalarTower_solutions
/-- The functor sending a perfect S-algebra D to D ⊗ N ⊗ 𝔪, tensor products over O^♭ with 𝔪 its
maximal ideal, regarded as an S-module. -/
def perfectAlmostCoeff : PerfectAlg S ⥤ ModuleCat S where
  obj D := ModuleCat.of S (D.1 ⊗[OFlat] (N ⊗[OFlat] MaxIdealFlat))
  map f := ↟(rTensor OFlat (N ⊗[OFlat] MaxIdealFlat) f.1.1.toLinearMap)

variable {N} {z : H (relFreeAbOfHom φ) (moduleCoeff (perfectAlmostCoeff N ⋙ tensorWith S a.obj)) n}

/-! ### Reduction to valuation rings -/

/-- Let S be an O^♭-algebra, and ψ: a → d, k: d → b be maps of perfect S-algebras with k ≠ 0,
such that for any two elements of a one of their images under ψ divides the other, and likewise
for k on d. Then kψ factors, by S-linear maps α: a → V and β: V → b, through a perfect S-algebra
V that is a valuation domain. -/
lemma exists_perfect_valuationRing_factor {ψ : a.obj →ₐ[S] d.obj} {k : d.obj →ₐ[S] b.obj}
    (hk : k.toLinearMap ≠ 0) (hψ_total : ∀ x y : a.obj, ψ x ∣ ψ y ∨ ψ y ∣ ψ x)
    (hk_total : ∀ x y : d.obj, k x ∣ k y ∨ k y ∣ k x) :
    ∃ (V : PerfectAlg S) (α : a.obj →ₗ[S] V.obj) (β : V.obj →ₗ[S] b.obj),
      (k.comp ψ).toLinearMap = β ∘ₗ α ∧ ∃ _ : IsDomain V.obj, ValuationRing V.obj := by
  -- `d ⧸ ker k` is a perfect domain. Inside it, `V` is the saturation of the image of `a`: the
  -- `y` with `v * y` in the image for some `v ≠ 0` in the image.
  have hb_reduced : IsReduced b.obj := isReduced_of_perfectRing b.property
  have h_prime : (ker k).IsPrime := by
    refine ⟨fun h_top ↦ hk (LinearMap.ext fun x ↦ (eq_top_iff.mp h_top trivial : x ∈ ker k)),
      fun {x y} hxy ↦ ?_⟩
    -- If `k (x * y) = 0` and `k y ∣ k x`, then `k x ^ 2 = 0`; and symmetrically.
    have h_mul : k x * k y = 0 := by simpa using hxy
    rcases hk_total y x with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact .inl (IsReduced.eq_zero (k x) ⟨2, by grind⟩)
    · exact .inr (IsReduced.eq_zero (k y) ⟨2, by grind⟩)
  have h_perf : PerfectRing (d.obj ⧸ ker k) p := by
    refine perfectRing_of_pow_surjective natCast_eq_zero_of_algebra_oFlat fun y ↦ ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := d.property.bijective_frobenius.surjective y
    exact ⟨mkₐ S _ x, rfl⟩
  let f : a.obj →ₐ[S] d.obj ⧸ ker k := (mkₐ S (ker k)).comp ψ
  let V : Subalgebra S (d.obj ⧸ ker k) :=
    f.range.saturation (f.range.toSubmonoid ⊓ nonZeroDivisors _) inf_le_left
  -- `V` is perfect: if `v * y ^ p` is in the image, so is `(v * y) ^ p`, say `f x ^ p`; then
  -- `v * y = f x`.
  have hV_perf : PerfectRing V p := by
    refine perfectRing_of_pow_surjective natCast_eq_zero_of_algebra_oFlat fun ⟨y, hy⟩ ↦ ?_
    obtain ⟨y, rfl⟩ := h_perf.bijective_frobenius.surjective y
    obtain ⟨v, ⟨hv_range, hv_nzd⟩, hvy⟩ := hy
    obtain ⟨x, hx : f x = v ^ (p - 1) * (v * y ^ p)⟩ := mul_mem (pow_mem hv_range (p - 1)) hvy
    obtain ⟨x, rfl⟩ : ∃ r : a.obj, r ^ p = x := a.property.bijective_frobenius.surjective x
    have h_pow : f x ^ p = (v * y) ^ p := by
      rw [← map_pow, hx, ← mul_assoc, pow_sub_one_mul out, mul_pow]
    exact ⟨⟨y, v, ⟨hv_range, hv_nzd⟩, x, h_perf.bijective_frobenius.injective h_pow⟩, rfl⟩
  -- Divisibility in the domain passes to `V`: a quotient of two elements of `V` lies in `V`.
  have h_dvd {y z : V} (h_yz : (y : d.obj ⧸ ker k) ∣ z) : y ∣ z := by
    obtain ⟨w, hw⟩ := h_yz
    obtain rfl | hy := eq_or_ne y 0
    · exact ⟨0, Subtype.ext (by simpa using hw)⟩
    obtain ⟨v, ⟨hv_range, hv_nzd⟩, hvy⟩ := y.property
    have h_mem : v * y * w ∈ V := by
      rw [mul_assoc, ← hw]
      exact mul_mem (f.range.le_saturation hv_range) z.property
    have hw_mem : w ∈ V := f.range.mem_saturation_of_mul_mem_left h_mem
      ⟨hvy, mul_mem hv_nzd (mem_nonZeroDivisors_of_ne_zero (by simpa using hy))⟩
    exact ⟨⟨w, hw_mem⟩, Subtype.ext hw⟩
  -- If `f u = v' * v * y` and `f u' = v * v' * z` with `v' * v` a nonzerodivisor, then `ψ u ∣ ψ u'`
  -- gives `f u ∣ f u'` in `d ⧸ ker k`, hence `y ∣ z` after cancelling `v' * v`.
  have h_dvd_of_image {y z v v' : d.obj ⧸ ker k} {u u' : a.obj}
      (h_nzd : v' * v ∈ nonZeroDivisors _) (hu : f u = v' * (v * y)) (hu' : f u' = v * (v' * z))
      (huu' : ψ u ∣ ψ u') : y ∣ z := by
    have h_image : f u ∣ f u' := map_dvd (mkₐ S (ker k)) huu'
    rwa [hu, hu', ← mul_assoc, ← mul_assoc, mul_comm v v',
      dvd_cancel_left_mem_nonZeroDivisors h_nzd] at h_image
  -- Given `y, z ∈ V`, the multiples `v' * v * y` and `v * v' * z` are images of `u`, `u'` in `a`,
  -- and one of `ψ u`, `ψ u'` divides the other.
  have hV_total : Std.Total fun y z : V ↦ y ∣ z := by
    refine ⟨fun ⟨y, v, ⟨hv, hv_nzd⟩, hy⟩ ⟨z, v', ⟨hv', hv'_nzd⟩, hz⟩ ↦ ?_⟩
    obtain ⟨u, hu⟩ := mul_mem hv' hy
    obtain ⟨u', hu'⟩ := mul_mem hv hz
    exact (hψ_total u u').imp
      (fun huu' ↦ h_dvd (h_dvd_of_image (mul_mem hv'_nzd hv_nzd) hu hu' huu'))
      fun huu' ↦ h_dvd (h_dvd_of_image (mul_mem hv_nzd hv'_nzd) hu' hu huu')
  -- `α` is `f` with values in `V`, and `β` is `k` on `V`; `k ∘ ψ = β ∘ α` by definition.
  let α : a.obj →ₐ[S] V := f.codRestrict V fun x ↦ f.range.le_saturation ⟨x, rfl⟩
  let β : V →ₐ[S] b.obj := (kerLiftAlg k).comp V.val
  exact ⟨⟨.of S V, hV_perf⟩, α.toLinearMap, β.toLinearMap, rfl, inferInstance,
    iff_dvd_total.mpr hV_total⟩

/-- Let φ: b → d be a map of perfect S-algebras, a a perfect S-algebra, and let p^♭ kill the
O^♭-module N. Let I be an ideal of a such that the image of p^♭ in a divides every element of I,
or is radical in a. Then a nonzero class z in H^n(ℤ[h_b]/ℤ[im h_d], D ↦ a ⊗ D ⊗ N ⊗ 𝔪) stays
nonzero when pushed along a → a/I. Here h_b = Hom(b, –) and im h_d is the set of maps that
factor through φ. -/
lemma tensorPush_quotient_ne_zero (hN : ∀ x : N, pFlat • x = 0) (hz : z ≠ 0) (I : Ideal a.obj)
    (hI : (∀ y ∈ I, algebraMap OFlat a.obj pFlat ∣ y) ∨ IsRadical (algebraMap OFlat a.obj pFlat)) :
    tensorPush (mkₐ S I).toLinearMap z ≠ 0 := by
  -- It is enough that `I ⊗ D ⊗ N ⊗ 𝔪 → a ⊗ D ⊗ N ⊗ 𝔪` is zero: then the coefficients for `a` and
  -- for `a ⧸ I` are isomorphic.
  have h_zero (D : PerfectAlg S) :
      (I.restrictScalars S).subtype.rTensor (D.obj ⊗[OFlat] (N ⊗[OFlat] MaxIdealFlat)) = 0 := by
    ext y w x m
    -- Write `m = s • c` with `pFlat ∣ s ^ j`; then `pFlat` divides `s * y` in both cases of `hI`.
    obtain ⟨s, c, rfl, j, hj : pFlat ∣ s ^ j⟩ := m.exists_smul_eq pFlat_ne_zero
    obtain ⟨y', hy'⟩ : algebraMap OFlat a.obj pFlat ∣ algebraMap OFlat a.obj s * y := by
      rcases hI with h_dvd | h_rad
      · exact (h_dvd y y.property).mul_left _
      · refine (h_rad j _ ?_).mul_right _
        simpa only [map_pow] using map_dvd (algebraMap OFlat a.obj) hj
    -- Move `s` from `m` to `y`, and `pFlat` back to `x`, which it kills by `hN`.
    calc (y : a.obj) ⊗ₜ[S] (w ⊗ₜ[OFlat] (x ⊗ₜ[OFlat] (s • c)))
      _ = (algebraMap OFlat a.obj s * y) ⊗ₜ[S] (w ⊗ₜ[OFlat] (x ⊗ₜ[OFlat] c)) := by
        rw [tmul_smul, tmul_smul, ← smul_tmul, Algebra.smul_def]
      _ = y' ⊗ₜ[S] (w ⊗ₜ[OFlat] ((pFlat • x) ⊗ₜ[OFlat] c)) := by
        rw [hy', ← Algebra.smul_def, smul_tmul, ← tmul_smul, smul_tmul']
      _ = 0 := by simp [hN]
  have h_bij (D : PerfectAlg S) :
      Bijective ((I.restrictScalars S).mkQ.rTensor (D.obj ⊗[OFlat] (N ⊗[OFlat] MaxIdealFlat))) :=
    ⟨ker_eq_bot.mp (by rw [rTensor_mkQ, h_zero, range_zero]),
      rTensor_surjective _ (Submodule.mkQ_surjective _)⟩
  refine (map_ne_zero_iff _ (Bijective.injective ?_)).mpr hz
  exact push_bijective_of_isIso
    (isoOfAppBijective _ fun D ↦ map_bijective.mpr (h_bij D)).isIso_hom n

/-- Let y: b → b' be a map of perfect O^♭-algebras, regarded also as a map of perfect b-algebras (b'
a b-algebra through y; `structureMap` is the map from b, seen as a b-algebra over itself, to b').
Suppose that for every n and every perfect b-algebra E the relative cohomology H^n(ℤ[h_b]/ℤ[im
h_{b'}], D ↦ E ⊗_b D ⊗ N ⊗ 𝔪) of this map of b-algebras vanishes. Then h_{b'} → h_b is a cover
(`New.Variety.IsCover`) for the coefficients D ↦ D ⊗ N ⊗ 𝔪 on perfect O^♭-algebras. -/
lemma isCover_reprMap_of_forall_subsingleton {b b' : PerfectAlg OFlat} (y : b ⟶ b')
    (h_van : ∀ (n : ℕ) (E : PerfectAlg b.obj),
      Subsingleton
        (H (relFreeAbOfHom (⟨structureMap⟩ : perfectAlgAlong (𝟙 b) ⟶ perfectAlgAlong y))
          (moduleCoeff (perfectAlmostCoeff N ⋙ tensorWith b.obj E.obj)) n)) :
    IsCover (ι _ ⋙ moduleCoeff (almostCoeff N)) (reprMap y) := by
  -- Universal points carry the statement from `OFlat`-algebras to `b`-algebras, where it is the
  -- vanishing of the relative cohomology for `E = b`. `R` restricts scalars from `b` to `OFlat`,
  -- and `u w` is the identity of `A`, seen as a `b`-algebra through `w`.
  let R : PerfectAlg b.obj ⥤ PerfectAlg OFlat := lift _ (ι _ ⋙ restrictAlg ..) fun A ↦ A.property
  let u {A : PerfectAlg OFlat} (w : b ⟶ A) : A ⟶ R.obj (perfectAlgAlong w) :=
    ⟨ofHom ⟨.id _, fun s ↦ (w.hom.hom.commutes s).symm⟩⟩
  -- Over a point `w : b ⟶ A` the universal point is `A` with the `b`-algebra structure `w`.
  have h_univ : HasUniversalPoints (F := ι _ ⋙ moduleCoeff (almostCoeff N))
      ⟨R, tensorWith.mk b.obj (1 : b.obj) (perfectAlmostCoeff N)⟩
      (pointMap (Y := R ⋙ reprBy b) ⟨u (𝟙 b)⟩) := by
    intro A w
    refine ⟨perfectAlgAlong w.down, ⟨⟨structureMap⟩⟩, u w.down, rfl, fun B x f hf ↦ ?_, ?_⟩
    · -- `f` is a map of `b`-algebras, and the only one over `f`
      have hf_comm (s : b.obj) : f.hom.hom (w.down.hom.hom s) = algebraMap b.obj B.obj s :=
        (congrArg (fun v ↦ v.down.hom.hom s) hf).symm.trans (x.down.hom.hom.commutes s)
      refine ⟨⟨ofHom ⟨f.hom.hom.toRingHom, hf_comm⟩⟩, ⟨?_, rfl⟩, ?_⟩
      · -- two maps of `b`-algebras out of `b` agree
        refine ULift.down_injective (ObjectProperty.hom_ext _ ?_)
        ext
      · rintro g' ⟨-, rfl⟩
        rfl
    · -- `x ↦ 1 ⊗ x` is bijective onto `b ⊗[b] –`
      let e_lid := TensorProduct.lid b.obj (perfectAlmostCoeff N (perfectAlgAlong w.down))
      exact map_bijective.mpr (e_lid.symm.bijective.comp (map_bijective bijective_id bijective_id))
  refine (h_univ.isCohomEquiv_incl_iff _ ?_).mpr
    ((relFreeAb.isCohomEquiv_iff_subsingleton_rel _).mpr fun n ↦ h_van n (perfectAlgAlong (𝟙 b)))
  -- a point of a `b`-algebra factors through `⟨structureMap⟩` if and only if it factors through `y`
  ext B g
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨u y ≫ R.map w.down⟩, rfl⟩
  · -- `w` is a map of `b`-algebras, by `hw`
    rintro ⟨w, hw⟩
    have hw_comm (s : b.obj) : w.down.hom.hom (y.hom.hom s) = algebraMap b.obj B.obj s :=
      (congrArg (fun v ↦ v.down.hom.hom s) hw).trans (g.down.hom.hom.commutes s)
    -- two maps of `b`-algebras out of `b` agree
    refine ⟨⟨⟨ofHom ⟨w.down.hom.hom.toRingHom, hw_comm⟩⟩⟩,
      ULift.down_injective (ObjectProperty.hom_ext _ ?_)⟩
    ext

end VDescent

/-!
## Acyclicity of points in tilts

`New.Variety.IsAcyclicAt φ F B` says that the functor Hom(B, φ –) with coefficients F∘φ has
cohomology F(B), in degree 0. `New.Variety.IsAcyclicOnPerfect F` says this for the tilt functor and
every perfect O♭-algebra B.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.GenericFibre
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorAbTensor _root_.GRHReadable.New.Variety.instAdditiveAbFunctorObjFunctorFlipAbTensor _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesCompAddCommGrpCat _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsExactFunctorObjAbFunctorFunctorFlipAbTensorOfHasFlatValues _root_.GRHReadable.New.Variety.instIsIsoFunctorAbProd _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCommSemiringSubtypeAdicCompletionRingOfIntegersMemValuationSubringLocInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The ring R[1/p] of a p-adic test and the square-zero extension W(R♭)[1/p]/(ker θ)²

Let `c` be a p-adic test with ring R = `c.ProdRing`, a product of valuation rings over O_C. Put K =
R[1/p] (`New.Variety.PadicTest.GenericRing`) and B = W(R♭)[1/p]/(ker θ)², where θ is Fontaine's map.
Since p is not a zero divisor in R, the map R → K is injective. B is a square-zero extension of K by
K, and the map ℚ̄_p → K lifts uniquely to B over ℤ_p. Both constructions are functorial in `c`.

## Main definitions and results

* `New.Variety.genericOver`, `New.Variety.thickeningOver`: `c ↦ K` and `c ↦ B` as functors to
  `k`-algebras.
* `New.Variety.thickeningOver.exact_mulMu_proj`: `0 → K → B → K → 0` is exact; the first map comes
  from multiplication by `μ` (`New.Period.mu`).
* `New.Variety.exists_periodAlg_iso_genericAlg`, `New.Variety.hasZariskiDescent_genericOver`: `K` as
  a completed tensor product; Zariski descent.

Notions from other files:
* `New.Variety.PadicTest.TiltRing`: The tilt R♭, the inverse limit of R/p along Frobenius.
* `New.Period.Ainf`: The ring A_inf of p-typical Witt vectors over the tilt O♭ of O_C.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

noncomputable section

/-! ## The ring R[1/p] and injectivity of R → R[1/p] -/

/-! ## The square-zero extension W(R♭)[1/p]/(ker θ)² of R[1/p] -/

section GenericFibreTests

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.WittVector _root_.GRHReadable.New.Period _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.IsLocalization _root_.RingHom _root_.Algebra.RingHom _root_.GRHReadable.New.Variety.PadicTest _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CommAlgCat _root_.Quot _root_.Algebra.FormallySmooth _root_.RingHom.FormallySmooth _root_.Algebra.FormallyUnramified _root_.RingHom.FormallyUnramified

variable {p : ℕ} {k : Type} [Field k] [EmbeddedInQpBar p k] (c : PadicTest)

/-- Let `Θ : C ⥤ PadicTest` and let `F : AbFunctor C`, a functor from `C` to abelian groups, be
additive on idempotent partitions (`New.Variety.HasPartitions`) for the rings `R` of the tests
`Θ(X)`. Then `F` satisfies Zariski descent (`New.Variety.HasZariskiDescent`) for the rings
`R[1/p]`. -/
lemma hasZariskiDescent_genericOver {C : Type 1} [Category C] (Θ : C ⥤ PadicTest) {F : AbFunctor C}
    (h : HasPartitions (Θ ⋙ ringFunctor) F) :
    HasZariskiDescent (Θ ⋙ genericOver ⋙ forget₂ (CommAlg k) CommRingCat) F := by
  -- The two hypotheses of `HasPartitions.hasZariskiDescent` for `R → R[1/p]`: the map is injective,
  -- and elements of `R[1/p]` are associated to elements of `R`, which are comparable for
  -- divisibility after cutting along an idempotent.
  exact h.hasZariskiDescent
    ⟨_, fun _ _ g ↦
      CommRingCat.hom_ext (RingHom.ext fun x ↦ (mapGeneric_algebraMap (Θ.map g) x).symm)⟩
    (fun c ↦ eq_zero_of_algebraMap_genericRing (Θ c))
    fun X ↦ (Θ.obj X).isTest.isComparableRing_of_associated exists_associated_localization

end New.Variety

end GenericFibreTests

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.ArtinSchreierSequence
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.OC end GRHReadable.New.OC
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.OC end GRHReadable.New.Period.OC
namespace GRHReadable.New.Period.Witt end GRHReadable.New.Period.Witt
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# W(𝔪^♭), the diagonal tensor module W(C^♭) ⊗ T and the Artin–Schreier sequence

`New.Period.OFlat = O^♭` is the tilt of the ring of integers of `ℂ_p`, and `New.Period.CFlat = C^♭`
is its fraction field. We write `New.Period.WittCFlat = W(C^♭)` and `A_inf = W(O^♭)`; the prime is
fixed by `[ThePrime p]`, and `New.Gp p` is the Galois group of `ℚ̄_p` over `ℚ_p`. The ideal
`W(𝔪) = W(𝔪^♭)` of `A_inf` is introduced, and the sets `W(𝔪) + p ^ m W(C^♭)` serve as neighbourhoods
of `0` for which the Galois action on `W(C^♭)` is continuous. For a group Γ (`[GroupOverGp p]`,
elements of type `GroupOverGp.G`) that maps to `Gp p`, and a representation of Γ on a ℤ_p-module T,
the module W(C^♭) ⊗ T with the diagonal action of ℤ × Γ is built, together with base change of
linear and bilinear maps. For T = ℤ_p/p^m(1) this gives an Artin–Schreier sequence: φ − 1 is onto,
and its kernel modulo W(𝔪^♭)·(1 ⊗ 1) is ℤ_p/p^m.

## Main definitions and results

* `New.Lift.wittOfMaxIdeal`: the kernel of the reduction `A_inf → W(k)`; by
  `New.Lift.mem_wittOfMaxIdeal` its elements are the Witt vectors none of whose coefficients is a
  unit.
* `New.Lift.WittCFlat.eventually_smul_sub_mem`: for `a`, `d` in `W(C^♭)` and `g` near `1` in
  `New.Gp p`, the element `(g • a - a) * d` lies in `W(𝔪) + p ^ m W(C^♭)`.
* `New.Lift.DiagTensor`: the module W(C^♭) ⊗ T with its diagonal action.
* `New.Lift.smallPart`: the A_inf-submodule W(𝔪^♭)·(1 ⊗ 1) of M = W(C^♭) ⊗ ℤ_p/p^m(1).
* `New.Lift.TateTwist.exists_eq_phi_smul_sub`,
  `New.Lift.TateTwist.exists_sub_mk_one_mem_smallPart_of_phi_smul_sub_mem` and
  `New.Lift.TateTwist.eq_zero_of_mk_one_mem_smallPart`: φ − 1 is onto M, and its kernel modulo
  W(𝔪^♭)·(1 ⊗ 1) is ℤ_p/p^m.
* `New.Lift.TateTwist.eventually_map_smul_sub_mem_smallPart`: let ρ be a representation with
  ρ(g)y − y divisible by p^m for g near 1, and let L be a linear map from W(C^♭) ⊗ ρ into M. Then
  for each v, L(gv − v) lies in W(𝔪^♭)·(1 ⊗ 1) for g near 1.

Notions from other files:
* `New.Period.toWittResidue`: the ring map `A_inf = W(O^♭) → W(k)`, `k` the residue field of `O^♭`,
  that reduces each Witt coordinate.
* `New.Lift.FrobGroup Γ`: the group `ℤ × Γ`; `FrobGroup.snd` is the projection to `Γ`, `inr g` is
  `(0, g)` and `φ` is `(1, 1)`, which acts as the Frobenius.
* `New.Period.nearOne Γ`: the filter "near `1`" on `Γ`, pulled back from the neighbourhoods of `1`
  in `Gp p`.

## Relation to the literature

Known result: The Artin–Schreier–Witt resolution over the tilt. Only the φ−1 step of Herr's complex
is treated, on Witt vectors of the tilt of C_p modulo p^m, and the Γ-step is not treated. Source: L.
Herr, Sur la cohomologie galoisienne des corps p-adiques, Bull. SMF 126 (1998) 563–600.
-/

noncomputable section

/-! ## The ideal W(𝔪^♭) and continuity of the Galois action on W(C^♭) -/

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.WittVector _root_.GRHReadable.Ideal _root_.Ideal _root_.RingHom _root_.Algebra _root_.Ideal.Algebra _root_.algebraMap _root_.Valued _root_.IsLocalRing _root_.IsLocalization _root_.MonoidWithZeroHom.ValueGroup₀ _root_.Witt _root_.GRHReadable.New.Period.Witt _root_.GRHReadable.New.Variety _root_.NeZero _root_.Metric _root_.Perfection _root_.GRHReadable.New.OC _root_.GRHReadable.New.Period.OC _root_.nonZeroDivisors

variable {p : ℕ} [ThePrime p]

/-- The ideal W(𝔪^♭) of A_inf: the kernel of the map from A_inf to the Witt vectors of the
residue field of O^♭. -/
noncomputable def wittOfMaxIdeal : Ideal Ainf := ker toWittResidue

/-- An element of `A_inf` lies in `W(𝔪^♭)` exactly when none of its Witt coordinates is a unit. -/
lemma mem_wittOfMaxIdeal {a : Ainf} : a ∈ wittOfMaxIdeal ↔ ∀ n : ℕ, ¬IsUnit (a.coeff n) := by
  simp [wittOfMaxIdeal, toWittResidue, WittVector.ext_iff]

end New.Lift

/-!
## The module W(C^♭) ⊗ T with its diagonal action

Let ρ be a representation of Γ on a ℤ_p-module T. `New.Lift.DiagTensor` ρ is W(C^♭) ⊗ T over ℤ_p,
with the action of ℤ × Γ (`New.Lift.FrobGroup`) given by m(a ⊗ t) = ma ⊗ ρ(m₂)t, where m₂ is the
image of m in Γ.
-/

/-!
## The Artin–Schreier sequence with coefficients ℤ/p^m(1)

Let M be W(C^♭) ⊗ ℤ_p/p^m(1): the module `New.Lift.DiagTensor` of the representation of Γ on ℤ_p/p^m
through the cyclotomic character `New.Period.χ`. In Lean this is
`Rep.of (charRep (QuotSpan (p ^ m)) χ)`, where `QuotSpan` is ℤ_p modulo the span of p^m and
`charRep` makes Γ act through χ.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.PeriodCoefficients
attribute [-instance] _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tilts and period coefficients of p-adic tests: products, comparisons, theories

This file treats the `p`-adic side of the comparison of cohomologies. A `p`-adic test `c`
(`New.Variety.PadicTest`) has a ring `R = c.ProdRing`, a generic ring `R[1/p] = c.GenericRing` and a
tilt `R♭` (`New.Variety.PadicTest.tilt`), an algebra over `O♭ = OFlat`. Here `^` denotes `p`-adic
completion. `S` is an `A_inf`-algebra and `K` is an `S`-algebra.

## Main definitions and results

* `New.Variety.bijective_prod_tilt`: bijectivity of `x ↦ (f x, g x)`, which recognises a product,
  passes from the rings of `p`-adic tests to their tilts.
* `New.Variety.IsPeriodRingPair`: `S` is `p`-torsion-free and `p`-complete, `p` divides the image of
  `ξ`, and `τ` is a unit in `K`.
* `New.Variety.hasPartitions_periodAlg`: a functor `Ψ` with an isomorphism `θ` from the period
  coefficients `asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K` turns a product of two tests into a
  product (`New.Variety.HasPartitions`).
* `New.Variety.CoeffCompBijective.periodAlg_of_almostCoeff`: for an `A_inf`-algebra `S` with
  `IsPeriodRingPair p S K` and `Flat S K`, under base-change hypotheses on `N` and `N'` and with
  `ψ`, `ψ'` perfect and torsion-free, bijectivity of a comparison of cohomology groups
  (`New.Variety.CoeffCompBijective`) passes from the coefficients `b ↦ b ⊗ (O♭ ⊗ S) ⊗ 𝔪`
  (`New.Variety.almostCoeff`) to the coefficients `b ↦ K ⊗ (S ⊗ W(b))^` (`New.Variety.periodAlg`).
  The bridge is the ideal `W(𝔪)` of `A_inf` (`New.Lift.wittOfMaxIdeal`). It reduces to `𝔪` modulo
  `p` and contains `τ` (`New.Period.tau`).
* `New.Variety.primitiveMap`: the `O♭`-algebra map `O♭ ⊗_{𝔽_p} LC(Spec R[1/p]) → R♭` that extends
  `New.Variety.locConstToTilt`, where `LC` denotes locally constant functions.
* `New.Variety.tiltTheory`: with coefficients `R ↦ R♭ ⊗_{O♭} M`, a theory (`New.Variety.Theory`)
  along `New.Variety.genericTestOver`.

Notions from other files:
* `New.Period.OFlat`: the ring `O♭`, the inverse limit of `O_C / p` along `x ↦ x ^ p`.
* `New.Variety.IsPerfectTorsionFree b`: the `O♭`-algebra `b` is perfect, and `pFlat`, the class of
  `ξ` modulo `p`, is a non-zero-divisor on it.
* `New.Variety.CoeffCompBijective β α F`: the comparison of cohomology groups along `β` and `α` is
  bijective in every degree for the coefficients `F`.
* `New.Variety.moduleCoeff F`: a functor `F` to modules, read as a functor to abelian groups, to
  serve as coefficients of cohomology.

## Relation to the literature

Known; see `Lib.PadicComparison.Descent.TestCovers` and `Lib.PadicComparison.HodgeTate.PeriodMap`
for sources.
-/

noncomputable section

namespace New.Variety

/-!
## Products of p-adic tests under tilting and product-preserving functors

A product of two objects is recognised here by the map `x ↦ (f x, g x)` being bijective.
-/

section TiltProducts

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.GRHReadable.New.Variety.PadicTest _root_.Perfection _root_.Equiv _root_.GRHReadable.Function _root_.Function

/-- Tilting keeps the product of two tests: if maps of `p`-adic tests `f : c ⟶ d` and `g : c ⟶ d'`
present the ring of `c` as the product of the rings of `d` and `d'`, then the induced maps present
the tilt of `c`, read as an `O♭`-module (`asModules tilt`), as the product of the tilts of `d` and
`d'`. -/
lemma bijective_prod_tilt {p : ℕ} [ThePrime p] {c d d' : PadicTest} (f : c ⟶ d) (g : c ⟶ d')
    (hfg : Bijective fun x : c.ProdRing ↦ (f.toRingHom x, g.toRingHom x)) :
    Bijective fun x : (asModules tilt).obj c ↦
      ((asModules tilt).map f x, (asModules tilt).map g x) := by
  -- As a set, the tilt of a test is the set of sequences `x` in its ring with
  -- `x (n + 1) ^ p = x n`, and such sequences in a product are pairs of such sequences.
  let e {b : PadicTest} : Perfection b.ProdRing p ≃ tilt.obj b :=
    (quotientMulEquiv p (Ideal.span {(p : b.ProdRing)})).toEquiv
  let seqs : (ℕ → c.ProdRing) ≃ (ℕ → d.ProdRing) × (ℕ → d'.ProdRing) :=
    (ofBijective _ hfg.comp_left).trans
      (arrowProdEquivProdArrow ℕ (fun _ ↦ d.ProdRing) (fun _ ↦ d'.ProdRing))
  have compatible_iff (x : ℕ → c.ProdRing) : (∀ n : ℕ, x (n + 1) ^ p = x n) ↔
      (∀ n : ℕ, (seqs x).fst (n + 1) ^ p = (seqs x).fst n) ∧
        ∀ n : ℕ, (seqs x).snd (n + 1) ^ p = (seqs x).snd n := by
    simp [seqs, forall_and, ← hfg.injective.eq_iff]
  let perf : Perfection c.ProdRing p ≃ Perfection d.ProdRing p × Perfection d'.ProdRing p :=
    (seqs.subtypeEquiv compatible_iff).trans subtypeProdEquivProd
  -- By definition of the tilt of a map, the map in question composed with `e` is `perf` followed
  -- by `e × e`.
  exact (e.bijective_comp _).mp (perf.trans (e.prodCongr e)).bijective

end TiltProducts

/-!
## Period ring pairs and additivity of period coefficients

Let `S` be an `A_inf`-algebra and `K` an `S`-algebra. The period coefficient sends a `p`-adic test
with ring `R` to `K ⊗ (S ⊗ W(R♭))^`, where `^` is `p`-adic completion. `Ψ` is any functor
isomorphic to it.
-/

/-! ## Passing bijectivity from almost coefficients to period coefficients -/

/-!
## Near-zero submodules and the generic fibre of a p-adic test

* `New.Variety.PadicTest.nearZeros`: the submodule of near-zero elements.
* `New.Variety.PadicTest.bijective_locConstAlg_map_algebraMap`: locally constant functions on
  `Spec R` and on `Spec R[1/p]` correspond.
* `New.Variety.genericTestOver`: the functor `c ↦ R[1/p]` to tests over `Ω`.
-/

section TiltedTheoryA

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.PrimeSpectrum _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CommRingCat _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Variety.PadicTest _root_.CategoryTheory.MonoidalCategory _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.RingHom _root_.LocallyConstant _root_.Submodule _root_.CommAlgCat _root_.ZMod

variable {p : ℕ} [ThePrime p] (c : PadicTest) (I : Ideal c.GenericRing)
  {S X : Type _} [CommRing S] [AddCommMonoid X]

/-- For an additive functor `F` of modules, `moduleCoeff F` is additive. -/
instance instAdditiveModuleCatAddCommGrpCatModuleCoeff (F : ModuleCat S ⥤ ModuleCat S) [F.Additive] : (moduleCoeff F).Additive :=
  instAdditiveComp ..

/-- Near-zero elements. Let `κ f` be submodules of `X` indexed by maps of tests `f : c ⟶ d`, and
let `I` be an ideal of `R[1/p] = c.GenericRing`. This is the submodule of the `y` for which some
`a ∈ I` has `y ∈ κ f` whenever `f` makes `1 - a` a unit. -/
def PadicTest.nearZeros [Module S X] (κ : ∀ {d : PadicTest}, (c ⟶ d) → Submodule S X) :
    Submodule S X where
  carrier :=
    {y : X | ∃ a ∈ I, ∀ (d : PadicTest) (f : c ⟶ d), IsUnit (mapGeneric f (1 - a)) → y ∈ κ f}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    -- `1 - (a + (1 - a) * b) = (1 - a) * (1 - b)` is a unit only where both factors are.
    refine ⟨a + (1 - a) * b, I.add_mem ha (I.mul_mem_left _ hb), fun d f hf ↦ ?_⟩
    rw [← sub_sub, ← mul_one_sub, map_mul, IsUnit.mul_iff] at hf
    exact add_mem (hx d f hf.1) (hy d f hf.2)
  smul_mem' s y := fun ⟨a, ha, hy⟩ ↦ ⟨a, ha, fun d f hf ↦ (κ f).smul_mem s (hy d f hf)⟩

variable (Ω : Type) [CommRing Ω] [Algebra Ω ℂ_[p]]

/-- Every locally constant function on `Spec R[1/p]` with values in `ZMod p` extends uniquely to
`Spec R`, for the ring `R = c.ProdRing` of a `p`-adic test. -/
lemma PadicTest.bijective_locConstAlg_map_algebraMap :
    Function.Bijective (locConstAlg.map (ofHom (algebraMap c.ProdRing c.GenericRing))).hom := by
  -- `R → R[1/p]` is injective, so the map of spectra has dense image.
  have h_dense : DenseRange (PrimeSpectrum.comap (algebraMap c.ProdRing c.GenericRing)) :=
    (denseRange_comap_iff_ker_le_nilRadical _).mpr
      (bot_le.trans' c.eq_zero_of_algebraMap_genericRing)
  refine ⟨fun x y hxy ↦ coe_injective ?_, comapAddMonoidHom_surjective_of_isComparableRing _
    (c.isTest.isComparableRing_of_associated exists_associated_localization)⟩
  exact h_dense.equalizer x.continuous y.continuous (coe_inj.mpr hxy)

/-- The functor sending a `p`-adic test with ring `R` to `R[1/p]`, a test over `Ω` with algebra
structure through `Ω → ℂ_p`. -/
def genericTestOver : PadicTest ⥤ TestOver Ω :=
  ObjectProperty.lift _ (genericAlg ⋙ restrictAlg Ω (ℂ_[p])) (·.isTest.localization)

end TiltedTheoryA

/-!
## Locally constant functions into the tilt and the theory R♭ ⊗ M

Take an ideal `I` of `R[1/p]`. The maps of tests that kill `I` are those whose tilt factors through
the perfect quotient of `R♭` by the ideal `New.Variety.PadicTest.tiltNearZeros`.
-/

section TiltedTheory

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.PrimeSpectrum _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.CommRingCat _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.PadicTest _root_.CategoryTheory.MonoidalCategory _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.RingHom _root_.IsLocalization _root_.CategoryTheory.Functor.IsLocalization _root_.IsLocalization.Away _root_.NeZero _root_.Perfection _root_.LocallyConstant _root_.Submodule _root_.CommAlgCat _root_.ZMod

section

variable {p : ℕ} [ThePrime p] (c : PadicTest) (I : Ideal c.GenericRing)

/-- The ideal of the tilt `R♭` of `c` of the elements `y` for which some `a ∈ I` has `g♭ y = 0`
for every map of tests `g` that makes `1 - a` a unit, `g♭` the map of tilts: the near-zero
elements (`PadicTest.nearZeros`) for the kernels of the maps of tilts. -/
def PadicTest.tiltNearZeros : Ideal (TiltRing c) :=
  c.nearZeros I fun g ↦ ker (tilt.map g).hom

/-- For a `p`-adic test `c` with ring `R = c.ProdRing`, the natural map of `𝔽_p`-algebras from the
locally constant functions `Spec R[1/p] → 𝔽_p` to the tilt `R♭`. A function is extended to
`Spec R`, restricted to `Spec (R/p)` and read as the element `x` of `R/p` whose germ at each prime
is the value there. It goes to the constant sequence `(x, x, …)`, which lies in `R♭` because
`t ^ p = t` in `𝔽_p`. -/
def locConstToTilt : genericTest ⋙ testIncl ⋙ locConstAlg ⟶ tilt ⋙ restrictAlg (ZMod p) OFlat := by
  let (c : PadicTest) : Algebra (ZMod p) (ModP c.ProdRing p) := algebra ..
  -- `φ c` reads a locally constant function `x` on `Spec (R/p)` as the element of `R/p` whose germ
  -- at each prime `q` is the constant `x q`; here `R = c.ProdRing`.
  choose φ hφ using fun c : PadicTest ↦
    exists_ringHom_of_locallyConstant (ZMod p) (ModP c.ProdRing p)
  -- First map: extend a locally constant function from `Spec R[1/p]` to `Spec R` (the inverse of
  -- restriction). Second map: restrict it to `Spec (R/p)`, read it by `φ` as an element of `R/p`,
  -- and take the constant sequence.
  refine (NatIso.ofComponents (F := ringFunctor ⋙ locConstAlg)
      (G := genericTest ⋙ testIncl ⋙ locConstAlg)
      (fun c ↦ isoMk (.ofBijective
        (locConstAlg.map (ofHom (algebraMap c.ProdRing c.GenericRing))).1
        c.bijective_locConstAlg_map_algebraMap))
      fun _ ↦ ?restrict).inv ≫
    { app c := ConcreteCategory.ofHom (.mk'
        (.codRestrict (.pi fun _ ↦ (φ c).comp (locConstAlg.map (ofHom (mk _))).1.1) (subring ..)
          fun x n ↦ ?root) (map_smul _))
      naturality c d f := ?natural }
  case restrict => exact (locConstAlg.map_commSq ⟨hom_ext (ext (mapGeneric_algebraMap _))⟩).w.symm
  -- The constant sequence lies in the tilt, because `t ^ p = t` in `ZMod p`.
  case root => exact (map_pow (φ c) ..).symm.trans (congrArg _ (ext fun _ ↦ ZMod.pow_card _))
  case natural =>
    -- Compare the images in the localisation of `d.ProdRing/p` at each prime `q`; by `hφ` both are
    -- the value of the function at the image of `q`.
    ext x
    refine ext fun n ↦ toPiLocalization_injective _ (funext fun q ↦ .trans ?_
      (Localization.localRingHom_to_map _ _ (quotientMap _ f.1 (by simp)) (comap_asIdeal ..) _))
    erw [hφ, eq_comm, ← RingHom.comp_apply, ext_zmod (.comp ..)]
    exact .symm (hφ ..)

/-- The functor from test rings to `O♭`-algebras sending `A` to `O♭ ⊗_{𝔽_p} LC(A)`, where `LC(A)` is
the ring of locally constant functions `Spec A → 𝔽_p`. -/
abbrev oFlatLocConst : TestRing ⥤ CommAlg OFlat := (testIncl ⋙ locConstAlg) ⋙ algBaseChange OFlat

/-- The natural map of `O♭`-algebras `O♭ ⊗_{𝔽_p} LC(Spec R[1/p]) → R♭` for `p`-adic tests with
ring `R`, where `LC` denotes the locally constant `𝔽_p`-valued functions. It is the extension of
`locConstToTilt` to `O♭`-algebras, its transpose under base change to `O♭`. -/
def primitiveMap : genericTest ⋙ oFlatLocConst ⟶ tilt :=
  (baseChangeTranspose (genericTest ⋙ testIncl ⋙ locConstAlg) tilt).invFun locConstToTilt

/-- Let `f : c ⟶ d` be a map of `p`-adic tests and `I` an ideal of the generic ring `R[1/p]` of `c`.
Suppose the map of tilts `f♭` kills the ideal `PadicTest.tiltNearZeros c I`, which consists of the
elements `y` of the tilt `R♭` for which some `a ∈ I` has `g♭ y = 0` for every map of tests `g` out
of `c` that makes `1 - a` a unit. Then the induced map `mapGeneric f` of generic rings kills `I`. -/
lemma PadicTest.le_ker_of_tiltNearZeros_le_ker {d : PadicTest} (f : c ⟶ d)
    (hf : c.tiltNearZeros I ≤ ker (tilt.map f).hom) : I ≤ ker (mapGeneric f) := by
  -- Up to a unit `a` comes from some `r` in `c.ProdRing`, and it is enough that every `p ^ n`
  -- divides `f r`. An idempotent `e` with `r ∣ e * p ^ n` and `p ^ n ∣ (1 - e) * r` lies in `I`;
  -- its constant sequence lies in `c.tiltNearZeros I`, so `f e` vanishes modulo `p`, `1 - f e` is
  -- a unit and `p ^ n ∣ f r`.
  intro a ha
  let ι : c.ProdRing →+* c.GenericRing := algebraMap c.ProdRing c.GenericRing
  obtain ⟨r, hr⟩ : ∃ r : c.ProdRing, Associated (ι r) a := exists_associated_localization a
  suffices h_zero : f.toRingHom r = 0 from
    mem_of_dvd _ hr.dvd (by rw [mem_ker, mapGeneric_algebraMap, h_zero, map_zero])
  refine eq_of_forall_pow_dvd_sub (p : d.ProdRing) fun n ↦ ?_
  obtain ⟨e, he, h_dvd, h_dvd'⟩ :
      ∃ e : c.ProdRing, IsIdempotentElem e ∧ r ∣ e * p ^ n ∧ (p : c.ProdRing) ^ n ∣ (1 - e) * r :=
    c.isTest.isComparableRing r (p ^ n)
  -- As `a ∣ r ∣ e * p ^ n` and `p` is a unit of `c.GenericRing`, the idempotent `e` lies in `I`.
  have h_dvd_image : ι r ∣ ι e * ι p ^ n := by simpa only [map_mul, map_pow] using map_dvd ι h_dvd
  have he_mem : ι e ∈ I := I.mem_of_dvd
    (hr.dvd'.trans ((algebraMap_pow_isUnit (p : c.ProdRing) n).dvd_mul_right.mp h_dvd_image)) ha
  -- The constant sequence `ε = (e, e, …)` lies in the tilt, as `e ^ p = e`, and it dies wherever
  -- `1 - e` is a unit.
  let ε : TiltRing c := ⟨fun _ ↦ e, fun _ ↦ congrArg _ (he.pow_eq (NeZero.ne p))⟩
  have hε : ε ∈ c.tiltNearZeros I := by
    refine ⟨ι e, he_mem, fun d' g hg ↦ ?_⟩
    -- `1 - e` is idempotent, so its image is `1` where it is a unit, and then `g e = 0`.
    have h_one : mapGeneric g (1 - ι e) = 1 := hg.mul_eq_left.mp ((he.map ι).one_sub.map _).eq
    rw [_root_.map_sub, map_one, sub_eq_self, c.mapGeneric_algebraMap g e] at h_one
    have h_kill : g.toRingHom e = 0 := d'.eq_zero_of_algebraMap_genericRing _ h_one
    -- Every coordinate of `g♭ ε` is the class of `g e = 0`.
    exact Subtype.ext (funext fun _ ↦ (congrArg (Ideal.Quotient.mk _) h_kill).trans (map_zero _))
  -- So `f♭ ε = 0`, and its zeroth coordinate says that `f e` vanishes modulo `p`.
  have h_mod : f.toRingHom e ∈ Ideal.span {(p : d.ProdRing)} := eq_zero_iff_mem.mp <|
    (congrArg (Perfection.coeff (ModP d.ProdRing p) p 0) (hf hε)).trans (map_zero _)
  -- Then `f e` lies in the Jacobson radical, `1 - f e` is a unit, and `p ^ n ∣ (1 - f e) * f r`
  -- gives `p ^ n ∣ f r`.
  have h_unit : IsUnit (1 - f.toRingHom e) := by
    simpa [neg_add_eq_sub] using mem_jacobson_bot.mp (HenselianRing.jac h_mod) (-1)
  exact h_unit.dvd_mul_left.mp (by simpa using map_dvd f.toRingHom h_dvd')

/-- For an ideal `I` of the generic ring `R[1/p]` of `c`, the quotient of the tilt `R♭` by the
ideal `PadicTest.tiltNearZeros c I` is perfect. -/
lemma PadicTest.perfectRing_quotient_tiltNearZeros :
    PerfectRing (TiltRing c ⧸ c.tiltNearZeros I) p := by
  -- The ideal is radical, since the kernel of a map to a reduced ring is radical.
  have h_reduced : IsReduced (TiltRing c ⧸ c.tiltNearZeros I) := by
    refine (isRadical_iff_quotient_reduced _).mp fun y hy_rad ↦ ?_
    obtain ⟨n, a, ha, hy_pow⟩ : ∃ n : ℕ, ∃ a ∈ I, ∀ (d : PadicTest) (f : c ⟶ d),
        IsUnit (mapGeneric f (1 - a)) → y ^ n ∈ ker (tilt.map f).hom := hy_rad
    refine ⟨a, ha, fun d f hf ↦ ?_⟩
    have : IsReduced (tilt.obj d) := isReduced_of_perfectRing (isPerfectTorsionFree_tilt d).left
    exact isRadical_bot.comap _ ⟨n, hy_pow d f hf⟩
  -- Every class is a `p`-th power, since the tilt itself is perfect.
  refine perfectRing_of_pow_surjective natCast_eq_zero_of_algebra_oFlat fun z ↦ ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, rfl⟩ : ∃ x : TiltRing c, x ^ p = y :=
    c.isPerfectTorsionFree_tilt.left.bijective_frobenius.surjective y
  exact ⟨Ideal.Quotient.mk _ x, (map_pow _ x p).symm⟩

/-- Let `M` be an `O♭`-module and `J = PadicTest.tiltNearZeros c I`. Let `x ∈ R♭ ⊗_{O♭} M` have
image zero in `(R♭ ⧸ J) ⊗ M`. Then the same holds for `x` and the maps `g♭ ⊗ M`, `g♭` the map of
tilts: for some `a ∈ I`, `(g♭ ⊗ M) x = 0` for every map of tests `g` that makes `1 - a` a unit. -/
lemma PadicTest.mem_nearZeros_of_rTensor_eq_zero (M : ModuleCat OFlat) (x : TiltRing c ⊗[OFlat] M)
    (hx : (mkₐ OFlat (c.tiltNearZeros I)).toLinearMap.rTensor M x = 0) :
    x ∈ c.nearZeros I fun {d : PadicTest} (f : c ⟶ d) ↦
      ((tilt ⋙ tensorCoeff M).map f).hom.ker := by
  let J : Submodule OFlat (TiltRing c) := (c.tiltNearZeros I).restrictScalars OFlat
  -- By right exactness `x` is a sum of tensors `y ⊗ m` with `y` in `J`. The set is written in the
  -- form used by `range_map_eq_span_tmul`.
  have h_span : x ∈ Submodule.span OFlat
      {t : TiltRing c ⊗[OFlat] M | ∃ (y : J) (m : M), J.subtype y ⊗ₜ LinearMap.id m = t} :=
    (range_map_eq_span_tmul ..).le ((rTensor_mkQ M J).le hx)
  -- Each `y ⊗ m` with `y ∈ J` dies along the maps along which `y` dies.
  refine mem_span.mp h_span _ ?_
  rintro _ ⟨⟨y, a, ha, hy⟩, m, rfl⟩
  refine ⟨a, ha, fun d f hf ↦ ?_⟩
  -- The map `f♭ ⊗ M` sends `y ⊗ m` to `f♭ y ⊗ m = 0`.
  exact (congrArg (fun z : tilt.obj d ↦ z ⊗ₜ[OFlat] m) (hy d f hf)).trans (zero_tmul _ m)

end

end TiltedTheory

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.PerfectLine
attribute [-instance] _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The perfect projective line glued from two perfect discs has the cohomology of a point

The perfect projective line on p-adic tests S is a model on which classes on ℙ¹ are computed. Its
two discs are represented in the tilt S^♭ by O^♭[ℚ≥0], and its torus by O^♭[ℚ].

* `New.Variety.PerfectLine.gluing`: the gluing map ℤ[torus ⊔ point] → ℤ[two discs]; it is injective
  (a monomorphism). Its cokernel plays the role of the perfect line with the point ∞ killed.
* `New.Variety.PerfectLine.oneSub_comp_gluing`: the operators 1 − (T^s ↦ χ(s) T^s) commute with the
  gluing map.
* `New.Variety.PerfectLine.isCohomEquiv_gluing_tilt`,
  `New.Variety.PerfectLine.isCohomEquiv_gluing_generic`: over each test c the gluing map induces
  bijections on cohomology. This holds for coefficients G(S^♭), where G is built from an O^♭-module
  N and is assumed acyclic on perfect rings. It also holds for S[1/p].
* `New.Variety.PerfectLine.subsingleton_H_cokernel_gluing`: then M ⊗ cokernel has no cohomology, for
  every M with flat values.

Idea: all cohomology is in degree 0, where the map is the splitting of a Laurent polynomial into two
parts according to the sign of the exponent. `New.Period.OFlat` is O^♭, the tilt of the ring of
integers O_C of ℂ_p.

Notions from other files:
* `New.Variety.PadicTest`: A p-adic test: a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product.
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A). ℤ[Y] has flat base change (`HasFlatBaseChange`) when tensoring by a
  flat module M commutes with its cohomology with module coefficients.

## Relation to the literature

Known; see `Lib.Cohomology.ProjectiveLine.ConstantLineFormula` for sources.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.Function _root_.Function _root_.AddMonoidAlgebra _root_.GRHReadable.New.Period _root_.CategoryTheory.MonoidalCategory _root_.GRHReadable.New.Variety.PadicTest _root_.NNRat
open _root_.CommAlgCat hiding of

/-- The objectwise tensor product of two functors with flat values has flat values. -/
instance instHasFlatValuesObjAbFunctorFunctorAbTensor {C : Type 1} [Category C] {F A : AbFunctor C} [HasFlatValues F] [HasFlatValues A] :
    HasFlatValues (abTensor F A) := by
  refine ⟨fun c ↦ ?_⟩
  -- The field `HasFlatValues.flat` is not an instance, so the two facts are stated here.
  have h_flat_F : Module.Flat ℤ (F.obj c) := HasFlatValues.flat c
  have h_flat_A : Module.Flat ℤ (A.obj c) := HasFlatValues.flat c
  exact .instTensorProduct

namespace PerfectLine

variable {p : ℕ} [ThePrime p]
  (χ : Multiplicative ℚ →* OFlat) {S : Type} [AddCommMonoid S]
  (f : S →+ ℚ) (g : ℚ≥0 →+ ℚ) {b b' : CommAlg OFlat} (a : ULift.{1} Bool)
  (X : PadicTest ⥤ Type 1 := onePointFunctor PadicTest)

/-! ### The discs, the torus and the gluing map -/

variable (B : ULift.{1} Bool → CommAlg OFlat)
  (ψ : CommAlg OFlat ⥤ CommAlg OFlat := 𝟭 (CommAlg OFlat))

/-- For O^♭-algebras B_i indexed by Bool and an endofunctor ψ of O^♭-algebras (default the
identity), the functor S ↦ ⊔_i Hom(ψ(B_i), S^♭) on p-adic tests. -/
abbrev tiltPointsSum : PadicTest ⥤ Type 1 := sigma fun a ↦ tilt ⋙ reprBy (ψ (B a))

/-! ### Origins, the operator 1 − Δ, and injectivity of the gluing map -/

open _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.LinearEquiv _root_.GRHReadable.New.Variety.H _root_.GRHReadable.New.Variety.Comparison

end PerfectLine

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Geometry.PointsOfProperSchemes
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousConstSMul_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceDiscreteUnits _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.ProjSpace.coordRatio_mul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.baseChange_map _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Functors of points of proper schemes: closed loci, atlases and descent of relations

Schemes over `Spec R` are studied through their functors of points. The functor of points of a
proper scheme is proper and separated. On comparable rings (`New.Variety.IsComparableRing`), its
points all come from one affine scheme. If the scheme is smooth of relative dimension `d` after base
change to `k`, it also has an étale atlas.

## Main definitions and results

* `New.Variety.exists_ideal_le_ker_iff_factors`: for a closed immersion `i : Z ⟶ X` and a point `a`
  of `X` with values in `S`, one ideal `I` of `S` describes the ring maps `γ : S →+* B` along which
  `a` lands in `Z`, namely those that kill `I`. It is finitely generated if `i` is of finite
  presentation.
* `New.Variety.exists_locallyOfFiniteType_forall_factors`: a proper scheme `X` over `Spec R`
  receives a morphism `Spec T ⟶ X` from one affine scheme, locally of finite type, through which
  every point with values in a comparable ring (`New.Variety.IsComparableRing`) factors.
* `New.Variety.isProperOver_pointsToBase`: the functor of points of `X` over `R` satisfies
  `New.Variety.IsProperOver`.
* `New.Variety.isSeparatedFunctor_algPointsOf`: for an `R`-algebra `k` and a proper scheme `W` over
  `Spec R`, the points of `W` with values in `k`-algebras form a separated functor
  (`New.Variety.IsSeparatedFunctor`).
* `New.Variety.hasAtlas_algPointsOf`: if moreover `W` is smooth of relative dimension `d` after base
  change to `k`, the functor has an atlas of dimension `d`.
* `New.Variety.isAffinelyCovered_algPointsOf`: on rings satisfying `New.Variety.IsComparableRing`,
  one affine scheme surjects onto the points of a proper `W`.
* `New.Variety.exists_hom_of_rel` builds a homomorphism A → B of commutative group objects over S
  from a homomorphism f : W → B and a relation between T-points of W and of A. The relation is
  stable under pull-back and subtraction, compatible with f, and defined on an fpqc cover of A.

Notions from other files:
* `New.Variety.IsComparableRing`, applied to the identity map of a ring: for any a, b in the ring
  there is an idempotent e with a ∣ e * b and b ∣ (1 - e) * a.
* `New.Variety.pointsToBase`: For a morphism s: X → Spec R, the map from the functor of points of X
  to the functor A ↦ Hom(R, A) that sends x ∈ X(A) to the ring map R → A of s∘x.
* `New.Variety.HasAtlas`: X is separated and has finitely many charts, each with exactly d étale
  coordinates, that contain every field-valued point.
* `New.Variety.IsOpenSubfunctor`: V is an open subfunctor of X: each x ∈ X(A) has an ideal I of A
  such that, for φ: A → B, φ(x) ∈ V(B) iff φ(I)B = B.
* `New.IsAdditive`: The morphism f : A → B of commutative group objects is a homomorphism: composing
  with f is additive on U-points for every U.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` and `Lib.PadicComparison.HodgeTate.PeriodMap` for
sources.
-/

/-! ## Morphisms of spectra over a base and algebra maps -/

/-! ## The ideal cutting out the locus of a closed subscheme -/

/-! ## Properness of the functor of points of a proper scheme -/

/-!
## Separatedness, affine covers and étale atlases for points

The passage from schemes to functors of points: for a scheme `W` over `Spec R` and an `R`-algebra
`k`, `New.Variety.algPointsOf k R W` sends a `k`-algebra `A` to `W(A)`.

* `New.Variety.isOpenSubfunctor_of_landsIn`: the points that land in an open subset form an open
  subfunctor.
-/

section ProperAtlas

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.PrimeSpectrum _root_.AlgebraicGeometry.PrimeSpectrum _root_.AlgebraicGeometry.Spec _root_.CategoryTheory.Limits.pullback _root_.CategoryTheory.Over _root_.CategoryTheory.Category _root_.RingHom _root_.CommAlgCat _root_.AlgebraicGeometry.HasRingHomProperty _root_.ULift _root_.CategoryTheory.ULift

namespace New.Variety

variable {k : Type} [CommRing k] {R : CommRingCat} [Algebra R k] {W : Over (Spec R)}

/-- If `W` is proper over `Spec R`, its functor of points on `k`-algebras is separated: the locus
where two points of `W` with values in `A` agree is cut out by an ideal of `A`. -/
instance isSeparatedFunctor_algPointsOf [IsProper W.hom] :
    IsSeparatedFunctor (algPointsOf k R W) := by
  refine ⟨fun A ⟨x⟩ y ↦ ?_⟩
  -- the ideal that cuts out the coincidence of the underlying morphisms of schemes
  obtain ⟨I, hI⟩ := (isProperOver_pointsToBase W.hom).diagonal_closed _ ⟨x.left⟩ ⟨y.down.left⟩
  refine ⟨I, fun B φ ↦ Iff.trans ⟨fun h_eq ↦ ?_, fun h_eq ↦ ?_⟩
    (hI (.of B) (CommRingCat.ofHom (φ.hom : A →+* B)))⟩
  · exact congrArg (fun p : PointsIn W B ↦ up p.down.left) h_eq
  · exact PointsIn.eq_of_left_eq (congrArg down h_eq)

section SmoothAtlas

/-- If `W` is proper over `Spec R` and its base change to `k` is smooth of relative dimension `d`,
the functor of points of `W` on `k`-algebras has an atlas of dimension `d`: it is separated, and
finitely many charts with `d` étale coordinates contain all its field-valued points. -/
lemma hasAtlas_algPointsOf (d : ℕ) [IsProper W.hom]
    [hW : SmoothOfRelativeDimension d (snd W.hom (specMap (algebraMap R k)))] :
    HasAtlas d (algPointsOf k R W) := by
  -- A point `x` of `W` with values in a `k`-algebra is a point `t x` of the base change `Wₖ`. Each
  -- point of `Wₖ` has a standard smooth affine neighbourhood, which is a chart; `Wₖ` is compact.
  let b : Spec (.of k) ⟶ Spec R := specMap (algebraMap R k)
  let t {A : CommAlg k} (x : PointsIn W A) : Spec (.of A) ⟶ Limits.pullback W.hom b :=
    lift x.down.left (specMap (algebraMap k A)) (left_comp_hom x)
  have t_fst {A : CommAlg k} (x : PointsIn W A) : t x ≫ fst W.hom b = x.down.left := lift_fst ..
  have t_snd {A : CommAlg k} (x : PointsIn W A) :
      t x ≫ snd W.hom b = specMap (algebraMap k A) := lift_snd ..
  have t_map (A B : CommAlg k) (φ : A ⟶ B) (x : PointsIn W A) :
      t (x.map φ) = specMap φ.hom ≫ t x := by
    apply pullback.hom_ext
    · rw [assoc, t_fst, t_fst, PointsIn.map_left]
    · -- `φ` commutes with the structure maps from `k`.
      rw [assoc, t_snd, t_snd, ← φ.hom.comp_algebraMap]
      exact Spec.map_comp (CommRingCat.ofHom _) (CommRingCat.ofHom _)
  -- An open neighbourhood `V z` of each `z`, and a chart `a z` for the points that land in it.
  choose V hV a ha using exists_etaleChart_of_smooth d t t_fst t_snd t_map
  obtain ⟨T, hT⟩ := finite_cover_nhds fun z ↦ (V z).isOpen.mem_nhds (hV z)
  refine ⟨T.card, fun i ↦ a (T.equivFin.symm i), fun K hK x ↦ ?_⟩
  -- A point with values in a field lies in an open set as soon as its closed point does.
  let : Field K := hK.toField
  obtain ⟨z, hzT, hz⟩ : ∃ z ∈ T, t x (IsLocalRing.closedPoint K) ∈ V z := by
    simpa using Set.eq_univ_iff_forall.1 hT (t x (IsLocalRing.closedPoint K))
  have h_mem : x ∈ (a z).locus.obj K := by rwa [ha, landsIn_iff_mem]
  exact ⟨T.equivFin ⟨z, hzT⟩, by simpa using h_mem⟩

end SmoothAtlas

end New.Variety

end ProperAtlas

/-!
## Homomorphisms from relations total on an fpqc cover

`New.Variety.exists_hom_of_rel` uses that representable functors are sheaves for the fpqc topology.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.Theorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasFlatValuesObjAbFunctorFunctorAbTensor _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.TestCohomology end GRHReadable.New.Variety.TestCohomology
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Proper base change over AIC valuation rings and its consequences for ℤ/ℓ-cohomology

Spaces are functors on rings. A space is proper over `A` (`New.Variety.IsProperOver`) if its
diagonal is cut out by ideals and a valuative criterion holds with one universal point.
`New.Variety.TestOver` A is the category of A-algebras that are test rings (absolutely integrally
closed reduced rings where any two elements are comparable for divisibility after splitting by an
idempotent; `testIncl` includes them in rings), `New.Variety.H` N F n is Extⁿ(N, F) among functors
to abelian groups, and the coefficients are ℤ/ℓ for a prime ℓ invertible in the base. The file
proves proper base change over an absolutely integrally closed local domain that is a valuation ring
and derives three consequences: injectivity of restriction to the residue fibre, invariance of
cohomology under extension of algebraically closed fields, and openness of zero sets of classes.
These results then give detection at points for coefficients that are ℤ/ℓ on the zero locus of a
family of ideals, in the form used to prove that Leray–Hirsch maps are bijective.

## Main definitions and results

* `New.Variety.IsProperOver.proper_base_change`: for `Y` proper over an absolutely integrally closed
  valuation ring `A` in which `ℓ` is invertible, the closed fibre of `Y` has the cohomology of `Y`.
* `New.Variety.IsProperOver.injective_map_residue`: over an absolutely integrally closed local
  domain that is a valuation ring, a class is determined by its restriction to the fibre over the
  residue field.
* `New.Variety.IsProperOver.isTestCohomEquiv_field_extension`: cohomology does not change under an
  extension `S → T` of algebraically closed fields over `R`.
* `New.Variety.IsProperOver.isOpen_zero_set_and_eq_zero`: over a test ring, the primes at which a
  class vanishes form an open set, and a class that vanishes at every prime is zero.
* `New.Variety.IsDetectedAtPoints`: the property of a coefficient F that classes over a test are
  detected at the residue fields of its primes (zero sets are open, and a class that vanishes at
  every prime is zero), and that extending a field test changes nothing; a structure with one field
  for each of these two properties.
* `New.Variety.IdealFamily.isDetectedAtPoints_of_proper`: for X proper over ℤ and I a family of
  ideals on X × Spec A, a coefficient that is ℤ/ℓ on the locus I = 0, this locus being dense, has
  that property. Idea: the locus W = {I = 0} is proper over A, and over a test c the cohomology with
  coefficients F is that of W_c with coefficients ℤ/ℓ.

Notions from other files:
* `New.Variety.IsAbsIntegrallyClosedLocal`: A is an absolutely integrally closed local domain: a
  local domain in which every monic polynomial of positive degree has a root.
* `New.Variety.IsCohomEquiv`: α : N' → N induces bijections Extⁿ(N, F) → Extⁿ(N', F) for all n.
* `New.Variety.locConstCoeff` Λ: the coefficient on test rings given by the locally constant
  functions Spec B → Λ.
* `New.Variety.IsTestCohomEquiv` Λ u: the map u of functors on rings, restricted to test rings,
  induces such bijections for the coefficient `locConstCoeff Λ`.
* `New.Variety.reprBy`: the functor h_A = Hom(A, −) represented by A.
* `New.Variety.IsCohomDense`: U ⊆ Y is dense for F if for every point h_A → Y the inclusion of the
  preimage of U in h_A is such an equivalence.
* `New.Variety.IdealFamily`: For a functor ι from C to commutative rings, ideals I_c of ι(c) such
  that I_b is generated by the image of I_a for every morphism a → b.
* `New.Variety.zeroPoints`: For s: X → h_R and a subset I of R, the subfunctor of points x ∈ X(B)
  whose structure map R → B sends I to 0; `New.Variety.unitPoints`: those whose structure map sends
  every element of I to a unit.

## Relation to the literature

Known result: Proper base change and invariance under extension of algebraically closed fields. Here
the coefficients are constant F_ℓ, the base is an absolutely integrally closed valuation ring, and
properness of a functor (`New.Variety.IsProperOver`) means a closed diagonal and a valuative
criterion. The proof reduces to spaces of places of a field and then uses Zorn's lemma on subrings
with a Mayer–Vietoris splitting, together with Kummer theory. Source: Artin, SGA 4 Exp. XII 5.1,
5.4, 5.5 (1973); Stacks Project Tag 095S; reduction to spaces of places as in Scholze, Étale
cohomology of diamonds (2017), Thm 19.2 and Lemma 19.4, after Huber, Math. Ann. 295 (1993).
-/

noncomputable section

/-!
## Proper base change over absolutely integrally closed valuation rings

Proper base change for ℤ/ℓ-cohomology on test rings. The proof works on spaces of places:
* `ResiduePlace.ValuativeLift s ξ`: for a point `ξ ∈ Y(P)`, with `P` absolutely flat with
  algebraically closed residue fields, a lift of `ξ` to the product of the valuation rings of all
  places of `P`.
* `ResiduePlace.placeSpace z`, `ResiduePlace.placeSpaceMap z`: its space of places, mapping to `Y`;
  `placeGraph x` is the ring of pairs `(t, c)` such that the place `x` gives `t ∈ P` the value `c`.
* `ResiduePlace.killingPlaces z q`: the places that give every element of the ideal `q` the value
  `0`; for `q` maximal, `ResiduePlace.placesFiniteOn z J B` are those among them that are finite
  on the subring `B` of the residue field at `q` and whose structure map kills the ideal `J`.
* `IsAcyclicOver σ Λ`: for `σ : T → h_B` on test rings, the locally constant functions on the
  spectrum of `B` give `H⁰(T, Λ)`, and `Hⁿ(T, Λ) = 0` for `n > 0`.
-/

namespace New.Variety

/-!
## Cohomology under extension of algebraically closed fields and open zero sets

Consequences of proper base change (`New.Variety.IsProperOver.proper_base_change`) for a functor `W`
proper over `R` (`New.Variety.IsProperOver`), with coefficients `ℤ/ℓ` for a prime `ℓ` invertible in
`R`: over an absolutely integrally closed valuation ring a class is determined by the closed fibre,
cohomology does not change under an extension of algebraically closed fields, and over a test ring
the primes at which a class vanishes form an open set.

Here `New.Variety.baseChangeOf s a` is the base change `W_S` along `a : R ⟶ S`,
`New.Variety.baseChangeTransition` is the map `W_T ⟶ W_S` given by a map `S ⟶ T` over `R`, and
`New.Variety.TestCohomology.map` is pull-back of classes.
-/

section FieldExtension

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.RingHom _root_.CommRingCat _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.New.Variety.TestCohomology _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.IsLocalRing _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.PrimeSpectrum _root_.IsLocalRing.PrimeSpectrum _root_.GRHReadable.Set _root_.Set

variable {ℓ n : ℕ} {W : CommRingCat ⥤ Type 1} [ThePrime ℓ] {R S T : CommRingCat} {s : W ⟶ reprBy R}

/-- Let `T` be a test ring with a ring map `a : R ⟶ T`, and `x` a class in `Hⁿ(W_T, ℤ/ℓ)`. If `x`
vanishes on the points of `W_T` at which `b` becomes a unit and on those at which `c` becomes a
unit, then it vanishes on the points at which `b + c` becomes a unit. -/
lemma map_unitPoints_ι_add_eq_zero {T : TestRing} {a : R ⟶ of T.obj}
    {x : H (freeAb.obj (testIncl ⋙ baseChangeOf s a)) (locConstCoeff ⟨ZMod ℓ⟩) n} {b c : T.obj}
    (hb : map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {b}).ι n x = 0)
    (hc : map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {c}).ι n x = 0) :
    map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {b + c}).ι n x = 0 := by
  -- An idempotent `e` with `b ∣ e * c` and `c ∣ (1 - e) * b` cuts the points where `b + c` is a
  -- unit into two disjoint pieces, on one of which `c` is a unit and on the other `b`. By
  -- Mayer–Vietoris a class there is determined by its restrictions to the two pieces.
  let U : Set T.obj → Subfunctor (baseChangeOf s a) := unitPoints (fibreProd.snd s (reprMap a))
  obtain ⟨e, he, h_bc, h_cb⟩ : ∃ e : T.obj, IsIdempotentElem e ∧ b ∣ e * c ∧ c ∣ (1 - e) * b :=
    T.property.isComparableRing b c
  -- `P d` is the set of points at which `(1 - d) * (b + c)` is a unit.
  let P (d : T.obj) : Subfunctor (baseChangeOf s a) := U {(1 - d) * (b + c)}
  have h_piece (d : T.obj) : P d ≤ U {b + c} := unitPoints_singleton_le_of_forall_dvd _ (by simp)
  -- On the intersection `(1 - e) * (b + c)` and `e * (b + c)` are units, but their product is zero:
  -- only the zero ring has such points.
  have h_disj (B : CommRingCat) (k : (P e ⊓ P (1 - e)).toFunctor.obj B) : (0 : B) = 1 := by
    obtain ⟨hk_e, hk_one_sub⟩ := k.property
    have h_prod_eq : (1 - e) * (b + c) * ((1 - (1 - e)) * (b + c)) = 0 := by
      grind [IsIdempotentElem]
    have h_unit := (hk_e _ rfl).mul (hk_one_sub _ rfl)
    rwa [← map_mul, h_prod_eq, map_zero, isUnit_zero_iff] at h_unit
  -- A point of `U {b + c}` that kills `d` lies in `P d`, and the points that kill `e` or `1 - e`
  -- are dense.
  have h_mem_piece {B : CommRingCat} (y : (baseChangeOf s a).obj B) (d : T.obj)
      (hy : IsUnit (baseRingMap (fibreProd.snd s (reprMap a)) y (b + c)))
      (hd : baseRingMap (fibreProd.snd s (reprMap a)) y d = 0) : y ∈ (P d).obj B := by
    rintro _ rfl
    simpa [hd] using hy
  have h_dense : IsCohomDense (locConstCoeff ⟨ZMod ℓ⟩)
      (((P e ⊔ P (1 - e)).preimage (U {b + c}).ι).whisker testIncl) := by
    -- the structure map `T → B` of a point, as a morphism of test rings
    let toT : testIncl ⋙ (U {b + c}).toFunctor ⟶ reprBy T :=
      .mk fun _ ↦ ↾fun y ↦ ⟨⟨baseRingMap (fibreProd.snd s (reprMap a)) y.val⟩⟩
    refine .of_preimage_le (hasPartitions_locConstCoeff.isCohomDense_partition (A := T) _ he)
      toT fun _ y k ↦ ?_
    exact k.imp (h_mem_piece y.val e (y.property _ rfl))
      (h_mem_piece y.val (1 - e) (y.property _ rfl))
  -- `c` divides `(1 - e) * (b + c)`, and `b` divides `e * (b + c)`
  have h_c_dvd : c ∣ (1 - e) * (b + c) := by simp [h_cb, mul_add, dvd_add]
  have h_b_dvd : b ∣ (1 - (1 - e)) * (b + c) := by simp [h_bc, mul_add, dvd_add]
  -- By Mayer–Vietoris it is enough that the restrictions of the class to both pieces vanish.
  have h_restrict_inj := (mayer_vietoris_bijective (Λ := ⟨ZMod ℓ⟩) (h_piece e) (h_piece (1 - e))
    h_dense n h_disj).injective
  refine (map_eq_zero_iff _ h_restrict_inj).mp (Prod.ext ?_ ?_)
  · exact (H.map_map ..).trans (map_unitPoints_ι_eq_zero_of_forall_dvd (by simpa using h_c_dvd) hc)
  · exact (H.map_map ..).trans (map_unitPoints_ι_eq_zero_of_forall_dvd (by simpa using h_b_dvd) hb)

/-- For a class `x` on `W_T`, the ideal of the `b ∈ T` such that `x` vanishes on the points of
`W_T` at which `b` becomes a unit. -/
def unitVanishingIdeal (T : TestRing) (a : R ⟶ of T.obj)
    (x : H (freeAb.obj (testIncl ⋙ baseChangeOf s a)) (locConstCoeff ⟨ZMod ℓ⟩) n) :
    Ideal T.obj where
  carrier := {b : T.obj | map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {b}).ι n x = 0}
  add_mem' hb hc := map_unitPoints_ι_add_eq_zero hb hc
  -- no point makes `0` a unit except over the zero ring
  zero_mem' := hasPartitions_locConstCoeff.eq_zero_of_zero_ring (by simp [unitPoints]) ..
  smul_mem' _ _ hb := map_unitPoints_ι_eq_zero_of_forall_dvd (by simp) hb

end FieldExtension

/-! ## Powers of the projective line; proper base change for coefficients on a zero locus -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Crystalline.DividedPowerEnvelope
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Divided power envelopes, lifts modulo divided powers, and one divided power variable

For a prime `p` (fixed by the class `New.ThePrime p`) and a `p`-torsion-free, `p`-adically
complete ring `S` (`New.Variety.IsCompleteTorsionFree`), `New.Variety.pdIdeal S` is the ideal of the
`x` with `n ! ∣ x ^ n` for all `n`. The file proves lifting results along `S → S ⧸ pdIdeal S`. It
then constructs the divided power envelope of a subset `J` of `T` and proves its universal property.
Finally it treats one divided power variable `z = t - v`.

## Main definitions and results

* `New.Variety.IsCompleteTorsionFree.monoidHom_lift_bijective`,
  `New.Variety.IsCompleteTorsionFree.existsUnique_witt_lift`: multiplicative maps from a perfect
  monoid, and ring maps from a perfect ring via its Witt vectors, lift uniquely from `S ⧸ pdIdeal S`
  to `S`.
* `New.Variety.IsCompletionBijective.comp_bijective`: maps to a `p`-complete ring extend uniquely
  along a map that is bijective modulo every power of `p` (`New.Variety.IsCompletionBijective`).
* `New.Variety.preEnvelope`, `New.Variety.Envelope`: adjoin the `x ^ n / n !`, `x ∈ J`, inside
  `T ⊗ ℚ`, then complete; `New.Variety.Envelope.existsUnique_lift` is the universal property.
* `New.Variety.exists_preEnvelope_basis`: if `T` has the `B`-basis `u a * v ^ n`, the uncompleted
  envelope of `z = t - v` has the basis `u a * z ^ n / n !`.
* `New.Variety.koszulExact_pd_line`: take an endomorphism `γ` that scales the unit `v` by `1 + q`
  with `p ^ 3 ∣ q`. It must also scale each `u a` with `a ≠ 0` by `1 + η` with `p * η ∣ q`, and
  `u 0 = 1`. Then the sequence `0 → B → E → E → 0` given by `γ - 1` is exact after a base change
  that inverts `q`. The proof uses a shift `S` of the basis such that `(γ - 1) S` is `q * v` times
  `1 - p W` for an endomorphism `W`.

Notions from other files:
* `New.Variety.CrysTest`: the category of `p`-torsion-free, `p`-adically complete `S`-algebras
  (`New.Variety.IsCompleteTorsionFree`); an object `E` is read as its underlying ring.
* `New.Variety.KoszulExact`: for a map `i` and an endomorphism `g`, the map `i` is injective, every
  fixed point of `g` lies in the image of `i`, and `z ↦ g z - z` is onto.

## Relation to the literature

Known; see `Lib.PadicComparison.Crystalline.ComparisonMap` for sources.
-/

noncomputable section

/-! ## Lifts modulo divided powers and the divided power envelope -/

section DividedPowerEnvelope

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CommAlgCat _root_.GRHReadable.Ideal _root_.Ideal _root_.Quotient _root_.CategoryTheory.Quotient _root_.Ideal.Quotient _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.CategoryTheory.Algebra _root_.Ideal.Algebra _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Algebra.TensorProduct _root_.Perfection _root_.WittVector _root_.IsScalarTower _root_.nonZeroDivisors _root_.AlgHom _root_.DFunLike

namespace New.Variety

variable {p : ℕ} [hp : ThePrime p] {S : Type}
  {T : Type _} [CommRing S] [CommRing T] [Algebra S T] {x : T}
  {M : Type*} [CommMonoid M] [PerfectRing M p] (E : CrysTest S)

/-! ### Lifting modulo the divided power ideal -/

/-- For p not a unit in S, the ring homomorphism S/𝔡(S) → S/p induced by x ↦ x^p, where 𝔡(S) is
the ideal of elements with divided powers. -/
def frobModPd [Fact ¬IsUnit (p : S)] : S ⧸ pdIdeal S →+* ModP S p :=
  -- The `p`-th power of `x ∈ pdIdeal S` vanishes modulo `p`, because `p ∣ p ! ∣ x ^ p`.
  Ideal.Quotient.lift (pdIdeal S) ((frobenius _ p).comp (mk _)) fun _ hx ↦
    (eq_zero_iff_dvd ..).2 ((dvd_factorial Fin.pos' le_rfl).natCast.trans (hx p))

/-- Let `S` be `p`-torsion-free and `p`-complete, and `M` a commutative monoid on which `x ↦ x ^ p`
is bijective. Composition with the quotient map `S → S ⧸ pdIdeal S` is a bijection from `M →* S`
to `M →* S ⧸ pdIdeal S`. -/
lemma IsCompleteTorsionFree.monoidHom_lift_bijective (h : IsCompleteTorsionFree S) :
    Bijective ((pdQuotientMk S).toMonoidHom.comp : (M →* S) → (M →* S ⧸ pdIdeal S)) := by
  -- Reduction factors as `S → S / p → S / pdIdeal S`; both steps are bijective on maps from `M`.
  have h_complete : IsAdicComplete (span {(p : S)}) S := h.complete
  nontriviality S using bijective_iff_existsUnique, ExistsUnique, ext_iff
  -- `S → S / p`: maps from `M` lift uniquely to the perfections, which agree for `S` and `S / p`.
  let modP : (M →* Perfection S p) ≃ (M →* S ⧸ span {(p : S)}) :=
    (quotientMulEquiv p (span {(p : S)})).monoidHomCongrRightEquiv.trans
      (liftMonoidHom p M (S ⧸ span {(p : S)})).toEquiv.symm
  -- `S / p → S / pdIdeal S`: the inverse sends `x` to `m ↦ frobModPd (x (m ^ (1 / p)))`.
  have h_span_le : span {(p : S)} ≤ pdIdeal S := by simpa using h.p_mem_pdIdeal
  let red : S ⧸ span {(p : S)} →+* S ⧸ pdIdeal S := factor h_span_le
  -- On representatives both composites are `x ↦ x ^ p`.
  have h_left : ∀ y : S ⧸ span {(p : S)}, frobModPd (red y) = y ^ p := Quot.ind fun _ ↦ rfl
  have h_right : ∀ y : S ⧸ pdIdeal S, red (frobModPd y) = y ^ p := Quot.ind fun _ ↦ rfl
  have h_root_pow {N : Type} [Monoid N] (x : M →* N) (m : M) :
      x ((powMulEquiv M p).symm m) ^ p = x m := by simp [← map_pow x]
  let modDp : (M →* S ⧸ span {(p : S)}) ≃ (M →* S ⧸ pdIdeal S) :=
    { toFun := red.toMonoidHom.comp
      invFun x := frobModPd.toMonoidHom.comp (x.comp (powMulEquiv M p).symm)
      left_inv x := MonoidHom.ext fun m ↦ (h_left _).trans (h_root_pow x m)
      right_inv x := MonoidHom.ext fun m ↦ (h_right _).trans (h_root_pow x m) }
  exact ((liftMonoidHom p M S).symm.bijective.of_comp_iff _).mp (modP.trans modDp).bijective

/-- Let `S` be `p`-torsion-free and `p`-complete, and `b` a perfect ring with `p = 0`. Each ring
map `f : b → S ⧸ pdIdeal S` has a unique lift `g : W(b) → S`: the class of `g x` modulo
`pdIdeal S` is `f` of the zeroth Witt coefficient of `x`, for every Witt vector `x`. -/
lemma IsCompleteTorsionFree.existsUnique_witt_lift (h : IsCompleteTorsionFree S) {b : Type*}
    [CommRing b] [PerfectRing b p] (hp_zero : (p : b) = 0) (f : b →+* S ⧸ pdIdeal S) :
    ∃! g : WittVector p b →+* S, ∀ x : WittVector p b, pdQuotientMk S (g x) = f (x.coeff 0) := by
  have h_complete : IsAdicComplete (span {(p : S)}) S := h.complete
  have h_span_le : span {(p : S)} ≤ pdIdeal S := by simpa using h.p_mem_pdIdeal
  by_cases! h_sub : Subsingleton S
  · -- Over the zero ring the constant map is the only ring map.
    use .mk' 1 ?_
    · simp [nontriviality, RingHom.ext_iff]
    · simp [nontriviality]
  have h_nontrivial : Nontrivial b := (frobModPd.comp f).domain_nontrivial
  have h_charP : CharP b p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp_zero
  -- `frobModPd ∘ f : b → S / p` lifts to the tilt of `S`. Undo the Frobenius in `frobModPd` by a
  -- `p`-th root, pass to Witt vectors and apply Fontaine's `θ`.
  let toTilt : b →+* PreTilt S p :=
    (pthRoot (ModP S p) p).comp (lift p b (ModP S p) (frobModPd.comp f))
  refine existsUnique_of_exists_of_unique
    ⟨(fontaineTheta S p).comp (WittVector.map toTilt), fun x ↦ ?_⟩ fun g g' hg hg' ↦ ?_
  · let red : S ⧸ span {(p : S)} →+* S ⧸ pdIdeal S := factor h_span_le
    have h_frob : ∀ y : S ⧸ pdIdeal S, red (frobModPd y) = y ^ p := Quot.ind fun _ ↦ rfl
    -- Modulo `p`, `θ` reads the zeroth coefficient, here `frobModPd (f r)` for the `p`-th root `r`
    -- of `x₀`; and `f r ^ p = f x₀`.
    let r : b := (frobeniusEquiv b p).symm (x.coeff 0)
    calc pdQuotientMk S ((fontaineTheta S p).comp (WittVector.map toTilt) x)
        = red (PreTilt.coeff 0 ((WittVector.map toTilt x).coeff 0)) :=
          congrArg red (mk_fontaineTheta (WittVector.map toTilt x))
      _ = red (frobModPd (f r)) := rfl
      _ = f r ^ p := h_frob (f r)
      _ = f (x.coeff 0) := by simp [r, ← f.map_pow]
  · -- Two lifts agree on Teichmüller representatives, which determine a ring map on Witt vectors
    -- since `S` is `p`-adically separated.
    have h_teich : g.toMonoidHom.comp (teichmuller p) = g'.toMonoidHom.comp (teichmuller p) :=
      h.monoidHom_lift_bijective.injective (by ext; simp [hg, hg'])
    exact wittVector_ringHom_ext_of_teichmuller fun x ↦ DFunLike.congr_fun h_teich x

/-! ### The divided power envelope -/

end New.Variety

end DividedPowerEnvelope

/-! ## A basis of the envelope of one element and exactness of γ − 1 -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.HodgeTate.GaloisWeight
attribute [-instance] _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Galois twists and the weight of the Hodge–Tate map

An element `g` of `Gal(ℚ̄_p/ℚ_p)` twists a p-adic test `c` by precomposing its structure map
`O_C → R` with `g` (`New.Variety.PadicTest.twist`). The twist leaves the rings `R`, `K = R[1/p]` and
`B = W(R♭)[1/p] / (ker θ)²` unchanged. Write `μ = [ε] − 1` and `χ` for the cyclotomic character.
Suppose `g` fixes `E` and `New.Variety.restrictToPairs ξ` is the image under
`New.Variety.hodgeTateMap h` of a Hodge class defined over `E`, and that `χ(g⁻¹)` is the image in
ℚ̄_p of some `t : k`. Then the twist by `g` multiplies `New.Variety.restrictToPairs ξ` by
`χ(g⁻¹)^h`.

## Main definitions and results

* `New.Variety.thickeningOver.mulMu_twist`: the inclusion `ι : K → B` (multiplication by `μ`)
  changes by the cyclotomic character `χ(g⁻¹)` (`New.cyclotomicGp`), as `g⁻¹ μ ≡ χ(g⁻¹) μ` modulo
  `μ²`.
* `New.Variety.HodgeTatePair.galTwist`: the twist on pairs `(c, K^n)` (`New.Variety.HodgeTatePair`).
* `New.Variety.HodgeTatePair.contractionPow_galTwist`: the classes
  `New.Variety.HodgeTatePair.contractionPow` (the `h`-th power of the contraction class, then the
  projection to degree zero) are compatible with the twist.

Notions from other files:
* `New.Variety.PadicTest`: A p-adic test: a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product R.
* `New.Variety.thickeningOver.mulMu`: The additive map ι: K → B sending θ(x) to the class of μx,
  where μ = [ε] − 1.
* `New.Variety.HodgeTatePair`: A pair (S,M) of a p-adic test S and a free module M of finite rank
  over T = S[1/p]; `New.Variety.HodgeTatePair.pairAlg` sends it to B_{S,M} = B_S ×_T (T ⊕ M).
* `New.Variety.hodgeTateMap`: The map λ_h: restrict a Hodge class along B_{S,M} → T ⊕ M, apply the
  h-th power of the contraction class, and project ⋀M to degree zero.
* `New.Variety.restrictToPairs`: Restriction along B_{S,M} → T, from the cohomology of N(T) on
  p-adic tests S to that of N(B_{S,M}) on pairs. `New.Variety.PairRestrictBijective` says that it is
  bijective in all degrees.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

noncomputable section

namespace New.Variety

/-! ## Twisting p-adic tests, pairs and contraction classes -/

section GaloisTwist

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.PadicTest _root_.MulSemiringAction _root_.AddCommGrpCat _root_.GRHReadable.New.Variety.TotalH

variable {p : ℕ} {k : Type} [Field k]

/-- The structure map `ℂ_p → R[1/p]` of the `g`-twist of a test `c` is `g` followed by the
structure map of `c`. -/
lemma PadicTest.genericStructureMap_twist [ThePrime p] (g : Gp p) (c : PadicTest) (z : ℂ_[p]) :
    (twist g c).genericStructureMap z = c.genericStructureMap (g • z) := by
  -- Ring maps out of the localization `ℂ_[p]` of `OC` at `p` are determined on `OC`.
  have h_eq : (twist g c).genericStructureMap =
      c.genericStructureMap.comp (toRingHom (Gp p) ℂ_[p] g) := by
    refine IsLocalization.ringHom_ext (.powers (p : OC)) ?_
    ext
    exact (genericStructureMap_coe ..).trans (c.genericStructureMap_coe _).symm
  exact RingHom.congr_fun h_eq z

end GaloisTwist

/-! ## Galois action in weight h -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Primitive.Periods
attribute [-instance] _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The primitive comparison with period coefficients

The primitive comparison, passed from coefficients modulo `p` to period coefficients. For a `p`-adic
test `c` with ring `R`, let `L` be the ring of locally constant `𝔽_p`-valued functions on
`Spec R[1/p]` (for a test ring `A`, the same ring on `Spec A`; a `p`-adic test gives `A = R[1/p]`).
`New.Variety.primitiveMap` is the natural map of `O♭`-algebras from `O♭ ⊗ L` to the tilt `R♭`; on
`1 ⊗ L` it restricts to `locConstToTilt : L → R♭`, `ℓ ↦ primitiveMap (1 ⊗ ℓ)`. Let `S` be an
`A_inf`-algebra and `K` an `S`-algebra, and let `Ψ` be isomorphic (by `θ`) to the period
coefficients `c ↦ K ⊗ (S ⊗ W(R♭))^`, where `^` is `p`-adic completion.

* `New.Variety.primitivePeriodMap`: the natural map `K ⊗ W(L) → Ψ` induced by
  `New.Variety.primitiveMap`.
* `New.Variety.primitivePeriodMap_isBijective`: this map is bijective on cohomology under several
  conditions. `S` and `K` form a period ring pair, and `K` is flat over `S`. `N` and `N'` have flat
  base change. The cohomology of `N` with coefficients `ℤ_p` is finite over `ℤ_[p]`. The map that
  `New.Variety.primitiveMap` induces on the coefficients `b ↦ b ⊗ (O♭ ⊗ S) ⊗ 𝔪` is bijective on
  cohomology.
* `New.Variety.exists_primitive_period_comparison`: the same, in existential form.

Notions from other files:
* `New.Variety.CoeffCompBijective β α F`: the comparison of cohomology groups along `β` and `α` is
  bijective in every degree for the coefficients `F`.
* `New.Variety.HasFlatBaseChange N`: the cohomology of `N` commutes with flat extension of the
  coefficients.
* `New.Variety.IsPeriodRingPair`: `S` is `p`-torsion-free and `p`-complete, `p` divides the image of
  `ξ` in `S`, and `τ` is a unit in `K`.
* `New.Variety.almostCoeff`: for an `O♭`-module `N`, the functor `b ↦ b ⊗ N ⊗ 𝔪` on `O♭`-algebras,
  `𝔪` the maximal ideal of `O♭`.
* `New.Variety.oFlatLocConst`: the functor from test rings to `O♭`-algebras sending `A` to
  `O♭ ⊗_{𝔽_p} LC(A)`, `LC(A)` the locally constant functions `Spec A → 𝔽_p`.
* `New.Variety.ellAdicCoeff`: the coefficient `ℤ_ℓ` (here `ℓ = p`): a test ring `A` goes to the Witt
  vectors of the ring of locally constant functions `Spec A → 𝔽_ℓ`.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.GRHReadable.New.Period _root_.GRHReadable.New.Variety.PadicTest _root_.TensorProduct.AlgebraTensorModule _root_.WittVector _root_.PadicInt _root_.ZMod _root_.GRHReadable.New.Variety.Comparison

variable {p : ℕ} [ThePrime p] {S : Type} [CommRing S] [Algebra Ainf S] [Algebra ℤ_[p] S]
  [IsScalarTower ℤ_[p] Ainf S] (b : Type*) [CommRing b] [Algebra (ZMod p) b]
  (K : Type) [CommRing K] [Algebra S K] [Module.Flat S K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] S K] {Ψ : PadicTest ⥤ ModuleCat K}
  (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ)

/-- An `𝔽_p`-algebra `b` is a `ℤ_[p]`-algebra through reduction modulo `p`. -/
noncomputable local instance instAlgebraPadicInt_solutions_r6f0dc1_1 : Algebra ℤ_[p] b := .compHom _ (constantCoeff.comp (fromPadicInt p))
local instance instIsScalarTowerPadicIntZMod_solutions_r6f0dc1_1 : IsScalarTower ℤ_[p] (ZMod p) b := .of_compHom ..
variable (p) in
/-- The functor from test rings to `ℤ_[p]`-algebras sending `A` to `W(L)`, where `L` is the ring
of locally constant functions `Spec A → 𝔽_p`. -/
noncomputable abbrev wittLocConst : TestRing ⥤ CommAlg ℤ_[p] :=
  (testIncl ⋙ locConstAlg) ⋙ wittFunctor ℤ_[p]

variable (S) in
/-- For a test ring `A`, with `L` the ring of locally constant functions `Spec A → 𝔽_p`, the
`ℤ_[p]`-algebra map `W(L) → W(O♭ ⊗ L) → S ⊗_{A_inf} W(O♭ ⊗ L)`, `w ↦ 1 ⊗ W(1 ⊗ –)(w)`. -/
noncomputable def wittIncludeRight (A : TestRing) :
    (wittLocConst p).obj A →ₐ[ℤ_[p]]
      (oFlatLocConst ⋙ wittFunctor ⋙ algBaseChange S ⋙ restrictAlg ℤ_[p] S).obj A := by
  open _root_.Algebra.TensorProduct in
    refine ⟨includeRight.toRingHom.comp (map includeRight.toRingHom), fun z ↦ ?_⟩
    -- Compare Witt coordinates, which come from `ZMod p`.
    have h_coord :
        WittVector.map includeRight.toRingHom (algebraMap ℤ_[p] ((wittLocConst p).obj A) z) =
          algebraMap Ainf ((oFlatLocConst ⋙ wittFunctor).obj A) (algebraMap ℤ_[p] Ainf z) :=
      WittVector.ext fun _ ↦ (includeRight.commutes _).trans (congrArg _ (cast_id p _))
    refine .trans (congrArg (tmul _ 1) h_coord) ?_
    -- `z` reaches `S` through `A_inf`.
    exact (includeRight.commutes _).trans
      (congrArg (fun s : S ↦ s ⊗ₜ 1) (IsScalarTower.algebraMap_apply ℤ_[p] Ainf S z)).symm

variable (S) in
/-- The `S`-algebra map `S ⊗_{ℤ_p} W(L) → S ⊗_{A_inf} W(O♭ ⊗ L)`, natural in the test ring: the
extension of `wittIncludeRight` to `S`-algebras, its transpose under base change to `S`. -/
noncomputable def wittLocConstBaseChange :
    wittLocConst p ⋙ algBaseChange S ⟶ oFlatLocConst ⋙ wittFunctor ⋙ algBaseChange S :=
  (baseChangeTranspose (wittLocConst p) (oFlatLocConst ⋙ wittFunctor ⋙ algBaseChange S)).symm
    (.mk fun A ↦ ConcreteCategory.ofHom (wittIncludeRight S A))

variable (S) in
/-- The map `S ⊗_{ℤ_p} W(L) → (S ⊗_{A_inf} W(O♭ ⊗ L))^` of `S`-modules, where `^` is the `p`-adic
completion: `wittLocConstBaseChange` followed by the map to the completion. -/
noncomputable def wittLocConstToPeriodAlg :
    asModules (wittLocConst p) ⋙ tensorWith S S ⟶ asModules (oFlatLocConst ⋙ periodAlg S) :=
  whiskerRight
    (wittLocConstBaseChange S ≫
      whiskerLeft (oFlatLocConst ⋙ wittFunctor ⋙ algBaseChange S) (algCompletion.of S p))
    (asModules (𝟭 (CommAlg S)))

variable (p S) in
/-- The isomorphism `K ⊗_{ℤ_p} W(L) ≅ K ⊗_S (S ⊗_{ℤ_p} W(L))`, natural in the test ring. -/
noncomputable def wittLocConstCancelIso :
    asModules (wittLocConst p) ⋙ tensorWith K K ≅
      (asModules (wittLocConst p) ⋙ tensorWith S S) ⋙ tensorWith K K :=
  NatIso.ofComponents
    (fun A ↦ (cancelBaseChange ℤ_[p] S K K ((wittLocConst p).obj A)).symm.toModuleIso)
    fun _ ↦ ModuleCat.hom_ext (tmul_ext fun _ _ ↦ rfl)

variable (S) in
/-- The image `1 ⊗ w` of a Witt vector `w ∈ W(B)` in the `p`-adic completion of `S ⊗ W(B)`. -/
noncomputable abbrev wittToPeriodAlg (B : CommAlg OFlat) (w : WittVector p B) :
    (periodAlg S).obj B :=
  AdicCompletion.of (Ideal.span {(p : S ⊗[Ainf] wittFunctor.obj B)}) (S ⊗[Ainf] wittFunctor.obj B)
    (1 ⊗ₜ w)

/-- Let `θ` be an isomorphism from the functor `c ↦ K ⊗ (S ⊗ W(R♭))^` to `Ψ`, where `R` is the ring
of the test `c` and `^` is the `p`-adic completion. This is the natural map from `K ⊗ W(L)` to `Ψ`,
where `L` is the ring of locally constant `𝔽_p`-valued functions on `Spec R[1/p]`. It is the
composite `K ⊗ W(L) ≅ K ⊗ (S ⊗ W(L)) → K ⊗ (S ⊗ W(O♭ ⊗ L))^ → K ⊗ (S ⊗ W(R♭))^ ≅ Ψ c`, the
third map induced by `primitiveMap`. -/
noncomputable def primitivePeriodMap :
    genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ :=
  whiskerLeft genericTest
      ((wittLocConstCancelIso p S K).hom ≫
        whiskerRight (wittLocConstToPeriodAlg S) (tensorWith K K)) ≫
    whiskerRight primitiveMap (asModules (periodAlg S) ⋙ tensorWith K K) ≫ θ.hom

end New.Variety
end GRHReadable
end


