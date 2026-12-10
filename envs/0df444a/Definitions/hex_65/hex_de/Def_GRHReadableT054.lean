-- Prove2me | Definitions.hex_65.hex_de.Def_GRHReadableT054
-- name    : GRHReadableT054
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:20:10.206284+00:00
-- url     : https://prove2.me/theorems/65deb69d-6e5b-56ef-aa23-91c17bdcb6bd
-- title:
--   Definitions bundle GRHReadableT054 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 17 declarations of that development: 3 definitions, 1 inductive type or structure, 1 instance and 12 theorems. The definitions and types are `GRHReadable.New.Variety.ComparedTheory`, `GRHReadable.New.Variety.ComparedTheory.IsFiniteLerayHirsch`, `GRHReadable.New.Variety.IdealFamily.constToZeros`, `GRHReadable.New.Variety.Theory.locallyConstant`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Cohomology.Etale.ProperFunctors`, `Lib.Cohomology.ProjectiveLine.ChernClass`, `Lib.Cohomology.TorsionTheories`, `Lib.PadicComparison.Descent.TestCovers`, `Lib.PadicComparison.Duality.LineIntegration`.
--
--   **Imports.** It imports the bundles `GRHReadableT035`, `GRHReadableT038`, `GRHReadableT039` and `GRHReadableT040` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT068`, `GRHReadableT069`, `GRHReadableT070` and `GRHReadableT071`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_75.hex_d6.Def_GRHReadableT035
import Definitions.hex_3a.hex_a5.Def_GRHReadableT038
import Definitions.hex_a0.hex_10.Def_GRHReadableT039
import Definitions.hex_10.hex_d5.Def_GRHReadableT040

section
-- module Solutions.GRHReadable.Lib.Cohomology.Etale.ProperFunctors
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.LongExactSeq end GRHReadable.New.Variety.LongExactSeq
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local-to-global principle, density criteria and proper functors for cohomology on test rings

This file studies the cohomology `Hⁿ(Y) = Extⁿ(ℤ[Y], F)` of set-valued functors `Y` on rings,
computed on test rings, with `F = New.Variety.locConstCoeff Λ` the locally constant `Λ`-valued
functions. Two criteria for density, for affine maps and for finitely many affine subfunctors, are
tested on points in valuation rings of algebraically closed fields.

## Main definitions and results

* `New.Variety.IsTestCohomEquiv.of_connected`: the local-to-global principle. A map
  `u : X ⟶ Y` that induces isomorphisms on cohomology (`New.Variety.IsTestCohomEquiv`) over every
  connected piece of `Y` induces them over `Y`. This needs `X` and `Y` cohomologically continuous
  (`New.Variety.IsCohomContinuous`). The pieces are loci `U a` of a zero-locus family `U` with
  `U (span {e}) ⊔ U (span {1 - e})` dense for every idempotent `e`.
* `New.Variety.IsRelAffine.hasCohomDenseImage_of_lifts`: an affine map that is onto on such points
  has dense image.
* `New.Variety.IsCohomDense.of_affine_cover`: `U` is dense if each such point lies in one of
  finitely many affine subfunctors whose points in test rings belong to `U`.
* `New.Variety.IsProperOver.hasCohomDenseImage_of_surjective`: a map of proper functors, onto on
  geometric points, has dense image (`New.Variety.IsCohomDense`) for locally constant coefficients
  `New.Variety.locConstCoeff Λ`.
* A density criterion for finitely many maps `P i : Y ⟶ Z` into a proper functor:
  `New.Variety.IsProperOver.isCohomDense_of_coincidences`. It is
  `New.Variety.IsCohomDense.of_affine_cover` for the closed loci on which prescribed pairs of the
  maps agree.
* `New.Variety.ellAdicCohom.transfer`: let `c : W ⟶ Y` be a Galois covering of proper schemes with
  finite group `Δ`. Then the `ℓ`-adic cohomology of `Y` embeds in that of `W` and reaches all
  `Δ`-invariant classes.

Notions from other files:
* `New.Variety.IsRelAffine`: The property of a map X → Y of set-valued functors on rings that its
  pull-back along every point h_A → Y is representable, of the form h_B → h_A.
* `New.Variety.IsCohomDense`: The subfunctor U of Y is dense for F: for every point h_A → Y, the
  inclusion of the preimage of U in h_A is an equivalence for F.
* `New.Variety.reprBy`: The functor h_A = Hom(A,−) represented by the object A.
* `New.Variety.IsTest`: a test ring A is reduced and absolutely integrally closed, and any a, b ∈ A
  admit an idempotent e with a ∣ eb and b ∣ (1 − e)a.
* `New.Variety.IsProperOver`: The functor Z on rings is proper over D: its diagonal is closed, and
  it satisfies a valuative criterion for valuation rings of algebraically closed fields.
* `New.Variety.locConstCoeff`: For an abelian group Λ, the coefficient functor on test rings sending
  A to the group of locally constant functions Spec A → Λ.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` and `Lib.Cohomology.ProperBaseChange.Theorem` for
sources.
-/

/-!
## Zorn's lemma, Mayer–Vietoris and reduction to connected pieces

The local-to-global principle is proved by Zorn's lemma over the ideals of a ring `R` and by
Mayer–Vietoris for subfunctors `U, V ≤ W` of a set-valued functor `Y` with `U ⊔ V` dense in `W`.
Here `U.whisker testIncl` is `U` restricted to test rings, `homOfLe h` is the inclusion map given
by `h : U ≤ W`, and `TestCohomology.map Λ f n` is the pull-back `Hⁿ(W) → Hⁿ(U)` along `f`.
-/

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.Function _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.GRHReadable.New.Variety.LongExactSeq

variable {Λ : Ab.{0}} {R : Type} [CommRing R] {X Y : PointFunctor} {U V W : Subfunctor Y}

/-- Mayer–Vietoris for subfunctors `U, V ≤ W` of `Y`, in the cohomology `H` of the free abelian
functors `ℤ[−]` restricted to test rings (`testIncl`), with coefficients `locConstCoeff Λ`
(A ↦ locally constant functions Spec A → Λ). Assume `U ⊔ V` is dense in `W` for these coefficients
(`IsCohomDense`: for every point h_A → W on test rings, the inclusion of the preimage of `U ⊔ V`
into h_A induces bijections on all `Ext^n(−, locConstCoeff Λ)`). If in each degree `m < n` every
class on `U ⊓ V` is a difference of restrictions of classes on `U` and on `V`, then the restriction
`Hⁿ(W) → Hⁿ(U) × Hⁿ(V)` is injective. -/
lemma TestCohomology.mayer_vietoris_injective_of_sub_surjective (hUW : U ≤ W) (hVW : V ≤ W)
    (h_dense : IsCohomDense (locConstCoeff Λ) (((U ⊔ V).preimage W.ι).whisker testIncl)) (n : ℕ)
    (h_surj : ∀ m < n, ∀ z : H (freeAb.obj (testIncl ⋙ (U ⊓ V).toFunctor)) (locConstCoeff Λ) m,
      ∃ (x : H (freeAb.obj (testIncl ⋙ U.toFunctor)) (locConstCoeff Λ) m)
        (y : H (freeAb.obj (testIncl ⋙ V.toFunctor)) (locConstCoeff Λ) m),
        map Λ (homOfLe inf_le_left) m x - map Λ (homOfLe inf_le_right) m y = z) :
    Injective ((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n)) := by
  -- In the long exact sequence of `0 → ℤ[U ⊓ V] → ℤ[U] ⊞ ℤ[V] → ℤ[U ⊔ V] → 0`, split the middle
  -- term by `biprodAddEquiv`; density lets `W` replace the union.
  have h_le : U.whisker testIncl ⊔ V.whisker testIncl ≤ W.whisker testIncl :=
    sup_le (fun A ↦ hUW (testIncl.obj A)) fun A ↦ hVW (testIncl.obj A)
  obtain ⟨w, h_exact⟩ :=
    mayer_vietoris_shortExact (U := U.whisker testIncl) (V := V.whisker testIncl)
  -- `Hⁿ(U ⊔ V) → Hⁿ(U) × Hⁿ(V)` is injective, as the next map is onto in lower degrees
  have h_inj : Injective ((contravariant h_exact (locConstCoeff Λ)).f n) := by
    refine (contravariant h_exact _).f_injective_of_g_surjective fun m hm z ↦ ?_
    obtain ⟨x, y, hxy⟩ := h_surj m hm z
    exact ⟨biprodAddEquiv.symm (x, y), (map_biprod_lift_neg_biprodAddEquiv_symm ..).trans hxy⟩
  rw [prod_map_homOfLe_eq_comp hUW hVW h_le]
  exact biprodAddEquiv.injective.comp
    (h_inj.comp (isCohomEquiv_sup_of_isCohomDense h_dense h_le n).injective)

/-- Mayer–Vietoris for `U, V ≤ W` with `U ⊔ V` dense in `W`, on test rings with coefficients `Λ`,
with `U ⊓ V` given as `T` and `hT`: `Hⁿ(W) → Hⁿ(U) × Hⁿ(V)` is injective if in each degree `m < n`
every class on `T` is a difference of restrictions from `U` and `V`, and bijective if `T` has
points only over the zero ring. The two halves are `mayer_vietoris_injective_of_sub_surjective`
and `mayer_vietoris_bijective`. -/
lemma TestCohomology.mayer_vietoris_injective (hUW : U ≤ W) (hVW : V ≤ W)
    (h_dense : IsCohomDense (locConstCoeff Λ) (((U ⊔ V).preimage W.ι).whisker testIncl)) (n : ℕ)
    {T : Subfunctor Y} (hT : T = U ⊓ V) :
    ((∀ m < n, ∀ z : H (freeAb.obj (testIncl ⋙ T.toFunctor)) (locConstCoeff Λ) m,
        ∃ (x : H (freeAb.obj (testIncl ⋙ U.toFunctor)) (locConstCoeff Λ) m)
          (y : H (freeAb.obj (testIncl ⋙ V.toFunctor)) (locConstCoeff Λ) m),
          map Λ (homOfLe (hT.le.trans inf_le_left)) m x -
            map Λ (homOfLe (hT.le.trans inf_le_right)) m y = z) →
      Injective ((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n))) ∧
    ((∀ B : CommRingCat, T.toFunctor.obj B → (0 : B) = 1) →
      Bijective ((map Λ (homOfLe hUW) n).prod (map Λ (homOfLe hVW) n))) := by
  subst hT
  exact ⟨mayer_vietoris_injective_of_sub_surjective hUW hVW h_dense n,
    mayer_vietoris_bijective hUW hVW h_dense n⟩

end New.Variety

/-!
## Density criteria tested on points in valuation rings

Each local ring of a test ring is a valuation ring of an algebraically closed field
(`New.Variety.IsTest.exists_valuationSubring_atPrime`). This is why it suffices to test the
criteria on points in such valuation rings.
-/

/-!
## Proper functors on rings: base change, dense images, continuity

Formal properties of proper functors on rings. `New.Variety.IsProperOver s`, for `s : Z ⟶ reprBy D`,
says that equality of two points is cut out by an ideal (`diagonal_closed`), and that one point of
`Z` specialises to every geometric point whose structure map lands in a valuation ring, through that
ring (`valuative_cover`).
-/

/-! ## Density of subfunctors holding the points that keep the coincidences at a geometric point -/

/-! ## Transfer for Galois coverings -/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.TorsionTheories
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoOverSchemeTranslation _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian.Ext end GRHReadable.CategoryTheory.Abelian.Ext
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.Comparison end GRHReadable.New.Variety.Comparison
namespace GRHReadable.New.Variety.H end GRHReadable.New.Variety.H
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tensoring degree-two classes; cohomology theories with ℓ-torsion coefficients

The file works in categories of functors to abelian groups. First, a class in `Ext² (N, K)` between
functors with flat values is restricted along any functor and tensored with any abelian-group-valued
functor, compatibly (`New.Variety.exists_isTensorClass`). Then the cohomology of a space over `X` is
computed on the category of elements of `X`. Last, the file treats cohomology theories with
`ℓ`-torsion coefficients on categories over the test rings, families of ideals, and the theory of
locally constant functions.

## Main definitions and results

* `New.Variety.IsTensorClass`, `New.Variety.exists_isTensorClass`: a family of classes that extends
  `S ⊗ ξ` from functors `S` with flat values to all functors, and its existence.
* `New.Variety.hasUniversalPoints_elements`,
  `New.Variety.isBijective_relFreeAb_tautologicalSection`, `New.Variety.sliceEquiv`: cohomology of a
  space over `X` is computed on the category of elements of `X` (`New.Variety.elementsProj`).
* `New.Variety.InvertsPrime`, `New.Variety.TestOver`: a local absolutely integrally closed ring `A`
  in which `ℓ` is invertible, and the category of test rings over `A`.
* `New.Variety.TorsionCoeff`, `New.Variety.Theory`: coefficients with Zariski descent, and theories,
  where classes also extend from closed loci. `New.Variety.Theory.locallyConstant` is the theory of
  locally constant functions.
* `New.Variety.IdealFamily`, `New.Variety.Theory.onZeros`: a compatible family of ideals, and the
  coefficient that sees only the locus where it is zero.
* `New.Variety.IdealFamily.isCohomEquiv_constToZeros`,
  `New.Variety.TorsionCoeff.pullbackAlong_oneLocConst_surjective`: the map from `ℤ/ℓ` relative to
  the locus where the ideal is the unit ideal to the locally constant functions on the zero locus is
  an equivalence for coefficients with Zariski descent, provided the locally constant functions
  along `g` underlie a theory `Θ`; hence every class on the constant functor `ℤ` with coefficients
  in a `TorsionCoeff g` (killed by `ℓ`, with Zariski descent) comes from one on the locally constant
  functions to `ℤ/ℓ`.

Notions from other files:
* `New.Variety.HasFlatValues F`: every value of `F` is a flat `ℤ`-module.
* `New.Variety.restrictAlong φ`, `New.Variety.freeAb`: the functor `N ↦ N ∘ φ`, and the functor
  sending a set-valued functor `Y` to `ℤ[Y]`, the free abelian group on `Y(A)` at each `A`.
* `New.Variety.relFreeAb U`, `New.Variety.abCoker α`: the functor `ℤ[V]/ℤ[U]` for `U ⊆ V`, whose Ext
  groups are the relative cohomology of `(V, U)`; the cokernel of `α`, formed objectwise.
* `New.Variety.IsTest`: a test ring A is reduced and absolutely integrally closed, and any a, b ∈ A
  admit an idempotent e with a ∣ eb and b ∣ (1 − e)a.
* `New.Variety.Comparison`: a functor φ : C' → C with a map F∘φ → F'; it `IsBijective` along α :
  N' → N∘φ if Ext^n(N, F) → Ext^n(N', F') is bijective for all n. `HasUniversalPoints u`, a
  sufficient condition: the fibres of u over points are representable, with the same coefficients.
* `New.Variety.IsCohomDense`, `New.Variety.HasZariskiDescent`: `U ⊆ Y` is dense for `F` if, for
  every point `h_A → Y`, the inclusion of the preimage of `U` induces bijections on Ext with
  coefficients `F`; `F` has Zariski descent if every `U` that contains `Y` near each maximal ideal
  (`New.Variety.IsZariskiLocallyTop`) is dense for `F`.

## Relation to the literature

Known result: Cup product with a degree-two class and closed supports, for mod-ℓ cohomology as Ext.
Only the formal set-up is given, for Ext on test rings. It consists of ℓ-torsion coefficient
theories with closed supports cut out by families of ideals, and a degree-two class between flat
functors tensored with every functor. No Chern class, Künneth formula, Gysin map or Poincaré duality
is stated here. Source: for the setting, Milne, Étale Cohomology, Ch. VI.

See also `Lib.Cohomology.Etale.FilteredLimits` and `Lib.PadicComparison.Duality.GoodPairs`.
-/

noncomputable section

namespace New.Variety

/-!
## Tensoring a degree 2 class between flat functors with every functor

A class `ξ` in `Ext² (N, K)` between functors with flat values is written as a product of two
extension classes of short exact sequences that stay exact after tensoring, and a map.

Conventions: `New.Variety.AbFunctor` is the category of covariant functors to abelian groups,
`New.Variety.H` is `Ext` in it, `New.Variety.TotalH` the sum over all degrees with the Yoneda
product `New.Variety.TotalH.comp`, and `New.Variety.abTensor` the pointwise tensor product.
-/

/-! ## Slices, torsion coefficients, families of ideals and theories -/

section Theories

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Function _root_.QuotientAddGroup _root_.AddCommGrpCat _root_.CategoryTheory.ObjectProperty _root_.GRHReadable.CategoryTheory.Abelian.Ext _root_.CategoryTheory.Abelian.Ext _root_.CategoryTheory.CategoryOfElements _root_.GRHReadable.Ideal _root_.Ideal _root_.CommAlgCat _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.Comparison _root_.GRHReadable.New.Variety.H _root_.Subtype

export CartesianMonoidalCategory (toUnit)

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type 1} [Category C] [Category C']
  {F G M N : AbFunctor C} {α : M ⟶ N} {X E : C ⥤ Type 1} (φ : C' ⥤ C) {F' N' : AbFunctor C'}
  {c : Comparison F F'}

/-! ### A sieve cut out by a map to an acyclic object -/

/-! ### Slices: the category of elements of a set-valued functor -/

/-! ### Total cohomology over a slice -/

/-! ### Tests over a ring, coefficients, families of ideals, theories -/

variable {A : Type} [CommRing A] {ℓ : ℕ} [InvertsPrime A ℓ] (g : C ⥤ TestOver A)
  (ι : C ⥤ CommRingCat.{0})

variable {g : C ⥤ TestOver A} {ι : C ⥤ CommRingCat.{0}} (I : IdealFamily ι)

/-! ### The theory of locally constant functions -/

/-- The theory (`New.Variety.Theory`) on the category of tests over A whose coefficient sends B to
the locally constant functions Spec B → ℤ/ℓ. -/
def Theory.locallyConstant : Theory (𝟭 (TestOver A)) where
  functor := locConstAlong (𝟭 (TestOver A))
  -- the values lie in `ZMod ℓ`
  prime_smul_eq_zero _ _ := congr(⟨⟨$(by aesop (add simp ZMod.natCast_self)), _⟩⟩)
  zariski_descent := by
    -- Any two elements of a test ring are comparable after a partition
    -- (`IsTest.isComparableRing`), so Zariski descent follows from additivity along
    -- idempotents (`HasPartitions`).
    refine HasPartitions.hasZariskiDescent ⟨fun B e he _ ↦ ?_, fun _ _ ↦ by
      apply hasPartitions_locConstCoeff.bijective_prod⟩ (𝟙 _) (by simp) fun B ↦ B.2.isComparableRing
    -- The cut along `e` is the quotient by the ideal `(e)`, which is radical.
    obtain ⟨D, π, h_ker, h_surj, h_univ, h_kill⟩ := B.exists_quotient (span {e})
    refine ⟨D, π, ?_, ?_, h_surj, h_ker.le.trans (B.2.isRadical_span_idempotent he)⟩
    · simpa [killingMaps, map_span] using! h_kill
    · simpa [killingMaps, map_span] using h_univ
  restrict_surjective B I := by
    -- The maps that kill `I` are those through the quotient `π` by the radical of `I`, and locally
    -- constant functions lift along `π`.
    obtain ⟨D, π, -, h_surj, h_univ, h_kill⟩ := B.exists_quotient I
    refine surjective_restrict_of_quotient_sieve (F := locConstAlong (𝟭 _)) (𝟭 _) π @h_univ ?_
      (IsCohomEquiv.of_isIso _).bij ?_
    · rintro E _ k (rfl : π ≫ k = _)
      exact (killingMaps ..).map k h_kill
    · exact ULift.map_surjective.2 (comapAddMonoidHom_surjective_of_isComparableRing _
        (B.2.isComparableRing_of_associated (h_surj.forall.2 fun x ↦ ⟨x, .rfl⟩)))
  dies_near B I s hs (m : Ideal B.1) hm hIm := by
    -- `s` dies on the residue field at `m`, so its value at `m` is `0`; it is constant near `m`.
    let π : B ⟶ ⟨CommAlgCat.of A (B.1 ⧸ m), B.2.quotient hm.isPrime.isRadical⟩ :=
      ⟨ofHom (Quotient.mkₐ ..)⟩
    have h_zero : (locConstAlong (𝟭 (TestOver A))).map π s = 0 :=
      hs _ π (map_mk_eq_bot_of_le hIm)
    obtain ⟨a, ha, h_const⟩ := exists_locConst_eq_const s (.comap (Ideal.Quotient.mk m) ⊥)
    refine ⟨a, fun h ↦ ha (mk_ker.ge h), fun d f hf ↦ (h_const d f hf).trans ?_⟩
    exact congr(⟨.const _ (($h_zero).1.1 _)⟩)

variable (Θ : Theory g) (I : IdealFamily (ringOf g)) (M : TorsionCoeff g)

/-- Let `Θ` be a theory and `I` a family of ideals on the category `C`. The locus `I.botLocus` of
the objects where `I` is zero is dense for the coefficient `I.zerosCoeff Θ.functor`
(`New.Variety.IsCohomDense`): for every object `c`, restriction from all maps out of `c` to the maps
into that locus is bijective on `Ext^n` for all `n`. -/
lemma Theory.isCohomDense_botLocus : IsCohomDense (I.zerosCoeff Θ.functor) I.botLocus := by
  -- injectivity in degree `0` (higher degrees of the source vanish), and surjectivity
  refine fun c y n ↦ ⟨?_, ?_⟩
  · cases n with
    | zero =>
      -- a class of degree `0` is `mk₀ u` for a map `u : ℤ[h_c] ⟶ I.zerosCoeff Θ.functor`; by
      -- Yoneda, `u` is a section of `I.zerosCoeff Θ.functor` over `c`, the class of a section `x`
      -- of `Θ.functor`
      refine (injective_iff_map_eq_zero _).2 fun a hx ↦ ?_
      obtain ⟨u, rfl⟩ : ∃ u : freeAb (reprBy c) ⟶ I.zerosCoeff Θ.functor, mk₀ u = a :=
        (mk₀_bijective _ _).surjective a
      obtain ⟨z, rfl⟩ : ∃ z : (I.zerosCoeff Θ.functor).obj c,
          (homReprEquiv c (I.zerosCoeff Θ.functor)).symm z = u :=
        (homReprEquiv c (I.zerosCoeff Θ.functor)).symm.surjective u
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      simp only [H.map, bilinearComp_apply_apply, mk₀_comp_mk₀, mk₀_eq_zero_iff,
        EmbeddingLike.map_eq_zero_iff] at hx ⊢
      -- `x` dies in `I.zerosCoeff Θ.functor` where `I` is zero, and there `I.zerosCoeff Θ.functor`
      -- is `Θ.functor`
      refine (eq_zero_iff x).2 fun d f hd ↦ (I.bijective_toZerosCoeff _ d hd).injective ?_
      -- evaluate `hx` at the generator given by `f`, a map into the locus where `I` is zero
      have h_at : (I.toZerosCoeff Θ.functor).app d (Θ.functor.map f x) =
        (I.toZerosCoeff Θ.functor).app d 0 :=
        (add_zero _).symm.trans (congrArg (fun w ↦ w.app d (.of ⟨⟨f⟩, hd⟩)) hx)
      exact h_at
    | succ n => exact injective_of_subsingleton _
  · -- on the sieve of the maps that kill `I.ideal c`, classes in `I.zerosCoeff Θ.functor` come from
    -- `Θ.functor`, and those extend to `c` by `Θ.restrict_surjective`
    let R : Subfunctor (reprBy c) := I.botLocus.preimage (pointMap y)
    have h_sieve : killingMaps (ringOf g) (I.ideal c) = R :=
      Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦ (I.map_eq _).congr_left)
    have h_sur : Surjective (H.map Θ.functor (freeAb.map R.ι) n) := by
      rw [← h_sieve]
      exact Θ.restrict_surjective c (I.ideal c) n
    have h_push : Bijective (H.push (freeAb R.toFunctor) (I.toZerosCoeff Θ.functor) n) :=
      push_bijective_of_points _ (fun d f ↦ I.bijective_toZerosCoeff _ d (Subtype.prop f)) n
    exact (h_push.surjective.comp h_sur).forall.2 fun x ↦ ⟨_, map_push _ _ x⟩

variable [NeZero ℓ] [HasFlatValues N]

/-- The map from (ℤ[pt]/ℤ[O])/ℓ, O the locus where I is the unit ideal, to locally constant
ℤ/ℓ-valued functions modulo those dying where I = 0, sending the point to 1. -/
def IdealFamily.constToZeros :
    abCoker (ℓ • 𝟙 (relFreeAb I.topLocus)) ⟶ I.zerosCoeff (locConstAlong g) :=
  abCoker.desc
    (abCoker.desc (oneLocConst ≫ I.toZerosCoeff (locConstAlong g)) (by
      -- where `I` is everything, a map that kills `I` goes to the zero ring, which has no prime
      refine freeAb.hom_ext fun _ u ↦ (eq_zero_iff _).2 fun _ f h_bot ↦ ?_
      have h_triv : (⊥ : Ideal _) = ⊤ := h_bot.symm.trans (I.topLocus.map f u.2)
      exact congr(⟨⟨$(funext fun P ↦ P.2.1.elim (eq_top_mono bot_le h_triv)), _⟩⟩)))
    -- locally constant functions with values in `ZMod ℓ` are killed by `ℓ`
    (relFreeAb.hom_ext fun _ _ ↦ congr(⟦$(by
      rw [map_nsmul, Theory.locallyConstant.prime_smul_eq_zero])⟧))

omit [NeZero ℓ] in
/-- The map `New.Variety.IdealFamily.constToZeros` sends the class of `n` times the generator to the
class of the constant function `n`. -/
lemma IdealFamily.constToZeros_zsmul_mk (c : C) (n : ℤ) :
    I.constToZeros c ⟦n • relFreeAb.mk I.topLocus ⟨⟩⟧ = ⟦⟨.const _ n⟩⟧ := by
  refine congrArg (⟦·⟧) ?_
  -- `oneLocConst` sends the generator to the constant function `1`
  show ((oneLocConst (g := g)).app c).hom' (n • FreeAbelianGroup.of PUnit.unit) = _
  have h_one : ((oneLocConst (g := g)).app c).hom' (.of PUnit.unit) =
      ⟨LocallyConstant.const _ (1 : ZMod ℓ)⟩ := freeAb.desc_of ..
  rw [map_zsmul, h_one, ← zsmul_one]
  rfl

end Theories

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProjectiveLine.ChernClass
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.affineSpace.snoc _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Abelian end GRHReadable.CategoryTheory.Abelian
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.projLine end GRHReadable.New.Variety.projLine
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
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

section TateAction

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.AddCommGrpCat _root_.Polynomial _root_.Module _root_.GRHReadable.New.Variety.TotalH _root_.Function _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.NeZero _root_.AddCommGroup

set_option backward.isDefEq.respectTransparency false

variable {C C' : Type _} [Category C] [Category C'] {ℓ : ℕ} {A : Type} [CommRing A]
  {g : C ⥤ TestOver A} [u : InvertsPrime A ℓ] {S S' P F : AbFunctor C}

/-! ### The action on coefficients and the product with a class -/

variable (M K : TorsionCoeff g) (φ : C' ⥤ C) (M' : TorsionCoeff (φ ⋙ g))
  (T : TotalH (φ ⋙ K.functor) M'.functor)

/-- Let Θ be a theory along g (an ℓ-torsion coefficient F = Θ.functor with Zariski descent that
behaves well on closed loci). Let J be a compatible family of ideals J_c of the rings g(c), and
U = `relFreeAb J.topLocus` (ℤ modulo ℤ[V], V the locus where J is the unit ideal). Let ξ be a class
in Ext²(U, 𝕋), 𝕋 the Tate module. If a, a' : S' → S, between functors with flat values, agree at
every c with J_c = 0, then (a^*y) · ξ = (a' ⊗ U)^*(y · ξ) for every class y in total Ext(S, F). Here
y · ξ in total Ext(S ⊗ U, F) is the Yoneda composite of S ⊗ ξ, y ⊗ 𝕋 and the action of 𝕋 on F. -/
lemma Theory.mulClass_congr_of_eq_on_zeros [HasFlatValues S] [HasFlatValues S'] (Θ : Theory g)
    (J : IdealFamily (ringOf g)) (ξ : H (relFreeAb J.topLocus) (tateModule g) 2)
    {a a' : S' ⟶ S} (h_agree : ∀ c : C, J.ideal c = ⊥ → a c = a' c) (y : TotalH S Θ.functor) :
    Θ.mulClass ξ.toTotalH (pullbackAlong a y) =
      pullbackAlong (abTensor.map a' (relFreeAb J.topLocus)) (Θ.mulClass ξ.toTotalH y) := by
  -- The product z · ξ is z ⊗ U, then F ⊗ U → F_J ⊗ U, then one class v that depends only on ξ; here
  -- F = `Θ.functor`, F_J = `J.zerosCoeff Θ.functor` and U = `relFreeAb J.topLocus`. So z · ξ
  -- depends only on the image of z with coefficients F_J, and there the pull-backs along a and a'
  -- agree.
  let Φ : AbFunctor C ⥤ AbFunctor C := abTensor.flip.obj (relFreeAb J.topLocus)
  -- By `exists_isTensorClass`, a class w from F ⊗ U to F ⊗ 𝕋 (𝕋 the Tate module) has
  -- z ∪ ξ = (z ⊗ U, then w).
  obtain ⟨w, hw⟩ :
      ∃ w : TotalH (Φ.obj Θ.functor) ((abTensor.flip.obj (tateModule g)).obj Θ.functor),
        ∀ (S : AbFunctor C) [HasFlatValues S] (z : TotalH S Θ.functor),
          TotalH.comp (.map Φ z) w = z.cup ξ.toTotalH := by
    obtain ⟨family, h_family⟩ := exists_isTensorClass ξ
    refine ⟨(family C (𝟭 C) Θ.functor).toTotalH, fun S _ z ↦ ?_⟩
    -- for S with flat values the class of the family is S ⊗ ξ
    have h_flat : (family C (𝟭 C) S).toTotalH = TotalH.map (abTensor.obj S) ξ.toTotalH :=
      (h_family.eq_of_flat C (𝟭 C) S).trans (congrArg _ TotalH.map_id)
    refine (h_family.comm C (𝟭 C) S Θ.functor z).trans ?_
    rw [h_flat]
    rfl
  -- The sections of ker (F → F_J) ⊗ U are locally zero: locally s dies, or J is the unit ideal
  -- and then U is zero.
  have h_loc (c : C) (t : Φ (kerComplex (J.toZerosCoeff Θ.functor)).X₁ c) :
      t ∈ locallyZero Θ.functor _ c := by
    refine t.inductionOn (fun s r ↦ ?_) fun x y hx hy ↦ add_mem hx hy
    refine (Θ.zariski_descent (Θ.isZariskiLocallyTop_ker_toZerosCoeff J)).of_preimage_le
      (pointMap s) fun b f hf ↦ ?_
    show (kerComplex (J.toZerosCoeff Θ.functor)).X₁.map f.down s ⊗ₜ[ℤ]
        (relFreeAb J.topLocus).map f.down r = 0
    rcases hf with (hs : (kerComplex (J.toZerosCoeff Θ.functor)).X₁.map f.down s = 0) | hb
    · -- s dies along f
      rw [hs, zero_tmul]
    · -- J is the unit ideal at b, where the relative chains U vanish
      have h_r : (relFreeAb J.topLocus).map f.down r = 0 :=
        AddSubgroup.mem_bot.mp (relFreeAb.mem_of_mk_mem ⊥ (fun _ ↦ relFreeAb.mk_eq_zero hb) _)
      simp [h_r]
  -- Hence F ⊗ U → F_J ⊗ U is an equivalence for F, and the class (w, then the action) lifts to v.
  have h_eqv : IsCohomEquiv Θ.functor ((kerComplex (J.toZerosCoeff Θ.functor)).map Φ).g :=
    isCohomEquiv_quotient_of_acyclic
      ((kerComplex_shortExact fun _ ↦ Quot.mk_surjective).map_of_exact Φ)
      (cohomology_eq_zero_of_locallyZero h_loc)
  obtain ⟨v, hv⟩ : ∃ v : TotalH (Φ.obj (J.zerosCoeff Θ.functor)) Θ.functor,
      pullbackAlong (Φ.map (J.toZerosCoeff Θ.functor)) v = w.comp Θ.tateAction.toTotalH :=
    h_eqv.bijective_pullbackAlong.surjective (w.comp Θ.tateAction.toTotalH)
  have h_dot (S : AbFunctor C) [HasFlatValues S] (z : TotalH S Θ.functor) :
      Θ.mulClass ξ.toTotalH z =
        TotalH.comp (.map Φ (z.comp (.homClass (J.toZerosCoeff Θ.functor)))) v := by
    rw [map_comp_assoc, map_homClass, hv]
    exact (TotalH.comp_assoc_of_sq (hw S z) _).symm
  -- The inclusion of ker (a - a') is bijective where J = 0, a dense locus for F_J, and it
  -- equalizes a and a'.
  have h_ker : IsCohomEquiv (J.zerosCoeff Θ.functor) (kerComplex (a - a')).f :=
    (Θ.isCohomDense_botLocus J).isCohomEquiv_of_bijective_on fun (c : C) (hc : J.ideal c = ⊥) ↦ by
      have h_mem (x : S' c) : x ∈ ((a - a').app c).hom.ker := by simp [h_agree c hc]
      exact ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, h_mem x⟩, rfl⟩⟩
  -- the inclusion ι of ker (a - a') has ι ≫ a = ι ≫ a'
  let ι : (kerComplex (a - a')).X₁ ⟶ S' := (kerComplex (a - a')).f
  have h_equalizes : ι ≫ a = ι ≫ a' :=
    sub_eq_zero.mp ((Preadditive.comp_sub ι a a').symm.trans (kerComplex (a - a')).zero)
  have h_classes :
      TotalH.comp (homClass ι) (homClass a) = TotalH.comp (homClass ι) (homClass a') := by
    rw [← homClass_comp, ← homClass_comp, h_equalizes]
  have h_pull (z : TotalH S (J.zerosCoeff Θ.functor)) : pullbackAlong a z = pullbackAlong a' z :=
    h_ker.bijective_pullbackAlong.injective (TotalH.comp_assoc_of_sq h_classes z)
  calc Θ.mulClass ξ.toTotalH (pullbackAlong a y)
      = TotalH.comp
          (TotalH.map Φ (pullbackAlong a (y.comp (homClass (J.toZerosCoeff Θ.functor))))) v := by
        rw [h_dot, TotalH.comp_assoc]
    _ = TotalH.comp
          (TotalH.map Φ (pullbackAlong a' (y.comp (homClass (J.toZerosCoeff Θ.functor))))) v := by
        rw [h_pull]
    _ = pullbackAlong (Φ.map a')
          (TotalH.comp (TotalH.map Φ (y.comp (homClass (J.toZerosCoeff Θ.functor)))) v) := by
        rw [map_comp_assoc, map_homClass]
    _ = pullbackAlong (abTensor.map a' (relFreeAb J.topLocus)) (Θ.mulClass ξ.toTotalH y) := by
        -- `Φ.map a'` is a' ⊗ U by definition; the two sides differ only in how this is written
        rw [← h_dot]
        rfl

end TateAction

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

/-- For sections `q`, `q'` of the projective line along `g`, the pullback of `η ∈ Ext²(ℤ[ℙ¹], T)`
(`T` the Tate module) along `q + q'` is supported where `q = q'`. That is, there is a family of
ideals `J` such that `q` and `q'` agree where `J` is zero, and the class comes from a class `ξ`
relative to the locus where `J` is the unit ideal. -/
lemma exists_etaClass_supported_diagonal (q q' : (projLineAlong g).sections) :
    ∃ J : IdealFamily (ringOf g), (∀ c : C, J.ideal c = ⊥ → q.val c = q'.val c) ∧
      ∃ ξ : H (relFreeAb J.topLocus) (tateModule g) 2,
        pullbackAlong (relFreeAb.π J.topLocus) ξ.toTotalH =
          pullbackAlong (freeAbSectionMap q + freeAbSectionMap q') (etaClass g).toTotalH := by
  -- Let `J c` be generated by the determinant of the rows of `q c` and `q' c`. Where it is a unit,
  -- it trivializes the cocycle along `q + q'`, so the class dies there and is a relative class.
  -- A ring map `f` sends the determinant at `c` to a unit times the determinant at `d`.
  have h_gen {c d : C} (f : c ⟶ d) : ((ringOf g).map f).hom (rowDet (q.val c) (q'.val c)) =
      (rowUnit ((ringOf g).map f) (.of (q.val c) + .of (q'.val c))).down.toMul.val *
        rowDet (q.val d) (q'.val d) := by
    rw [← q.property f, ← q'.property f]
    exact map_rowDet ((ringOf g).map f) (q.val c) (q'.val c)
  let J : IdealFamily (ringOf g) := ⟨fun c ↦ span {rowDet (q.val c) (q'.val c)}, fun f ↦ by
    rw [map_span, Set.image_singleton, h_gen f, span_singleton_mul_left_unit (Units.isUnit _)]⟩
  refine ⟨J, fun c h_bot ↦
    -- Where `J c` is zero the determinant is zero, so the points agree.
    eq_iff_unimodularRow_fst_mul_snd_eq.mpr (sub_eq_zero.mp (span_singleton_eq_bot.mp h_bot)), ?_⟩
  have h_dies : H.map (tateModule g)
      (freeAb.map J.topLocus.ι ≫ (freeAbSectionMap q + freeAbSectionMap q')) 2
      (etaClass g) = 0 :=
    -- The unit at `c` is the determinant, and `f` rescales it by the cocycle (`map_rowDet`).
    map_etaClass_eq_zero_of_coboundary _ (fun c x ↦ ⟨(span_singleton_eq_top.mp x.property).unit⟩)
      fun c d f x ↦ Gm.ext.mpr (h_gen f)
  rw [H.map_comp] at h_dies
  -- Exactness at `H² (ℤ[pt], T)` of the sequence of the pair `(pt, J.topLocus)`.
  obtain ⟨_, h_exact : ShortComplex.ShortExact _⟩ := relFreeAb.shortExact J.topLocus
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H (relFreeAb J.topLocus) (tateModule g) 2,
      H.map (tateModule g) (relFreeAb.π J.topLocus) 2 ξ =
        H.map (tateModule g) (freeAbSectionMap q + freeAbSectionMap q') 2 (etaClass g) :=
    Ext.contravariant_sequence_exact₂ h_exact _ _ h_dies
  exact ⟨ξ, by rw [pullbackAlong_of, pullbackAlong_of, hξ]⟩

end EtaProduct

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Descent.TestCovers
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasFlatValuesTateModule _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.adeleAlgebra _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Functor end GRHReadable.CategoryTheory.Functor
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Variety.PadicTest end GRHReadable.New.Variety.PadicTest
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

/-! ## Maps into the tilt and full faithfulness of tilting -/

section TiltAdjunction

open _root_.NeZero _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Functor _root_.GRHReadable.CategoryTheory.Functor _root_.CategoryTheory.Functor _root_.Function _root_.CategoryTheory.ConcreteCategory _root_.WittVector _root_.Perfection _root_.GRHReadable.New.Variety.PadicTest _root_.GRHReadable.New.Period _root_.CharP

variable {p : ℕ} [ThePrime p]

instance instFaithfulPadicTestCommAlgOFlatTilt : tilt.Faithful := .of_comp_iso thetaIso

end TiltAdjunction

/-!
## Cells over primes, covers by tests and flat base change

* `New.Variety.IsAffinelyCovered.devissage_bijective`: dévissage from representable to affinely
  covered functors.
-/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Duality.LineIntegration
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integration over ℙ¹, compared cohomology theories, and moving kernel classes in (ℙ¹)^d

The file gives the geometric step of the duality for a zero locus in (ℙ¹)^d: a kernel class is moved
between points one coordinate at a time. In the first section, g is a functor from C to tests over
A, ℓ is invertible in A, and I is a family of ideals on the points of a functor X on tests. η
denotes the class `New.Variety.etaClass`; `M.HasLineFormula` (the projective line formula) says
that, for every S, each class from S over the points of ℙ¹ is a·1 + b·η for unique a, b restricted
from the base. The file then sets up the formal comparison of two cohomology theories on tests over
`A`, using integration over `ℙ¹`.

## Main definitions and results

* `New.Variety.IdealFamily.exists_move_kernel`: a class at the point t(q) is moved to t(q') by
  multiplying with the classes η(q_j) + η(q'_j).
* `New.Variety.TorsionCoeff.HasLineFormula.integrate`: integration `a + η b ↦ b` over `ℙ¹`, given
  `New.Variety.TorsionCoeff.HasLineFormula`.
* `New.Variety.ComparedTheory`, `New.Variety.ComparedTheory.IsFiniteLerayHirsch`: a theory with maps
  from the locally constant `ZMod ℓ` coefficients, and the property that these maps compute its
  cohomology from finite groups.
* `New.Variety.NaturalOp`: operations on cohomology, natural in the theory, with parameters in `ℙ¹`.
* `New.Variety.ComparedTheory.isClosedClass_isFiniteLerayHirsch`,
  `New.Variety.ComparedTheory.isFiniteLerayHirsch_of_shortExact`,
  `New.Variety.ComparedTheory.isFiniteLerayHirsch_iff_of_isCohomEquiv`,
  `New.Variety.ComparedTheory.isFiniteLerayHirsch_of_retract`: the property passes along short exact
  sequences, equivalences and retracts by operations.
* `New.Variety.ComparedTheory.isFiniteLerayHirsch_of_integrate_params`,
  `New.Variety.ComparedTheory.isFiniteLerayHirsch_topPoints_of_surjective`: it passes to pairs in
  `(ℙ¹)^m`, by self-duality.

Notions from other files:
* `New.Variety.TestOver`: The category of tests over A: the full subcategory of commutative
  A-algebras whose underlying rings are test rings.
* `New.Variety.TorsionCoeff`: a functor F on C to abelian groups, killed by ℓ, with Zariski descent
  for the rings g(c). A `New.Variety.Theory` is one that also behaves well on closed loci.
* `New.Variety.IdealFamily`: For a functor ι from C to commutative rings, ideals I_c of ι(c) such
  that I_b is generated by the image of I_a for every morphism a → b.
* `New.Variety.IdealFamily.topLocus`: the subfunctor of the one-point functor that is non-empty
  exactly where I_c is the unit ideal.

## Relation to the literature

Known; see `Lib.PadicComparison.Duality.GoodPairs` for sources.
-/

noncomputable section

namespace New.Variety

/-!
## Moving a kernel class between points of (ℙ¹)^d

`New.Variety.TotalH` N F is the total Ext group and `New.Variety.TotalH.comp` the Yoneda product.
`New.Variety.relFreeAb` U is ℤ[V]/ℤ[U] for U ⊆ V. `New.Variety.TorsionCoeff.etaAt` b is the product
with the class η = `New.Variety.etaClass` pulled back along b, as a class in Ext²(F, F).
-/

section MovingKernel

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Fin _root_.GRHReadable.New.Variety.TotalH

variable {C : Type 1} [Category C] {ℓ : ℕ}
  {A : Type} [CommRing A] [InvertsPrime A ℓ] {g : C ⥤ TestOver A} {d : ℕ}

namespace IdealFamily

variable {X : TestOver A ⥤ Type 1} (I : IdealFamily (ringOf (elementsProj X ⋙ 𝟭 (TestOver A))))

seal TorsionCoeff.mulClass in
/-- The one-coordinate case of `exists_move_kernel`. Let `K` be an `ℓ`-torsion coefficient along
`g`, and let the sections `s` and `s'` of `X` agree wherever the sections `x` and `x'` of `ℙ¹` do.
Let `h_max` say that each maximal ideal of a ring `g(c)` is the kernel of some `g(f)`. Then for
every total Ext class `δ` into `K` from ℤ[pt]/ℤ[O], with O the locus where the pull-back of `I`
along `s` is the unit ideal, there is a class `δ'` of the same kind for `s'` with the following
property. For every `φ : C' ⥤ C`, theory `Θ` along `φ ⋙ g` (a coefficient that behaves well on
closed loci), class `T` from `K` restricted along `φ` to `Θ`, and class `v` from
`ℤ[X]/ℤ[I.topPoints]` along `φ ⋙ g` to `Θ`: if the Yoneda product `δ · T` (of `δ` restricted along
`φ` with `T`) is the pull-back of `v` along `I.atSection s`, then `δ' · T` is that of
`v · (η(x) + η(x'))` along `I.atSection s'`. -/
lemma exists_move_kernel_of_eq_imp_eq (K : TorsionCoeff g)
    (h_max : ∀ (c : C) (m : Ideal ((ringOf g).obj c)), m.IsMaximal →
      ∃ (c' : C) (f : c ⟶ c'), RingHom.ker ((ringOf g).map f).hom = m)
    (x x' : (projLineAlong g).sections) (s s' : (g ⋙ X).sections)
    (h_agree : ∀ c : C, x.val c = x'.val c → s.val c = s'.val c)
    (δ : TotalH (relFreeAb (I.whisker (sectionLift g s)).topLocus) K.functor) :
    ∃ δ' : TotalH (relFreeAb (I.whisker (sectionLift g s')).topLocus) K.functor,
      ∀ (C' : Type 1) [Category C'] (φ : C' ⥤ C) (Θ : Theory (φ ⋙ g))
        (T : TotalH ((restrictAlong φ).obj K.functor) Θ.functor)
        (v : TotalH (φ ⋙ g ⋙ relFreeAb I.topPoints) Θ.functor),
        mapThenComp (restrictAlong φ) T δ = pullbackAlong (φ.whiskerLeft (I.atSection s)) v →
          mapThenComp (restrictAlong φ) T δ' =
            pullbackAlong (φ.whiskerLeft (I.atSection s'))
              (comp.flip (Θ.etaAt
                (φ.whiskerLeft (freeAbSectionMap x + freeAbSectionMap x'))).toTotalH v) := by
  -- The product with a class ξ supported where `x = x'` moves δ from `s` to `s'`. Take ideals `J`
  -- with `x = x'` where `J` is zero (`hJ`), and a class `ξ` relative to `J.topLocus` that gives
  -- η(x) + η(x') when its support is forgotten (`hξ`).
  obtain ⟨J, hJ, ξ, hξ⟩ := exists_etaClass_supported_diagonal x x'
  -- `L r` is the family `I` at the section `r` of `X`
  let L (r : (g ⋙ X).sections) : IdealFamily (ringOf g) := I.whisker (sectionLift g r)
  -- the sections `s` and `s'` agree where `J` is zero, and so do `L s` and `L s'`
  have hs_eq (c : C) (hc : J.ideal c = ⊥) : s.val c = s'.val c := h_agree c (hJ c hc)
  have h_L_eq (c : C) (hc : J.ideal c = ⊥) : (L s).ideal c = (L s').ideal c := by
    show I.ideal (X.elementsMk (g.obj c) (s.val c)) = I.ideal (X.elementsMk (g.obj c) (s'.val c))
    rw [hs_eq c hc]
  -- Where `L s'` is the unit ideal, locally `L s` or `J` is the unit ideal too.
  have h_loc :
      IsZariskiLocallyTop (ringOf g)
        (((L s').topLocus ⊓ ((L s).topLocus ⊔ J.topLocus)).preimage (L s').topLocus.ι) :=
    isZariskiLocallyTop_preimage_topLocus_inf_sup h_max h_L_eq
  -- By Zariski descent, classes relative to `(L s').topLocus ⊓ ((L s).topLocus ⊔ J.topLocus)`
  -- come from classes relative to `(L s').topLocus`. Let δ' be the class that restricts to the
  -- product of δ and ξ, pulled back along the diagonal: a point where `L s'` is the unit ideal,
  -- and `L s` or `J` is, lies in `((L s).topLocus ⊓ (L s').topLocus) × pt` or in `pt × J.topLocus`.
  -- (inline: as a separate `have`, the diagonal map no longer matches the `simp only` below)
  obtain ⟨δ', hδ'⟩ :=
    (relFreeAb.isCohomEquiv_of_le inf_le_left
      (K.zariski_descent h_loc)).bijective_pullbackAlong.surjective
      (pullbackAlong
        (relFreeAb.map {app _ := ↾Function.diag} (by
            rintro c y ⟨hy_L', hy_L | hy_J⟩
            · exact .inl ⟨hy_L, hy_L'⟩
            · exact .inr hy_J) ≫
          relFreeAb.prod _ J.topLocus)
        (K.mulClass ξ.toTotalH
          (pullbackAlong (relFreeAb.map (𝟙 _) (inf_le_left (b := (L s').topLocus))) δ)))
  refine ⟨δ', fun C' _ φ Θ T v hv ↦ ?_⟩
  -- The same restriction is injective for Θ, so the claim may be checked after it.
  apply (relFreeAb.isCohomEquiv_of_le (U := (L s').topLocus.whisker φ) (U' := .whisker (_ ⊓ _) φ)
    (fun c y hy ↦ hy.1) (Θ.zariski_descent (h_loc.whisker φ))).bijective_pullbackAlong.injective
  -- Restrict the defining equations of δ' and ξ along φ. (`↓`: `map_restrictAlong_etaClass`
  -- must rewrite η before `map_of` unfolds it.)
  replace hδ' := congrArg (mapThenComp (restrictAlong φ) T) hδ'
  replace hξ := congrArg (TotalH.map (restrictAlong φ)) hξ
  simp only [map_pullbackAlong, map_of, mapThenComp_comp map_homClass,
    ↓map_restrictAlong_etaClass, K.mulClass_naturality] at hδ' hξ ⊢
  -- After `hδ'` and `hv`: in the product with ξ the section s may be replaced by s'
  -- (`mulClass_congr_of_eq_on_zeros`), and the product with ξ, its support forgotten, is the
  -- operator of η(x) + η(x') (`mulClass_eq_comp_etaAt`).
  -- (erw: the restricted functors agree with the rewritten ones only up to definitional equality)
  erw [hδ', hv, pullbackAlong_pullbackAlong,
    Θ.mulClass_congr_of_eq_on_zeros (J.whisker φ) _
      (a' := φ.whiskerLeft (relFreeAb.map (𝟙 _) inf_le_right ≫ I.atSection _)),
    ← Θ.mulClass_eq_comp_etaAt _ (relFreeAb.π _), pullbackAlong_pullbackAlong,
    pullbackAlong_pullbackAlong, pullbackAlong_pullbackAlong]
  · -- Both sides are pulled back along maps that agree on generators. (`congr(…)`: `congrArg`
    -- elaborates the equation of maps without its expected type, and fails.)
    exact congr(pullbackAlong
      $(relFreeAb.hom_ext fun _ _ ↦ .refl (relFreeAb.mk I.topPoints _ ⊗ₜ _)) _)
  · exact hξ
  · -- the two points agree where J is zero
    intro c hc
    exact AddCommGrpCat.ext <| relFreeAb.mem_of_mk_mem (A := φ.obj c)
      (AddMonoidHom.eqLocus _ _) fun _ ↦ congrArg (relFreeAb.mk _) (hs_eq _ hc)

end IdealFamily

end MovingKernel

/-!
## Integration over the line and compared cohomology theories

`New.Variety.lerayHirsch θ` is the map `w ↦ ∑ Φ (w i) · θ i` for an exact functor `Φ`, here a
restriction, where x · y = `New.Variety.TotalH.comp x y` is the Yoneda product (x followed by y).
-/

section ComparedTheories

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Fin _root_.GRHReadable.New.Variety.TotalH _root_.CategoryTheory.Functor.Elements _root_.Finsupp
open _root_.Function hiding comp comp_id id_comp

set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category C] {ℓ : ℕ} {A : Type} [CommRing A] [InvertsPrime A ℓ]
  {g : C ⥤ TestOver A} {N N' : AbFunctor (TestOver A)} {d : ℕ} {ι : Type*} [Fintype ι]

/-! ### Compared theories and natural operations -/

/-- A theory along g with morphisms b i (the field `comparison`, indexed by `Index`) to its
coefficient F (the field `functor`) from the locally constant ℤ/ℓ-valued functions, such that it and
`New.Variety.Theory.locallyConstant` satisfy the projective line formula. -/
structure ComparedTheory (g : C ⥤ TestOver A) extends Theory g where
  /-- The index set of the comparison morphisms. -/
  Index : Type
  /-- The morphisms from the locally constant `ℤ/ℓ`-valued functions along `g` to `functor`. -/
  comparison : Index → H (restrictAlong g Theory.locallyConstant.functor) functor 0
  /-- The coefficient `functor` satisfies the projective line formula. -/
  line_formula : toTorsionCoeff.HasLineFormula
  /-- The theory of locally constant functions satisfies the projective line formula. -/
  line_formula_const : (Theory.locallyConstant (A := A)).HasLineFormula

namespace ComparedTheory

variable (D : ComparedTheory g) {m : ℕ}
  (I : IdealFamily (ringOf (testOfPoint A (projLinePow (Fin m)))))

/-! ### The comparison property and its permanence -/

/-- `D.IsFiniteLerayHirsch N`, for a functor `N` from tests over `A` to abelian groups. Write `L`
for the locally constant `ℤ/ℓ`-valued functions and `F` for the coefficient of `D`. Then (1) the
Leray–Hirsch map of the classes `D.comparison i`, which sends a family `(w i)` of classes in the
total Ext group of `N` into `L` to `∑ i, (w i restricted along g) · D.comparison i`, is a bijection
onto the total Ext group of `g ⋙ N` into `F`, and (2) the total Ext group of `N` into `L` is
finite. -/
def IsFiniteLerayHirsch (N : AbFunctor (TestOver A)) : Prop :=
  IsLerayHirschBasis D.comparison N ∧ Finite (TotalH N (locConstAlong (𝟭 (TestOver A))))

/-- `D.IsFiniteLerayHirsch` is a closed class (`IsClosedClass`): it holds for zero functors, and in
a short exact sequence `0 → X₁ → X₂ → X₃ → 0` with `D.IsFiniteLerayHirsch X₁` it holds for `X₂` if
and only if for `X₃`. -/
lemma isClosedClass_isFiniteLerayHirsch : IsClosedClass D.IsFiniteLerayHirsch := by
  classical
  -- The bijectivity half of `IsFiniteLerayHirsch` is `isClosedClass_isLerayHirschBasis`; it remains
  -- to treat finiteness.
  let L : AbFunctor (TestOver A) := locConstAlong (𝟭 (TestOver A))
  obtain ⟨h_LH_zero, h_LH_ses⟩ : IsClosedClass fun S ↦ IsLerayHirschBasis D.comparison S :=
    isClosedClass_isLerayHirschBasis
  refine ⟨fun N hN ↦ ⟨h_LH_zero N hN, ?_⟩, fun X hX hX₁ ↦ ?_⟩
  · -- The cohomology of a zero functor is trivial in every degree.
    have h_zero : ∀ (F : AbFunctor (TestOver A)) (n : ℕ), Subsingleton (H N F n) :=
      H.subsingleton_of_id_eq_zero hN
    infer_instance
  obtain ⟨h_bij₁, h_fin₁⟩ := hX₁
  have h_bij_iff : IsLerayHirschBasis D.comparison X.X₂ ↔ IsLerayHirschBasis D.comparison X.X₃ :=
    h_LH_ses X hX h_bij₁
  -- In the exact triangle, each of the groups of `X.X₂` and `X.X₃` lies between the other one
  -- and that of `X.X₁`.
  obtain ⟨h_exact_mid, -, h_exact_quot⟩ := exact_triangle hX L
  have h_fin_iff : Finite (TotalH X.X₂ L) ↔ Finite (TotalH X.X₃ L) := by
    constructor
    · intro h_fin₂
      exact finite_of_exact h_exact_quot
    · intro h_fin₃
      exact finite_of_exact h_exact_mid
  exact h_bij_iff.and h_fin_iff

/-- In a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of functors on tests over `A`, if
`D.IsFiniteLerayHirsch` holds for `X₂` and `X₃`, it holds for `X₁`. -/
lemma isFiniteLerayHirsch_of_shortExact {X : ShortComplex (AbFunctor (TestOver A))}
    (h : ShortComplex.ShortExact X) (h_good₂ : D.IsFiniteLerayHirsch X.X₂)
      (h_good₃ : D.IsFiniteLerayHirsch X.X₃) :
    D.IsFiniteLerayHirsch X.X₁ := by
  classical
  obtain ⟨h_bij₂, h_fin₂⟩ := h_good₂
  obtain ⟨h_bij₃, h_fin₃⟩ := h_good₃
  -- Finite: in the exact triangle, the group of `X.X₁` lies between those of `X.X₂` and `X.X₃`.
  obtain ⟨-, h_exact_sub, -⟩ := exact_triangle h (locConstAlong (𝟭 (TestOver A)))
  have h_fin₁ : Finite (TotalH X.X₁ (locConstAlong (𝟭 (TestOver A)))) :=
    finite_of_exact h_exact_sub
  -- Bijective: five lemma in the rotated ladder, whose terms are those of `X.X₁` (shifted by one
  -- degree), `X.X₃` and `X.X₂`; it is applied degree by degree to the truncated maps.
  have h_trunc₁ : ∀ n : ℕ, Bijective (truncMap
    (degreeTrunc_comp_lerayHirsch D.comparison X.X₁ n)) :=
    fun n ↦ ((lerayHirsch.longExact_hom h).rotate.five_lemma
      (isLerayHirschBasis_iff_allBijective_truncMap.mp h_bij₂)).mp
        (isLerayHirschBasis_iff_allBijective_truncMap.mp h_bij₃) (n + 1)
  exact ⟨isLerayHirschBasis_iff_allBijective_truncMap.mpr h_trunc₁, h_fin₁⟩

/-- Let `α : N ⟶ N'` be a map of functors on tests over `A` such that, for every functor `g` from a
category `C` to tests over `A` and every functor `F` on `C` with Zariski descent along `g`,
pull-back along `α` (restricted along `g`) is a bijection of total Ext groups into `F`
(`IsCohomEquiv`). Then `D.IsFiniteLerayHirsch N` holds if and only if `D.IsFiniteLerayHirsch N'`
holds. -/
lemma isFiniteLerayHirsch_iff_of_isCohomEquiv (α : N ⟶ N')
    (h : ∀ {C : Type 1} [Category C] {F : AbFunctor C} (g : C ⥤ TestOver A),
      HasZariskiDescent (ringOf g) F → IsCohomEquiv F (g.whiskerLeft α)) :
    D.IsFiniteLerayHirsch N ↔ D.IsFiniteLerayHirsch N' := by
  classical
  -- Pull-back along `α` is bijective in the constant theory and in `D`.
  have h_const : Bijective (pullbackAlong (G := locConstAlong (𝟭 (TestOver A))) α) :=
    (h (𝟭 (TestOver A)) Theory.locallyConstant.zariski_descent).bijective_pullbackAlong
  have h_D : Bijective (pullbackAlong (G := D.functor) (g.whiskerLeft α)) :=
    (h g D.zariski_descent).bijective_pullbackAlong
  -- The two comparison maps `lerayHirsch` form a commutative square with these pull-backs.
  have h_bij_iff : IsLerayHirschBasis D.comparison N' ↔ IsLerayHirschBasis D.comparison N :=
    Comparison.bijective_iff_of_comm_sq (lerayHirsch_mapRange_comp _ map_homClass)
      (mapRange_bijective _ _ h_const) h_D
  exact (h_bij_iff.and h_const.finite_iff).symm

-- Without the seal, unification unfolds `Abelian.Ext` into the derived category and is slow.
seal Abelian.Ext in
/-- `D.IsFiniteLerayHirsch` passes to retracts by natural operations. Let `N` have flat values,
write `N / ℓ` for `abCoker (ℓ • 𝟙 N)`, and let `r i : N / ℓ → N'` and `ρ i : N' → N` be operations
without parameters (`NaturalOp 0`). If `∑ i, ρ i (r i x)` is always the pull-back of `x` along
`N → N / ℓ`, then `D.IsFiniteLerayHirsch N'` implies `D.IsFiniteLerayHirsch N`. -/
lemma isFiniteLerayHirsch_of_retract [HasFlatValues N] (r : ι → NaturalOp 0 (abCoker (ℓ • 𝟙 N)) N')
    (ρ : ι → NaturalOp 0 N' N)
    (h_sum : ∀ (t : LineStage A 0) (x : TotalH (t.toTestOver ⋙ abCoker (ℓ • 𝟙 N)) t.theory.functor),
      ∑ i : ι, (ρ i).app t ((r i).app t x) =
        pullbackAlong (t.toTestOver.whiskerLeft (abCoker.π (ℓ • 𝟙 N))) x)
    (hN' : D.IsFiniteLerayHirsch N') :
    D.IsFiniteLerayHirsch N := by
  classical
  -- Write `b M` for the comparison map on `M`. It commutes with the operations `r i` and `ρ i`,
  -- and by `h_sum` every class on `N` is `∑ i, ρ i (r i x)` for a class `x` on `N / ℓ`.
  -- `stL` and `stD` are the stages of the constant theory and of `D`, with the one section
  -- of `(ℙ¹)^0`.
  obtain ⟨⟨hN'_inj, hN'_surj⟩, hN'_fin⟩ := hN'
  let stL : LineStage A 0 :=
    ⟨Theory.locallyConstant, D.line_formula_const, nofun, fun _ ↦ funext nofun⟩
  let stD : LineStage A 0 := ⟨D.toTheory, D.line_formula, g.sectionsPrecomp stL.points⟩
  let L : AbFunctor (TestOver A) := locConstAlong (𝟭 (TestOver A))
  let b (M : AbFunctor (TestOver A)) : (D.Index →₀ TotalH M L) →ₗ[ℤ] TotalH (g ⋙ M) D.functor :=
    lerayHirsch D.comparison M
  have h_nat {M M' : AbFunctor (TestOver A)} (s : NaturalOp 0 M M') (w : D.Index →₀ TotalH M L) :
      b M' (w.mapRange (s.app stL) (s.app stL).map_zero) = s.app stD (b M w) :=
    -- `(… :)`: the stated type is that of `lerayHirsch_naturality` with `b`, `stL`, `stD` unfolded.
    (lerayHirsch_naturality D.comparison (s.app stL)
      (fun i ↦ s.naturality stL g _ D.line_formula (D.comparison i).toTotalH) w :)
  -- Onto: each `r i x` is a value of `b N'`, so `ρ i (r i x)` is a value of `b N`.
  have h_surj : Surjective (b N) := by
    intro y
    obtain ⟨x, rfl⟩ := D.pullbackAlong_abCoker_pi_surjective (N := g ⋙ N) y
    -- By `h_sum` for `D`, the pull-back of `x` is `∑ i, ρ i (r i x)`.
    have h_mem : ∑ i, (ρ i).app stD ((r i).app stD x) ∈ LinearMap.range (b N) := by
      refine (b N).range.sum_mem fun i _ ↦ ?_
      obtain ⟨w, hw⟩ := hN'_surj ((r i).app stD x)
      exact ⟨w.mapRange ((ρ i).app stL) ((ρ i).app stL).map_zero,
        (h_nat (ρ i) w).trans (congrArg _ hw)⟩
    obtain ⟨a, ha⟩ := h_mem
    exact ⟨a, ha.trans (h_sum stD x)⟩
  -- `N` is flat and the coefficients are killed by `ℓ`, so pull-back `π` from `N / ℓ` is onto.
  let π : TotalH (abCoker (ℓ • 𝟙 N)) L →+ TotalH N L := pullbackAlong (abCoker.π (ℓ • 𝟙 N))
  have hπ : Surjective π := stL.theory.pullbackAlong_abCoker_pi_surjective
  have hπ_sum (x : TotalH (abCoker (ℓ • 𝟙 N)) L) : ∑ i, (ρ i).app stL ((r i).app stL x) = π x :=
    h_sum stL x
  have h_inj : Injective (b N) := by
    -- An element of the kernel is the pull-back along `π` of a family `w` of classes on `N / ℓ`.
    refine (injective_iff_map_eq_zero _).2
      ((mapRange_surjective _ π.map_zero hπ).forall.mpr fun w hw ↦ Finsupp.ext fun m ↦ ?_)
    have hw' :
        comp (homClass ((restrictAlong g).map (abCoker.π (ℓ • 𝟙 N)))) (b (abCoker (ℓ • 𝟙 N)) w) =
          0 :=
      (lerayHirsch_mapRange_comp D.comparison map_homClass w).symm.trans hw
    -- `δ` is the connecting map of `0 → N → N → N / ℓ → 0`; its image is the kernel of `π`.
    -- `h_ses` is stated in terms of `h_comp_zero`, so that fact stays in context
    obtain ⟨h_comp_zero, h_ses⟩ := shortExact_nsmul_abCoker (ℓ := ℓ) (N := N)
    let δ : TotalH N L →+ TotalH (abCoker (ℓ • 𝟙 N)) L := comp h_ses.extClass.toTotalH
    obtain ⟨-, -, h_exact⟩ := exact_triangle h_ses L
    -- `b w` pulls back to zero, so it is a coboundary, of some `b N u` since `b N` is onto.
    obtain ⟨-, -, h_exact_g⟩ := exact_triangle (h_ses.map_of_exact (restrictAlong g)) D.functor
    obtain ⟨v, hv⟩ := (h_exact_g _).mp hw'
    obtain ⟨u, hu⟩ := h_surj v
    have h_cob :
        b (abCoker (ℓ • 𝟙 N)) (u.mapRange δ δ.map_zero) = b (abCoker (ℓ • 𝟙 N)) w :=
      calc b (abCoker (ℓ • 𝟙 N)) (u.mapRange δ δ.map_zero)
          _ = comp (h_ses.map_of_exact (restrictAlong g)).extClass.toTotalH (b N u) :=
            lerayHirsch_mapRange_comp D.comparison (map_extClass h_ses) u
          _ = comp (h_ses.map_of_exact (restrictAlong g)).extClass.toTotalH v := by rw [hu]
          _ = b (abCoker (ℓ • 𝟙 N)) w := hv
    -- `b N'` is injective and commutes with `r i`, so `r i` does not distinguish `w` from `δ u`.
    have h_r (i : ι) : (r i).app stL (δ (u m)) = (r i).app stL (w m) := by
      have h_image :
          b N' ((u.mapRange δ δ.map_zero).mapRange ((r i).app stL) ((r i).app stL).map_zero) =
            b N' (w.mapRange ((r i).app stL) ((r i).app stL).map_zero) := by
        rw [h_nat, h_nat, h_cob]
      have h_eq : (u.mapRange δ δ.map_zero).mapRange ((r i).app stL) ((r i).app stL).map_zero =
          w.mapRange ((r i).app stL) ((r i).app stL).map_zero :=
        hN'_inj h_image
      -- Evaluate at `m`; `Finsupp.mapRange_apply` holds by definition.
      exact DFunLike.congr_fun h_eq m
    calc π (w m)
      _ = ∑ i, (ρ i).app stL ((r i).app stL (δ (u m))) := by simp only [h_r, hπ_sum]
      _ = π (δ (u m)) := hπ_sum _
      _ = 0 := h_exact.apply_apply_eq_zero _
  -- Finite: the cohomology of `N` is the image of a finite product of copies of that of `N'`.
  have h_onto : Surjective fun v : ι → TotalH N' L ↦ ∑ i, (ρ i).app stL (v i) := by
    intro y
    obtain ⟨x, rfl⟩ := hπ y
    exact ⟨fun i ↦ (r i).app stL x, hπ_sum x⟩
  exact ⟨⟨h_inj, h_surj⟩, .of_surjective _ h_onto⟩

/-! ### Pairs in a power of the projective line -/

-- Without the seal, unification unfolds `Abelian.Ext` into the derived category and is slow.
seal Abelian.Ext in
/-- `D.IsFiniteLerayHirsch` passes from `N` to `ℤ[(ℙ¹)^m]/ℤ[U]`, `U = I.topPoints`, given classes
`β i` from it to `N`, operations `T i` with `d` parameters in `ℙ¹` from its quotient by `ℓ` to `N`,
and `σ` sending parameters to coordinates, such that (`h_sum_eq_foldr`) for every stage `t` with
points `t.points`, section `q'` and class `w`, `∑ i, β i · T i (w)` and
`w · ∏ j, (η(t.points j) + η(q' (σ j)))` agree after pull-back along `I.atSection q'`. -/
lemma isFiniteLerayHirsch_of_integrate_params (β : ι → TotalH (relFreeAb I.topPoints) N)
    (hN : D.IsFiniteLerayHirsch N)
    (σ : Fin d → Fin m) (T : ι → NaturalOp d (abCoker (ℓ • 𝟙 (relFreeAb I.topPoints))) N)
    (h_sum_eq_foldr : ∀ (t : LineStage A d)
        (q' : (t.toTestOver ⋙ ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin m)).sections)
        (w : TotalH (t.toTestOver ⋙ abCoker (ℓ • 𝟙 (relFreeAb I.topPoints))) t.theory.functor),
      pullbackAlong (I.atSection q')
          (∑ i : ι, mapThenComp (restrictAlong t.toTestOver) ((T i).app t w) (β i)) =
        pullbackAlong (I.atSection q')
          (foldr d
            (fun j : Fin d ↦
              comp.flip
                (t.theory.etaAt
                  (freeAbSectionMap (projLinePow.component t.points j) +
                    freeAbSectionMap (projLinePow.component q' (σ j)))).toTotalH)
            (pullbackAlong (t.toTestOver.whiskerLeft (abCoker.π (ℓ • 𝟙 (relFreeAb I.topPoints))))
              w))) :
    D.IsFiniteLerayHirsch (relFreeAb I.topPoints) := by
  -- Induction on the number `d` of parameters: integrating over the line removes the first one.
  induction d with
  | zero =>
    -- No parameter: `isFiniteLerayHirsch_of_retract` applies once the `T i` followed by composition
    -- with the `β i` sum to pull-back along the projection to the cokernel of `ℓ`.
    let ρ (i : ι) : NaturalOp 0 N (relFreeAb I.topPoints) :=
      ⟨fun t ↦ comp (map (restrictAlong t.toTestOver) (β i)), fun t φ _Θ _l _b _x ↦
        mapThenComp_comp (map_restrictAlong_restrictAlong t.toTestOver φ (β i))⟩
    refine D.isFiniteLerayHirsch_of_retract T ρ (fun t x ↦ ?_) hN
    -- The identity may be checked after restriction `r` to the points of `X` and evaluation at
    -- the tautological section (`isBijective_relFreeAb_tautologicalSection`): there it is
    -- `h_sum_eq_foldr`.
    let X : t.Base ⥤ Type 1 := t.toTestOver ⋙ ringOf (𝟭 (TestOver A)) ⋙ projLinePow (Fin m)
    let r {S : AbFunctor t.Base} :
        TotalH S t.theory.functor →+ TotalH (elementsProj X ⋙ S)
          (t.theory.onElements (X := X)).functor :=
      mapThenComp (restrictAlong (elementsProj X)) (.homClass (𝟙 _))
    let t' : LineStage A 0 :=
      ⟨t.theory.onElements (X := X), t.line_formula.onElements,
        (elementsProj X).sectionsPrecomp t.points⟩
    -- `r` commutes with every operation and with pull-back from the cokernel of `ℓ`.
    have h_nat {M M' : AbFunctor (TestOver A)} (s : NaturalOp 0 M M')
      (y : TotalH (t.toTestOver ⋙ M) t.theory.functor) :
        r (s.app t y) = s.app t' (r y) :=
      s.naturality t (elementsProj X) t.theory.onElements t.line_formula.onElements
        (.homClass (𝟙 _)) y
    have h_proj :
        r (pullbackAlong (t.toTestOver.whiskerLeft (abCoker.π _)) x) =
          pullbackAlong ((elementsProj X ⋙ t.toTestOver).whiskerLeft (abCoker.π _)) (r x) :=
      mapThenComp_comp map_homClass
    refine (isBijective_relFreeAb_tautologicalSection
      (I.topPoints.whisker t.toTestOver)).bijective_totalH.injective ?_
    -- After `r`, the left side is the sum of the operations at `t'` applied to `r x`.
    have h_sum_r :
        r (∑ i, (ρ i).app t ((T i).app t x)) = ∑ i, (ρ i).app t' ((T i).app t' (r x)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (h_nat (ρ i) _).trans (congrArg _ (h_nat (T i) x))
    change comp _ (r _) = comp _ (r _)
    -- `erw`: the target is well typed only after unfolding `Comparison.restrict`.
    erw [h_sum_r, h_proj]
    -- This is `h_sum_eq_foldr` at `t'` and the tautological section `a ↦ a.2` of `X`.
    exact h_sum_eq_foldr t' ⟨fun a ↦ a.2, fun f ↦ f.2⟩ (r x)
  | succ d ih =>
    -- Apply the induction hypothesis to the integrated operations.
    refine ih (fun j ↦ σ j.succ) (fun i ↦ (T i).integrate) fun t q' w ↦ ?_
    -- By `integrate_mul_cupClass`, the right side is the integral of its restriction to the line
    -- times the factor of the first parameter.
    refine Eq.trans ?_
      (t.line_formula.integrate_mul_cupClass _
        (t.theory.etaAt (freeAbSectionMap (projLinePow.component q' (σ 0)))).toTotalH)
    -- Composition on the left commutes with integration, so the left side is an integral too.
    have comp_int {S S' : AbFunctor t.Base} (ξ : TotalH S' S) :
        ∀ x : TotalH (elementsProj (projLineAlong t.toTestOver) ⋙ S)
            (elementsProj (projLineAlong t.toTestOver) ⋙ t.theory.functor),
          comp ξ (t.line_formula.integrate x) =
            t.line_formula.integrate
              (comp (map (restrictAlong (elementsProj (projLineAlong t.toTestOver))) ξ) x) :=
      t.line_formula.integrate_naturality (φ := 𝟭 _) t.line_formula
        (lerayHirsch_mapRange_comp _ rfl)
    -- `erw`: the summands match `comp_int` only after unfolding `NaturalOp.integrate`.
    erw [Finset.sum_congr rfl fun i _ ↦ comp_int .., ← map_sum, comp_int]
    -- Push restriction into the products, split off the first factor in `h_sum_eq_foldr`, and
    -- write the remaining products as folds over lists.
    simp only [map_comp_assoc, map_restrictAlong_restrictAlong, map_homClass,
      TorsionCoeff.map_etaAt_onElements, foldr_succ, foldr_eq_finRange_foldr] at h_sum_eq_foldr ⊢
    -- Restriction to the line passes through the fold factor by factor.
    conv_rhs => erw [← map_add, ← map_add, map_foldr_etaAt, map_pullbackAlong]
    -- The integrands agree by `h_sum_eq_foldr` over the points of the line, with the tautological
    -- point as first parameter.
    exact congrArg _ (h_sum_eq_foldr t.consTautologicalPoint ((elementsProj _).sectionsPrecomp q')
      _)

end ComparedTheory

end ComparedTheories

end New.Variety

end
end GRHReadable
end


