-- Prove2me | solution 1 for GRHReadable.New.Selmer.SelmerDatum.exists_length_tiedSelmer_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:51:29.562864+00:00
-- url     : https://prove2.me/submissions/8173f7d8-a6af-4d59-81dd-399ffcc731d2

import Mathlib
import Definitions.hex_1f.hex_b2.Def_GRHReadableT125
import Theorems.hex_28.hex_5f.Thm_GRHReadable_New_DiscreteModule_FiniteKilledFixedInj_isHigmanProjective_of_coprime
import Theorems.hex_93.hex_6c.Thm_GRHReadable_New_DiscreteModule_IsShortExact_restrictAlong
import Theorems.hex_2e.hex_eb.Thm_GRHReadable_New_DiscreteModule_devissage_induction
import Theorems.hex_65.hex_18.Thm_GRHReadable_New_DiscreteModule_exists_open_sylow
import Theorems.hex_8f.hex_d2.Thm_GRHReadable_New_DiscreteModule_trivialisedCocycles_hasFewCocycles_of_isShortExact
import Theorems.hex_12.hex_97.Thm_GRHReadable_New_IsLargeLevel_SplitPlaces_card_trivialisedCocycles_eq_of_isHigmanProjective
import Theorems.hex_cf.hex_fa.Thm_GRHReadable_New_IsLargeLevel_SplitPlaces_card_trivialised_of_isHigmanProjective
import Theorems.hex_38.hex_6d.Thm_GRHReadable_New_IsLargeLevel_SplitPlaces_fixes_sub_of_frobeniiDetectRoots
import Theorems.hex_50.hex_b9.Thm_GRHReadable_New_IsLargeLevel_SplitPlaces_mem_and_conj_mem
import Theorems.hex_d5.hex_e4.Thm_GRHReadable_New_RelationSetting_exists_splitPlaces_forall_exists_mem_relations

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.ContinuousCocycles
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Continuous cohomology of discrete modules: cocycles, H², cyclic classes, local Artin map

This file builds the part of continuous group cohomology used in this library, using explicit
cochains. It works with a representation `ρ` of a topological group `G` on a discrete `R`-module
`M`, and with discrete modules `New.DiscreteModule R Γ`. It also defines the cyclic class of a
character into `ℚ/ℤ` and an invariant, and the basic objects of local class field theory, where `Γ`
is a Galois group of `Ω` over `K`. It then treats restriction and short exact sequences of discrete
modules, and counts continuous 1-cocycles along exact sequences.

## Main definitions and results

* `New.Z2`, `New.B2`, `New.H2`: continuous 2-cocycles, coboundaries and their quotient.
* `New.QZ`, `New.QZ.carry`, `New.QZChar`: the discrete group `ℚ/ℤ`, the carry of two representatives
  in `[0, 1)`, and continuous characters into `ℚ/ℤ`.
* `New.cyclicClass`: the class of `(g, h) ↦ carry (χ g) (χ h) • w`, additive in `χ` and in `w`.
* `New.IsClassOfInvariant`, `New.Cohomology.classOfInvariant`: the map from `ℚ/ℤ` to `H²(Γ, Ωˣ)`
  normalised on unramified cyclic classes.
* `New.IsLocalArtin`, `New.localArtin`, `New.placeOver`: the local Artin map, defined by duality
  with the cyclic classes `New.cyclicClass`, its version on the completion of a number field at a
  prime, and a chosen place over that prime.
* `New.DiscreteModule R Γ`: a discrete `R`-module with a continuous `R`-linear action of `Γ`.

Notions from other files:
* `New.DiscreteUnits Ω`: the group `Ωˣ` written additively, with the discrete topology;
  `New.unitsRep` is the action of `Γ` on it.
* `New.IsFrob A q σ`: `σ` stabilises `A` and `σ • x ≡ x ^ q` modulo the maximal ideal of `A`;
  `New.inertiaGroup Γ A` is the case `q = 1`.
* `New.IsPlaceOver A v`: the valuation subring `A` of `Ω` lies over the prime `v` of the number
  field `K`: an integer of `K` lies in the maximal ideal of `A` exactly when it lies in `v`.

## Relation to the literature

Known; see `Lib.ClassField.GaloisCohomology.KummerCyclicClasses`, `Lib.ClassField.Local.ArtinMap`,
`Lib.ClassField.Places.LocalFields` and `Lib.ClassField.LocalDuality.CrystallineDuality` for
sources.
-/

noncomputable section

/-!
## Continuous cocycles, H² and compatible pairs

Cochains are functions `G → M` and `G × G → M` (inhomogeneous cochains).

* `New.actionRep`, `New.charRep`: the representation given by a homomorphism into a monoid acting on
  `M`, and the one in which a character `G → Rˣ` acts by scalars.
-/

/-!
## Characters into ℚ/ℤ and the cyclic class of (χ, w)

Symbols in the second cohomology: for a character `χ` and an invariant `w`, the class of the cocycle
`(g, h) ↦ carry (χ g) (χ h) • w`. This class is defined directly by this cocycle; it is the cup
product of `w` with the image `δχ` of `χ` under the connecting map of `0 → ℤ → ℚ → ℚ/ℤ → 0`. This
identification is not proved here, and nothing in this file uses it.

* `New.QZ`: the discrete group `ℚ/ℤ`; `New.QZ.fracRep`: the representative in `[0, 1)`.
* `New.QZ.carry`: the integer `fracRep a + fracRep b - fracRep (a + b)` (`New.QZ.cast_carry`), which
  is 0 or 1 since both representatives lie in `[0, 1)`.
-/

/-!
## Definitions for local class field theory

`A` is a valuation subring of `Ω`. `A.valuation` is multiplicative and below `1` on the maximal
ideal.

Several objects are chosen by `epsilon` from their characteristic property. `New.DiscreteUnits Ω` is
`Ωˣ` written additively, with the action `New.unitsRep`.
-/

/-!
## Discrete modules: restriction, short exact sequences, functions on a finite quotient

* `New.DiscreteModule.restrictAlong`, `New.DiscreteModule.restrictTo`: restriction along a
  continuous homomorphism, and to a subgroup.
* `New.DiscreteModule.submodule`, `New.DiscreteModule.quotient`: a stable submodule, and the
  quotient by it.
* `New.DiscreteModule.funModule`: the functions from the finite quotient `Γ ⧸ U` to `A`, with `g`
  sending `f` to `x ↦ g (f (g⁻¹ • x))`. The maps `New.DiscreteModule.const` go into it and
  `New.DiscreteModule.sum` out of it.
-/

namespace New.DiscreteModule

variable {R Γ : Type} {G : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [Group G]
  [TopologicalSpace G] (M A : DiscreteModule R Γ)

/-! ### Morphisms, cohomology and restriction -/

variable {M} {N P : DiscreteModule R Γ} (ι : M.Hom N) (π : N.Hom P) (φ : G →ₜ* Γ)

/-! ### Short exact sequences -/

variable {ι π} (W : Submodule R A.V) (h : ∀ (g : Γ), W ≤ Submodule.comap (A.ρ g) W)

/-- For a `Γ`-stable submodule `W` of `A`, the inclusion and the quotient map form a short exact
sequence `0 → W → A → A ⧸ W → 0` of discrete `Γ`-modules. -/
lemma isShortExact_submodule (W : Submodule R A.V)
    (hW_stable : ∀ g : Γ, W ≤ Submodule.comap (A.ρ g) W) :
    (A.submodule W hW_stable).IsShortExact (P := A.quotient W hW_stable)
      ⟨W.subtype, fun _ : Γ ↦ rfl⟩ ⟨W.mkQ, fun _ : Γ ↦ rfl⟩ :=
  ⟨W.injective_subtype, LinearMap.exact_subtype_mkQ W, W.mkQ_surjective⟩

end New.DiscreteModule

/-!
## Counting continuous 1-cocycles along exact sequences

* `New.DiscreteModule.Hom.mapZ1`: the map on continuous 1-cocycles given by an equivariant map.
* `New.DiscreteModule.card_eq_mul_of_exact`: for an exact sequence of groups `0 → A → B → C`, a
  subgroup `W` of `B` has as many elements as its preimage in `A` times its image in `C`.
* `New.DiscreteModule.Hom.card_eq_card_comap_mul_card_map`: the same count for a group `W` of
  continuous 1-cocycles of `N`, along `0 → Z¹(M) → Z¹(N) → Z¹(P)` for `0 → M → N → P` exact.

Cardinalities are `Nat.card`, which is `0` on infinite types.
-/

section CocycleCounts

open _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.AddSubgroup _root_.AddSubgroup

namespace New.DiscreteModule

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  {M N P : DiscreteModule R Γ} (ι : M.Hom N) {π : N.Hom P}

/-- Let `f : A → B` be injective and `g : B → C` have kernel the image of `f`. Then for every
additive subgroup `W` of `B`, the cardinality of `W` is that of its preimage under `f` times that of
its image under `g`. -/
lemma card_eq_mul_of_exact {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C] (f : A →+ B)
    (g : B →+ C) (hf : Injective f) (h_exact : Exact f g) (W : AddSubgroup B) :
    Nat.card W = Nat.card (comap f W) * Nat.card (map g W) := by
  -- The kernel of `g` on `W` is `W` met with the range of `f`, a copy of `comap f W`; its
  -- index in `W` is the order of the image.
  have h_ker : Nat.card (comap f W) = Nat.card (g.ker.addSubgroupOf W) := by
    rw [← card_map_of_injective hf, map_comap_eq, h_exact.addMonoidHom_ker_eq,
      ← addSubgroupOf_map_subtype, card_subtype]
  rw [h_ker, ← relIndex_ker, relIndex, card_mul_index]

/-- In a short exact sequence `0 → M → N → P → 0` of discrete `Γ`-modules, given by `ι : M → N` and
`π : N → P`, the number of elements of `N` is that of `M` times that of `P`. -/
lemma IsShortExact.card_eq_card_mul_card {ι : M.Hom N} (h : M.IsShortExact ι π) :
    Nat.card N = Nat.card M * Nat.card P := by
  obtain ⟨h_inj, h_exact, h_surj⟩ : Injective ι ∧ Exact ι π ∧ Surjective π := h
  -- Count along `W = ⊤`: its preimage is all of `M` and, as `π` is onto, its image all of `P`.
  have h_card : Nat.card (⊤ : AddSubgroup N) =
      Nat.card (comap (ι : M →+ N) ⊤) * Nat.card (map (π : N →+ P) ⊤) :=
    card_eq_mul_of_exact (ι : M →+ N) (π : N →+ P) h_inj h_exact ⊤
  rwa [comap_top, map_top_of_surjective (π : N →+ P) h_surj, card_top, card_top, card_top] at h_card

end New.DiscreteModule

end CocycleCounts

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.KummerCyclicClasses
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Cup products, Hilbert 90, Kummer cocycles and cyclic symbols in Galois cohomology

This file studies the Galois cohomology of `Ωˣ` for a group Γ acting on a field Ω. The group `Ωˣ` is
written additively (`New.DiscreteUnits`, with action `New.unitsRep`). In the last two sections Γ is
the profinite Galois group of Ω/K (`New.IsProGalois`). Take a continuous character χ : Γ → ℚ/ℤ with
kernel U and a Γ-invariant w in `Ωˣ`. The symbol (χ, w) = `New.cyclicClass ρ χ w` is the class in H²
of (g, h) ↦ carry(χ(g), χ(h))·w. The file first treats cup products of 1-cocycles, annihilators of
pairings, and a descent lemma for semilinear actions. Finally it shows that the classes vanishing on
U are the symbols (χ, w), and that (χ, w) = 0 exactly when w is a norm from U, that is, a field norm
from the field cut out by χ.

## Main definitions and results

* `New.cupProduct`, `New.cupProduct_flip`: the cup product of 1-cocycles, with values in `H²`, and
  its anticommutativity; `New.DiscreteModule.evalCup` is the case of the evaluation pairing.
* `New.Period.mem_span_fixed`: for a semilinear action, a vector fixed by a subgroup U of finite
  index is a linear combination of invariant vectors, provided every element outside U moves some
  U-fixed scalar. The invariant vectors are traces over the finitely many cosets, and Dedekind's
  independence of characters shows that their span contains the vector.
* `New.hilbert90_unitsRep`: Hilbert 90, every continuous 1-cocycle with values in `Ωˣ` is a
  coboundary.
* `New.exists_kummer_cocycle`: if `Γ` fixes the `n`-th roots of unity (`ζ ^ k` is
  `New.rootPowHom Ω n k` for a chosen primitive `n`-th root of unity `ζ`), an invariant `x = a ^ n`
  gives a homomorphism `f : Γ → ℤ/n` with `g a / a = ζ ^ f g`.
* `New.mk_eq_neg_cyclicClass_ofZModCocycle`: the cup product of `g ↦ g a / a` with `ξ : Γ → ℤ/n` is
  minus the cyclic class of `ξ / n` and `a ^ n`.
* `New.QZChar.cyclicClass_spec`: the classes in `H²(Γ, Ωˣ)` that die on `U` are the symbols `(χ, w)`
  of `New.cyclicClass` with `w` in `Kˣ` (embedded in `Ωˣ` by `New.DiscreteUnits.ofBase`), and
  `(χ, w) = 0` exactly when `w` is a norm from `U`. The two hard directions are
  `New.QZChar.exists_eq_cyclicClass_of_resH2_eq_zero` and
  `New.QZChar.exists_corestrictH0_eq_of_cyclicClass_eq_zero`.

Notions from other files:
* `New.DiscreteModule R Γ`: an `R`-module `V` with the discrete topology and a continuous `R`-linear
  action `ρ` of Γ; `New.Z1 ρ` and `New.Z2 ρ` are its continuous 1- and 2-cocycles.
* `New.unitsRep`: the ℤ-linear representation of Γ on Ω^× (written additively) coming from the
  action of Γ on the field Ω by ring automorphisms.
* `New.DiscreteModule.H2`: The continuous cohomology H²(Γ,A) of a discrete Γ-module A: 2-cocycles
  modulo the functions (g,h) ↦ g c(h) − c(gh) + c(g) with c continuous.
* `New.QZ` is ℚ/ℤ. `New.QZ.carry`: for a, b in ℚ/ℤ, the integer part (0 or 1) of the sum of their
  representatives in [0,1); `New.cyclicClass ρ χ w` is the class of the cocycle (g,h) ↦ carry(χ(g),
  χ(h))·w.
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.

## Relation to the literature

Known result: the parts of Galois cohomology in degrees ≤ 2 listed above, namely cup products,
Hilbert 90, Kummer cocycles and the symbols of cyclic extensions. Only explicit continuous cocycles
are used. Shapiro's lemma and corestriction (summation of functions on a coset space) come from
`Lib.ClassField.GaloisCohomology.ShapiroCorestriction`. Source: J.-P. Serre, Galois Cohomology
(1997); Neukirch–Schmidt–Wingberg, Cohomology of Number Fields (2nd ed. 2008), Ch. I, VI;
Atiyah–Wall in Cassels–Fröhlich (1967), IV §8.
-/

noncomputable section

/-!
## Elementary lemmas on the multiplicative group written additively

`New.DiscreteUnits Ω` is the group `Ωˣ` written additively, and `(x.toMul : Ω)` is the field element
underlying `x`.
-/

/-!
## Cup products, Hom modules and orders of annihilators

Orders are `Nat.card`, which is `0` for infinite groups.

* `New.DiscreteModule.cartierDual`: additive maps `M → Ωˣ` for finite `M`, with
  `g • f = g ∘ f ∘ g⁻¹`.
-/

namespace New

open _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.QuotientAddGroup _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.DFunLike _root_.GRHReadable.Nat _root_.Nat _root_.GRHReadable.New.DiscreteModule

variable {R R' S : Type}
  (Γ : Type) [CommRing R] [CommRing R'] [CommRing S] [Group Γ] [TopologicalSpace Γ]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] [IsAlgClosed Ω]
  [IsProGalois Γ K Ω] {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

variable {Γ}
  (W : DiscreteModule S Γ) (M : DiscreteModule R Γ) (N : DiscreteModule R' Γ) (b : A →+ B →+ C)

/-! ### Annihilators -/

/-- Let `β : A × B → C` be biadditive and let `e` identify ℚ/ℤ (`New.QZ`) with `C`. The index in
`B` of the right kernel `{y | ∀ x, β x y = 0}` divides the index in `A` of the left kernel
`{x | ∀ y, β x y = 0}`. -/
lemma index_ker_flip_dvd (e : QZ ≃+ C) (β : A →+ B →+ C) : β.flip.ker.index ∣ β.ker.index := by
  by_cases! h_inf : Infinite (A ⧸ β.ker)
  · -- an infinite index is `0`, which every number divides
    simp [index_eq_zero_iff_infinite.mpr h_inf]
  -- `f` maps `B` to the dual of the finite group `A ⧸ β.ker`, which has `β.ker.index` elements
  let f : B →+ (A ⧸ β.ker →+ QZ) := (kerLift β).flip.compr₂ e.symm
  have h_ker_le : f.ker ≤ β.flip.ker := fun y hy ↦ by simpa [f, ext_iff, forall_mk] using hy
  calc
    β.flip.ker.index ∣ f.ker.index := index_dvd_of_le h_ker_le
    _ ∣ Nat.card (A ⧸ β.ker →+ QZ) := card_dvd_of_injective (kerLift f) (kerLift_injective f)
    _ = β.ker.index := card_hom_QZ (A ⧸ β.ker)

/-- Let `b : A × B → C` be biadditive and let `e` identify ℚ/ℤ (`New.QZ`) with `C`. For a subgroup
`L` of `A` with annihilator `L^⊥ = pairingAnnihilator b L` in `B`,
`#L^⊥ · #L = #B · #(L ∩ left kernel of b)`, where `#` is `Nat.card` (`0` for infinite groups). -/
lemma card_pairingAnnihilator_mul_card (b : A →+ B →+ C) (e : QZ ≃+ C) (L : AddSubgroup A) :
    Nat.card (pairingAnnihilator b L) * Nat.card L = Nat.card B * Nat.card ↥(b.ker ⊓ L) := by
  -- Restrict `b` to `β : L × B → C`. Its two kernels have the same index (duality), the right
  -- kernel is the annihilator, and the left kernel is `b.ker ⊓ L` seen inside `L`.
  let β : L →+ B →+ C := b.comp L.subtype
  have h_index : β.flip.ker.index = b.ker.relIndex L :=
    dvd_antisymm (index_ker_flip_dvd e β) (index_ker_flip_dvd e β.flip)
  have h_left : Nat.card ↥(b.ker ⊓ L) * b.ker.relIndex L = Nat.card L := by
    simpa only [bot_inf_eq, relIndex_bot_left] using relIndex_inf_mul_relIndex ⊥ b.ker L
  rw [show pairingAnnihilator b L = β.flip.ker from β.flip.ker.copy_eq _ _, ← h_left,
    ← β.flip.ker.card_mul_index, h_index]
  ring

/-! ### Hom modules and cup products -/

end New

/-! ## Galois descent from a subgroup of finite index -/

/-!
## Hilbert 90, Kummer cocycles and their cup products

`Ωˣ` is written additively (`New.DiscreteUnits`), so `n • a` is `a ^ n` and `g a - a` is `g a / a`;
`New.unitsModule Γ` is `Ωˣ` as a discrete `Γ`-module, with the action `New.unitsRep`. `New.Z1` of a
trivial module consists of the continuous homomorphisms.
-/

/-!
## Symbols of cyclic extensions and norms

Let `χ : Γ → ℚ/ℤ` be a continuous character with kernel `U`. The proofs use Hilbert's Theorem 90
(`New.hilbert90_unitsRep`) for `U` and Shapiro's lemma.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.CartanMap
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instCountableSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instCountable_solutions _root_.GRHReadable.New.instDecidableEqInfinitePlace_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHReadable.New.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNeENNRealOfNatTop_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHReadable.New.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSMul₂SubtypeMemSubgroup_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeZeroMeasureQuotMeasure _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeMem_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instStarRingRingOfIntegers_solutions _root_.GRHReadable.New.instStarRing𝔸f _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isIntegral_rat _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.locallyCompactSpace_of_isClosed _root_.GRHReadable.New.mulActionSubgroupSelf _root_.GRHReadable.New.smulSubgroupSelf _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny _root_.GRHReadable.Subgroup.FixesLeft
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Higman's criterion, dévissage and multiplicative functions on finite modules (Cartan map)

Tools that reduce a statement about finite `l`-power-torsion discrete `G`-modules to simple cases;
they serve the inequality of local duality (`Lib.ClassField.LocalDuality.DualityInequality`) and the
cocycle counts of `Lib.ClassField.GreenbergWiles.CocycleCounts`.

* `New.DiscreteModule.IsHigmanProjective`: Higman's criterion, some additive `τ` has `∑ g τ g⁻¹ = 1`
  over `G ⧸ Q`.
* `New.DiscreteModule.FiniteKilledFixedInj`: the module is finite, killed by `n` and fixed by `Q`,
  and `ρ z - m` is injective on it.
* `New.DiscreteModule.diagonalPermModule`: the functions `Y → A` with the diagonal action of `G`.
* `New.DiscreteModule.devissage_induction`: dévissage to modules killed by `l` and fixed by a normal
  subgroup `P`.
* `New.DiscreteModule.exists_open_sylow`: an open `P ≥ U` of index prime to `l` whose elements have
  an `l`-power power in `U`.
* `New.DiscreteModule.IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective`: on the finite
  modules killed by `l` and fixed by `U` with `ρ z - 1` injective, `z` central modulo `U`, a
  function with values in `ℚ≥0` that is multiplicative in short exact sequences is `1` as soon as it
  is `1` on the modules with Higman's property.

Notions from other files:
* `New.DiscreteModule R G`: an `R`-module with the discrete topology and a continuous `R`-linear
  action `ρ` of the topological group `G`.

## Relation to the literature

Known result: The Cartan map has finite cokernel. It is stated for multiplicative functions with
nonnegative rational values on finite modules killed by a prime on which one element, central modulo
the level, fixes no nonzero vector, with projectivity read as Higman's property. It is proved using
functions on two parallel affine hyperplanes instead of Brauer characters or Artin induction.
Source: J.-P. Serre, Linear Representations of Finite Groups (1977), Thm 35; for the route by
induction from cyclic subgroups in the local Euler characteristic formula, Milne, Arithmetic Duality
Theorems, I 2.10-2.12.
-/

namespace New.DiscreteModule

open _root_.MulAction _root_.Equiv _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Equiv.Finset _root_.GRHReadable.Finite _root_.Finite _root_.Submonoid _root_.GRHReadable.Function _root_.Function _root_.commutatorElement _root_.GRHReadable.Subgroup _root_.Subgroup _root_.Module.End _root_.Fintype

attribute [local instance low] Fintype.ofFinite

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]

/-! ### Finite modules, Higman's criterion and function modules -/

/-! ### Dévissage and Sylow subgroups -/

/-! ### Function modules and multiplicative functions -/

/-- Let `l` be prime, `U` open normal in the compact group `G`, and suppose every commutator
`⁅z, g⁆` lies in `U`. Then `G ⧸ U` has a normal subgroup of order prime to `l` that contains the
image of some power `z ^ l ^ j`. -/
lemma exists_normal_pow_mem_not_dvd_card (l : ℕ) [hl : Fact l.Prime] (U : OpenNormalSubgroup G)
    {z : G} [IsTopologicalGroup G] [CompactSpace G] (hz_central : ∀ g : G, ⁅z, g⁆ ∈ U) :
    ∃ (S : Subgroup (G ⧸ (U : Subgroup G))) (j : ℕ),
      S.Normal ∧ (z : G ⧸ (U : Subgroup G)) ^ l ^ j ∈ S ∧ ¬l ∣ Nat.card S := by
  -- The image of `z` in `G ⧸ U` has order `l ^ j * n` with `n` prime to `l`. Its power `z ^ l ^ j`
  -- generates a central subgroup `S` of order `n`.
  obtain ⟨j, n, hn, h_order⟩ :
      ∃ j n : ℕ, ¬l ∣ n ∧ orderOf (z : G ⧸ (U : Subgroup G)) = l ^ j * n :=
    WfDvdMonoid.max_power_factor (orderOf_pos _).ne' hl.out
  let S : Subgroup (G ⧸ (U : Subgroup G)) := zpowers (z ^ l ^ j)
  have hS_card : Nat.card S = n := by
    simp [S, Fintype.card_zpowers, orderOf_pow, h_order, hl.out.pos]
  have central (g : G) : Commute (z : G ⧸ (U : Subgroup G)) g :=
    commutatorElement_eq_one_iff_commute.1 ((eq_one_iff _).2 (hz_central g))
  refine ⟨S, j, ⟨?_⟩, mem_zpowers _, by rwa [hS_card]⟩
  rintro _ ⟨i, rfl⟩ ⟨g⟩
  exact ⟨i, eq_mul_inv_of_mul_eq (((central g).pow_left _).zpow_left i)⟩

/-- Let `l` be prime and let `A` be finite, killed by `l` and fixed by `U`, with `ρ z - 1`
injective. If `S` contains the image of a power `z ^ l ^ j`, the functions `Y → A` on a finite
`(G ⧸ U) ⧸ S`-set `Y`, with the diagonal action of `G`, have the same properties. -/
lemma FiniteKilledFixedInj.diagonalPermModule [IsTopologicalGroup G] {l : ℕ} [hl : Fact l.Prime]
    {U : OpenNormalSubgroup G} {z : G} {A : DiscreteModule R G}
    (hA : A.FiniteKilledFixedInj l U z 1) {S : Subgroup (G ⧸ (U : Subgroup G))} [S.Normal] {j : ℕ}
    (hz_mem : (z : G ⧸ (U : Subgroup G)) ^ l ^ j ∈ S) (Y : Type) [Finite Y]
    [MulAction ((G ⧸ (U : Subgroup G)) ⧸ S) Y] :
    (A.diagonalPermModule U S Y).FiniteKilledFixedInj l U z 1 := by
  obtain ⟨h_fin, h_killed, h_triv, h_inj⟩ := hA
  let B : DiscreteModule R G := A.diagonalPermModule U S Y
  refine ⟨Pi.finite, fun f ↦ funext fun y ↦ h_killed (f y), fun g hg f ↦ funext fun y ↦ ?_,
    (injective_iff_map_eq_zero _).2 fun f hf ↦ funext fun y ↦ ?_⟩
  · simpa [(eq_one_iff g).2 hg] using h_triv g hg (f y)
  · -- A function fixed by `z` is fixed by `z ^ l ^ j`, which acts trivially on `Y`.
    have hf_fixed : B.ρ z f = f := by simpa [B, sub_eq_zero] using hf
    have h_fixed : B.ρ (z ^ l ^ j) f = f := by simp [Module.End.pow_apply, iterate_fixed hf_fixed]
    have h_value : (A.ρ z ^ l ^ j) (f y) = f y := by
      simpa [B, (eq_one_iff _).2 hz_mem, compHom_smul_def] using congrFun h_fixed y
    -- As `l` kills `A`, `z ^ l ^ j - 1` acts as `(z - 1) ^ l ^ j`, which is injective.
    have frobenius (x : A) : (A.ρ z ^ l ^ j) x = ((A.ρ z - 1) ^ l ^ j) x + x := by
      simpa [h_killed] using LinearMap.congr_fun
        ((Commute.one_right (A.ρ z - 1)).add_pow_prime_pow_eq hl.out j) x
    exact iterate_injective h_inj (l ^ j) (a₂ := 0) (by simpa [frobenius] using h_value)

open scoped _root_.Classical in
/-- Let the prime `l` kill `A` and not divide the order of `S`. The functions `Y → A` on a finite
`(G ⧸ U) ⧸ S`-set `Y`, with the diagonal action of `G`, satisfy Higman's criterion relative to `U`
if some `a : Y → ZMod l` has `∑ g, a (g⁻¹ • y) = 1` for every `y`, the sum running over
`(G ⧸ U) ⧸ S`. -/
lemma isHigmanProjective_diagonalPermModule [IsTopologicalGroup G] [CompactSpace G] {l : ℕ}
    [Fact l.Prime] {U : OpenNormalSubgroup G} {A : DiscreteModule R G}
    (h_killed : ∀ x : A, l • x = 0) {S : Subgroup (G ⧸ (U : Subgroup G))} [S.Normal]
    (hS_card : ¬l ∣ Nat.card S) {Y : Type} [Finite Y] [MulAction ((G ⧸ (U : Subgroup G)) ⧸ S) Y]
    (a : Y → ZMod l) (h_sum : ∀ y : Y, ∑ g : (G ⧸ (U : Subgroup G)) ⧸ S, a (g⁻¹ • y) = 1) :
    (A.diagonalPermModule U S Y).IsHigmanProjective U := by
  -- Higman's map multiplies the value at `y` by `a y / #S`. In the sum of its conjugates over
  -- `G ⧸ U` each coset of `S` occurs `#S` times, so the sum is the trace of `a`, which is `1`.
  let : Module (ZMod l) A := AddCommGroup.zmodModule h_killed
  let : MulAction (G ⧸ (U : Subgroup G)) Y := compHom Y (mk' S)
  refine ⟨.pi fun y ↦ (a y / Nat.card S) • Pi.evalAddMonoidHom (fun _ ↦ A) y,
    fun f ↦ funext fun y ↦ ?_⟩
  have h_trace : ∑ g : G ⧸ (U : Subgroup G), a (g⁻¹ • y) = Nat.card S :=
    calc _ = ∑ p : ((G ⧸ (U : Subgroup G)) ⧸ S) × S, a (p.1⁻¹ • y) :=
          S.groupEquivQuotientProdSubgroup.sum_comp fun p ↦ a (p.1⁻¹ • y)
      _ = Nat.card S := by simp [sum_prod_type_right, h_sum y]
  have h_card_ne : (Nat.card S : ZMod l) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  simp [-Nat.card_eq_fintype_card, ZMod.map_smul, ← sum_smul, ← sum_div, h_trace, h_card_ne]

variable (R) in
open scoped _root_.Classical in
/-- Let `l` be prime, `U` open normal in the compact group `G`, and suppose every commutator
`⁅z, g⁆` lies in `U`. Then there is a normal subgroup `S` of `G ⧸ U` with the following property.
Let `A` be finite, killed by `l` and fixed by `U`, with `ρ z - 1` injective, and let `Y` be a finite
`(G ⧸ U) ⧸ S`-set. Then the module of functions `Y → A` with the diagonal action of `G` has the
same properties. It satisfies Higman's criterion relative to `U` if some `a : Y → ZMod l` has
`∑ g, a (g⁻¹ • y) = 1` for every `y`, the sum running over `(G ⧸ U) ⧸ S`. -/
lemma exists_diagonalPermModule_isHigmanProjective (l : ℕ) [Fact l.Prime] (U : OpenNormalSubgroup G)
    {z : G} [IsTopologicalGroup G] [CompactSpace G] (hz_central : ∀ g : G, ⁅z, g⁆ ∈ U) :
    ∃ (S : Subgroup (G ⧸ (U : Subgroup G))) (_hS : S.Normal),
      ∀ {A : DiscreteModule R G}, A.FiniteKilledFixedInj l U z 1 →
      ∀ (Y : Type) [Finite Y] [MulAction ((G ⧸ (U : Subgroup G)) ⧸ S) Y],
        (A.diagonalPermModule U S Y).FiniteKilledFixedInj l U z 1 ∧
        ∀ a : Y → ZMod l, (∀ y : Y, ∑ g : (G ⧸ (U : Subgroup G)) ⧸ S, a (g⁻¹ • y) = 1) →
          (A.diagonalPermModule U S Y).IsHigmanProjective U := by
  obtain ⟨S, j, hS, hz_mem, hS_card⟩ := exists_normal_pow_mem_not_dvd_card l U hz_central
  exact ⟨S, hS, fun hA Y _ _ ↦ ⟨hA.diagonalPermModule hz_mem Y,
    isHigmanProjective_diagonalPermModule hA.nsmul_eq_zero hS_card⟩⟩

/-- Let `Δ` be a finite group and `f` a function of finite `Δ`-sets with values in `ℚ≥0` that is `1`
on empty sets and has `f Y = f (Y ∖ Δ y) * f (Δ ⧸ Stab y)` for `y` in `Y`. If `X` has a fixed point
`x` and `f (X × Δ ⧸ K) = 1` for all subgroups `K`, then `f (Δ ⧸ K) = 1` for all `K`. -/
lemma eq_one_of_prod_quotient.{u, v} (Δ : Type (max u v)) {X : Type u} [Group Δ] [Finite Δ]
    [Finite X] [MulAction Δ X] (f : ∀ (Y : Type (max u v)) [Finite Y] [MulAction Δ Y], ℚ≥0)
    (x : MulAction.fixedPoints Δ X)
    (h_empty : ∀ (Y : Type (max u v)) [Finite Y] [MulAction Δ Y], IsEmpty Y → f Y = 1)
    (h_orbit : ∀ (Y : Type (max u v)) [Finite Y] [MulAction Δ Y] (y : Y),
      f Y = f (orbitCompl Δ y) * f (Δ ⧸ stabilizer Δ y))
    (h_prod : ∀ K : Subgroup Δ, f (X × Δ ⧸ K) = 1) :
    ∀ K : Subgroup Δ, f (Δ ⧸ K) = 1 := by
  -- Induction on `K`: assume the claim for all smaller subgroups.
  refine wellFounded_lt.fix fun K ih ↦ ?_
  -- A set over `Δ ⧸ K` has orbits `Δ ⧸ K'` with `K' ≤ K`, so `f` of it is a power of `f (Δ ⧸ K)`.
  have mem_powers : ∀ (Y : Type (max u v)) [Finite Y] [MulAction Δ Y],
      (Y →[Δ] Δ ⧸ K) → f Y ∈ Submonoid.powers (f (Δ ⧸ K)) := by
    refine (measure Nat.card).wf.fix fun Y ihY _ _ p ↦ ?_
    obtain hY | ⟨⟨y₀⟩⟩ := isEmpty_or_nonempty Y
    · simp [h_empty Y hY]
    -- move `y₀` to a point `y` over the base point, whose stabilizer lies in `K`
    obtain ⟨y, hy⟩ : ∃ y : Y, p y = ⟦1⟧ :=
      (exists_smul_eq Δ (p y₀) ⟦1⟧).elim fun g hg ↦ ⟨g • y₀, (map_smul p g y₀).trans hg⟩
    have stab_le : stabilizer Δ y ≤ K := fun a ha ↦ by
      simpa [hy, QuotientGroup.eq, mem_stabilizer_iff.1 ha] using (map_smul p a y).symm
    rw [h_orbit Y y]
    refine mul_mem (ihY _ (card_subtype_lt (x := y) fun h_compl ↦ h_compl (mem_orbit_self y))
      ⟨fun y' ↦ p y', by simp⟩) ?_
    obtain h_eq | h_lt := stab_le.eq_or_lt
    · rw [h_eq]
      exact Submonoid.mem_powers _
    · simp [ih _ h_lt]
  -- The orbit of `y = (x, 1)` in `X × Δ ⧸ K` is a copy of `Δ ⧸ K`, and its complement lies over
  -- `Δ ⧸ K`. So `1 = f (Δ ⧸ K) ^ (n + 1)` for some `n`.
  let y : X × Δ ⧸ K := (x, ⟦1⟧)
  have h_stab : stabilizer Δ y = K :=
    SetLike.ext fun g ↦ by simp [y, QuotientGroup.eq, x.property g]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, f (Δ ⧸ K) ^ n = f (orbitCompl Δ y) :=
    mem_powers _ ⟨fun y' ↦ y'.val.2, by simp⟩
  have h_pow : f (Δ ⧸ K) ^ (n + 1) = 1 := by
    rw [pow_succ, hn, ← h_prod K, h_orbit (X × Δ ⧸ K) y, h_stab]
  exact (pow_eq_one_iff_of_nonneg zero_le n.succ_ne_zero).1 h_pow

/-- Let `A` be a discrete `G`-module, let `Δ` be a finite group acting on a finite set `Y`, and let
the discrete group `Γ` act through `q : Γ →* Δ`. For a `Γ`-set `X`, `A.permModule X` is the
`G × Γ`-module of functions `f : X → A` with `((g, γ) f) x = g (f (γ⁻¹ x))`. There is a short exact
sequence of these modules from the functions on the complement `C` of the orbit of `y`, to those on
`Y`, to those on the orbit `Δ ⧸ Stab y`. -/
lemma exists_isShortExact_permModule (A : DiscreteModule R G) {Γ Δ Y : Type} [Group Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [Group Δ] [Finite Δ] [Finite Y] [MulAction Δ Y]
    (q : Γ →* Δ) (y : Y) :
    let C : SubMulAction Δ Y := orbitCompl Δ y
    let : MulAction Γ C := compHom C q
    let : MulAction Γ Y := compHom Y q
    let : MulAction Γ (Δ ⧸ stabilizer Δ y) := compHom (Δ ⧸ stabilizer Δ y) q
    ∃ (ι : (A.permModule (Δ := Γ) C).Hom (A.permModule Y))
      (π : (A.permModule (Δ := Γ) Y).Hom (A.permModule (Δ ⧸ stabilizer Δ y))),
      IsShortExact ι π := by
  classical
  intro C _ _ _
  -- `Y` is the disjoint union of the orbit `Δ ⧸ Stab y` and `C`, so functions on `Y` split as
  -- pairs; `ι` is extension by zero and `π` is restriction to the orbit
  let e : (Δ ⧸ stabilizer Δ y) ⊕ C ≃ Y :=
    ((orbitEquivQuotientStabilizer Δ y).symm.sumCongr (.refl C)).trans
      (sumCompl fun x : Y ↦ x ∈ orbit Δ y)
  let E : (Y → A) ≃ₗ[R] (Δ ⧸ stabilizer Δ y → A) × (C → A) :=
    LinearEquiv.funCongrLeft R A e ≪≫ₗ .sumArrowLequivProdArrow _ _ R A
  let ι : (C → A) →ₗ[R] (Y → A) := E.symm ∘ₗ .inr R (Δ ⧸ stabilizer Δ y → A) (C → A)
  let π : (Y → A) →ₗ[R] (Δ ⧸ stabilizer Δ y → A) := .fst R (Δ ⧸ stabilizer Δ y → A) (C → A) ∘ₗ E
  have h_exact : Exact ι π := (E.conj_symm_exact_iff_exact _ _).2 .inr_fst
  have π_apply (v : Y → A) (d : Δ) : π v (d : Δ ⧸ stabilizer Δ y) = v (d • y) := rfl
  have ι_orbit (w : C → A) (d : Δ) : ι w (d • y) = 0 := by
    simp [← π_apply (ι w), h_exact.apply_apply_eq_zero]
  have ι_compl (w : C → A) (c : C) : ι w c = w c := show ι w (e (.inr c)) = w c by simp [ι, E]
  refine ⟨⟨ι, fun g ↦ LinearMap.ext fun w ↦ funext fun x ↦ ?_⟩,
    ⟨π, fun g ↦ LinearMap.ext fun v ↦ funext fun δ ↦ δ.inductionOn fun d ↦ ?_⟩,
    E.symm.injective.comp LinearMap.inr_injective, h_exact, Prod.fst_surjective.comp E.surjective⟩
  · -- `ι` is equivariant: check at a point `x` in the orbit of `y` or outside
    by_cases hx : x ∈ orbit Δ y
    · obtain ⟨d, rfl⟩ := hx
      simp [compHom_smul_def, smul_smul, ι_orbit]
    · lift x to C using hx
      simpa [compHom_smul_def, ι_compl] using congrArg (A.ρ g.1) (ι_compl w ((q g.2)⁻¹ • x)).symm
  · -- `π` is equivariant: check at the coset of `d`
    simp [π_apply, compHom_smul_def, mul_smul]

/-- A permutation of an abelian group killed by `n` that preserves differences is a translation, so
its `n`-th power is trivial. -/
lemma perm_pow_eq_one_of_map_sub {V : Type*} [AddCommGroup V] {n : ℕ}
    (h_killed : ∀ x : V, n • x = 0) {σ : Perm V} (hσ : ∀ x y : V, σ x - σ y = x - y) :
    σ ^ n = 1 := by
  have h_transl : σ = .addLeft (σ 0) :=
    Equiv.ext fun x ↦ by simpa [sub_eq_iff_eq_add'] using hσ x 0
  rw [h_transl]
  simp [h_killed]

/-- The value at `d` of the image of `x` under `g`, for the action on the hyperplane through `e`. -/
lemma hyperplaneAction_toPerm_apply {Δ M : Type} [Group Δ] [Fintype Δ] [AddCommGroup M] (e : Δ → M)
    (g : Δ) (x : (sumValuesHom Δ M).ker) (d : Δ) :
    ((hyperplaneAction e).toPerm g x).val d = -e d + (e (g⁻¹ * d) + x.val (g⁻¹ * d)) :=
  rfl

/-- The action on the hyperplane through `e` is affine, and its linear part is the action on the
hyperplane through `0`. -/
lemma hyperplaneAction_toPerm_sub {Δ M : Type} [Group Δ] [Fintype Δ] [AddCommGroup M] (e : Δ → M)
    (g : Δ) (x y : (sumValuesHom Δ M).ker) :
    (hyperplaneAction e).toPerm g x - (hyperplaneAction e).toPerm g y =
      (hyperplaneAction 0).toPerm g (x - y) := by
  ext d
  simp only [AddSubgroupClass.coe_sub, Pi.sub_apply, hyperplaneAction_toPerm_apply, Pi.zero_apply]
  abel

/-- On the hyperplane through `e`, where `y` stands for `e + y`, the sum over `Δ` of the translates
of evaluation at `1` is constant, equal to the sum of the values of `e`. -/
lemma sum_hyperplaneAction_toPerm_apply_one {Δ M : Type} [Group Δ] [Fintype Δ] [AddCommGroup M]
    (e : Δ → M) (y : (sumValuesHom Δ M).ker) :
    ∑ g : Δ, (e 1 + ((hyperplaneAction e).toPerm g⁻¹ y).val 1) = ∑ g : Δ, e g := by
  simp only [hyperplaneAction_toPerm_apply]
  simp [sum_add_distrib, show ∑ g : Δ, y.val g = 0 from y.property]

section Multiplicative
variable {l : ℕ} {U : OpenNormalSubgroup G} {z : G} [IsTopologicalGroup G] [CompactSpace G]
  {φ : ∀ A : DiscreteModule R G, A.FiniteKilledFixedInj l U z 1 → ℚ≥0}

/-- Let `φ` be a function of the modules that are finite, killed by `l` and fixed by `U`, with
`ρ z - 1` injective. If `φ` is multiplicative in short exact sequences and `1` on the modules with
Higman's property relative to `U`, then it takes the same value on isomorphic modules. -/
lemma apply_eq_of_equiv (h_mul : IsMultiplicative φ)
    (h_higman : ∀ {B : DiscreteModule R G} (hB : B.FiniteKilledFixedInj l U z 1),
      B.IsHigmanProjective U → φ B hB = 1)
    {A B : DiscreteModule R G} {hA : A.FiniteKilledFixedInj l U z 1}
    {hB : B.FiniteKilledFixedInj l U z 1} (u : A.ρ.Equiv B.ρ) : φ A hA = φ B hB := by
  -- `0 → Z → A → B → 0` is short exact for the zero module `Z`, which has Higman's property
  let Z : DiscreteModule R G := of (V := Unit) 1
  have h_exact : IsShortExact (0 : Z.Hom A) u.toIntertwiningMap :=
    ⟨injective_of_subsingleton _, fun a ↦ by simp, u.surjective⟩
  rw [h_mul h_exact hA, h_higman (hA.left_of_isShortExact h_exact) ⟨0, fun _ ↦ rfl⟩, one_mul]

/-- Let `φ` be a function of the modules that are finite, killed by the prime `l` and fixed by `U`,
with `ρ z - 1` injective, that is multiplicative in short exact sequences and `1` on the modules
with Higman's property relative to `U`. If `s t : G → H` agree modulo a normal subgroup `P` killed
by `l`, then the restrictions of an `H`-module along `s` and `t` have the same `φ`. -/
lemma apply_restrictAlong_eq_of_inv_mul_mem [Fact l.Prime] (h_mul : IsMultiplicative φ)
    (h_higman : ∀ {B : DiscreteModule R G} (hB : B.FiniteKilledFixedInj l U z 1),
      B.IsHigmanProjective U → φ B hB = 1)
    {H : Type} [Group H] [TopologicalSpace H] (P : Subgroup H) [P.Normal]
    (hP_pow : ∀ g ∈ P, g ^ l = 1) {s t : G →ₜ* H} (h_st : ∀ g : G, (t g)⁻¹ * s g ∈ P)
    (B : DiscreteModule R H) (hs : (B.restrictAlong s).FiniteKilledFixedInj l U z 1)
    (ht : (B.restrictAlong t).FiniteKilledFixedInj l U z 1) :
    φ (B.restrictAlong s) hs = φ (B.restrictAlong t) ht := by
  -- By dévissage we may assume that `P` acts trivially. With `Q = ⊥`, `z = 1` and `m = 0` only
  -- "finite and killed by `l`" is asked of `B`.
  have hB : B.FiniteKilledFixedInj l ⊥ 1 0 :=
    ⟨hs.finite, hs.nsmul_eq_zero, by simp [TrivialOn], fun x y ↦ by simp⟩
  revert hs ht
  refine devissage_induction (pow_one l) P ⊥ (fun g hg ↦ ⟨1, by simpa using hP_pow g hg⟩)
    ?_ ?_ B hB
  · intro B _ hB_fixed hs ht
    have h_action (g : G) : B.ρ (s g) = B.ρ (t g) :=
      B.ρ.eq_iff.2 (LinearMap.ext (hB_fixed.trivialOn _ (h_st g)))
    exact apply_eq_of_equiv h_mul h_higman (.mk 1 h_action)
  · intro A B C ι π h_exact _ ihA ihC hs ht
    rw [h_mul (h_exact.restrictAlong s) hs, h_mul (h_exact.restrictAlong t) ht, ihA, ihC]

/-- Let `φ` be a function of the modules that are finite, killed by the prime `l` and fixed by `U`,
with `ρ z - 1` injective, that is multiplicative in short exact sequences and `1` on the modules
with Higman's property relative to `U`. Let `V` be a finite abelian group killed by `l` with two
actions `α`, `β` of `(G ⧸ U) ⧸ S`, where `α` is additive and `β` is affine with linear part `α`.
Then for a `G`-module `B` the functions `V → B` with the diagonal action of `G`
(`diagonalPermModule`) have the same `φ` for `α` and for `β`. -/
lemma apply_diagonalPermModule_eq_of_affine [Fact l.Prime] (h_mul : IsMultiplicative φ)
    (h_higman : ∀ {B : DiscreteModule R G} (hB : B.FiniteKilledFixedInj l U z 1),
      B.IsHigmanProjective U → φ B hB = 1)
    {S : Subgroup (G ⧸ (U : Subgroup G))} [S.Normal] {V : Type} [AddCommGroup V] [Finite V]
    (hV_killed : ∀ x : V, l • x = 0) {α β : MulAction ((G ⧸ (U : Subgroup G)) ⧸ S) V}
    (hα_sub : ∀ (δ : (G ⧸ (U : Subgroup G)) ⧸ S) (x y : V),
      α.toPerm δ x - α.toPerm δ y = α.toPerm δ (x - y))
    (hβ_sub : ∀ (δ : (G ⧸ (U : Subgroup G)) ⧸ S) (x y : V),
      β.toPerm δ x - β.toPerm δ y = α.toPerm δ (x - y))
    (B : DiscreteModule R G)
    (hα : (letI := α; B.diagonalPermModule U S V).FiniteKilledFixedInj l U z 1)
    (hβ : (letI := β; B.diagonalPermModule U S V).FiniteKilledFixedInj l U z 1) :
    φ (letI := α; B.diagonalPermModule U S V) hα =
      φ (letI := β; B.diagonalPermModule U S V) hβ := by
  let : TopologicalSpace (Perm V) := ⊥
  have : DiscreteTopology (Perm V) := ⟨rfl⟩
  -- the quotient map, and the permutations of `V` by which `G` acts
  let q : G →* (G ⧸ (U : Subgroup G)) ⧸ S := (mk' S).comp (mk' (U : Subgroup G))
  let a : G →* Perm V := (α.toPermHom _ V).comp q
  let b : G →* Perm V := (β.toPermHom _ V).comp q
  have h_cont (c : (G ⧸ (U : Subgroup G)) ⧸ S →* Perm V) : Continuous (c.comp q) :=
    (continuous_of_discreteTopology (f := c.comp (mk' S))).comp continuous_mk
  -- `H` consists of the pairs `(g, σ)`, `σ` an affine map of `V` with linear part `a g`
  let H : Subgroup (G × Perm V) :=
    { carrier := {p | ∀ x y : V, p.2 x - p.2 y = a p.1 (x - y)}
      mul_mem' := fun hp hq x y ↦ by simp [hp _, hq _]
      one_mem' := by simp
      inv_mem' := fun hp x y ↦ by simp [eq_symm_apply, ← hp _] }
  -- `a` and `b` give sections of the projection `H → G`
  let s : G →ₜ* H := ⟨((MonoidHom.id G).prod a).codRestrict H fun g ↦ hα_sub (q g),
    (continuous_id.prodMk (h_cont _)).subtype_mk _⟩
  let t : G →ₜ* H := ⟨((MonoidHom.id G).prod b).codRestrict H fun g ↦ hβ_sub (q g),
    (continuous_id.prodMk (h_cont _)).subtype_mk _⟩
  -- they differ by the translations `(1, σ)`, which form a normal subgroup killed by `l`
  let P : Subgroup H := ((MonoidHom.fst G (Perm V)).domRestrict H).ker
  have hP_pow : ∀ g ∈ P, g ^ l = 1 := by
    rintro ⟨⟨g, σ⟩, h_affine⟩ (rfl : g = 1)
    simpa [Subtype.ext_iff] using
      perm_pow_eq_one_of_map_sub hV_killed fun x y ↦ by simpa using h_affine x y
  have h_st (g : G) : (t g)⁻¹ * s g ∈ P := inv_mul_cancel g
  -- by definition the two modules are the restrictions, along `s` and `t`, of the `H`-module of
  -- functions `V → B`
  exact apply_restrictAlong_eq_of_inv_mul_mem h_mul h_higman P hP_pow h_st
    ((B.permModule (Δ := Perm V) V).restrictTo H) hα hβ

end Multiplicative

variable (R) in
/-- Let `l` be prime, `G` a compact topological group and `U` open normal, and let every commutator
`⁅z, g⁆` lie in `U`. Consider the discrete `G`-modules over `R` that are finite, killed by `l` and
fixed by `U`, with `ρ z - 1` injective, and let `φ`, with values in `ℚ≥0`, satisfy `φ B = φ A * φ D`
for every short exact `A → B → D` with `B` of this kind. If `φ B = 1` for every such `B` satisfying
Higman's criterion relative to `U`, that is some additive `τ : B → B` has `∑ g τ g⁻¹ = 1` summed
over representatives `g` of the cosets in `G ⧸ U`, then `φ A = 1` for every such `A`. This is a form
of the known result that the Cartan map has finite cokernel (Serre, Linear Representations of Finite
Groups, §16.1, Theorem 35). -/
lemma IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective (l : ℕ) [Fact l.Prime]
    (U : OpenNormalSubgroup G) {z : G} {A : DiscreteModule R G}
    (φ : ∀ A : DiscreteModule R G, A.FiniteKilledFixedInj l U z 1 → ℚ≥0)
    [IsTopologicalGroup G] [CompactSpace G] (hz_central : ∀ g : G, ⁅z, g⁆ ∈ U)
    (h_mul : IsMultiplicative φ) (hA : A.FiniteKilledFixedInj l U z 1)
    (h_higman : ∀ {B : DiscreteModule R G} (hB : B.FiniteKilledFixedInj l U z 1),
      B.IsHigmanProjective U → φ B hB = 1) :
    φ A hA = 1 := by
  classical
  -- Let `Δ = (G/U)/S` with `S` from `exists_normal_pow_mem_not_dvd_card`, and `f Y` be `φ` of the
  -- `A`-valued functions on the `Δ`-set `Y`. We apply `eq_one_of_prod_quotient` to the hyperplane
  -- `V` of functions `Δ → ZMod l` of sum zero. Functions on `V × Δ ⧸ K` have the same `φ` as
  -- functions on the product of `Δ ⧸ K` with the hyperplane of sum `1`, which have Higman's
  -- property.
  obtain ⟨S, j, hS, hz_mem, hS_card⟩ := exists_normal_pow_mem_not_dvd_card l U hz_central
  let Δ : Type := (G ⧸ (U : Subgroup G)) ⧸ S
  let V : AddSubgroup (Δ → ZMod l) := (sumValuesHom Δ (ZMod l)).ker
  let : MulAction Δ V := hyperplaneAction 0
  let f (Y : Type) [Finite Y] [MulAction Δ Y] : ℚ≥0 :=
    φ (A.diagonalPermModule U S Y) (hA.diagonalPermModule hz_mem Y)
  have h_empty (Y : Type) [Finite Y] [MulAction Δ Y] (hY : IsEmpty Y) : f Y = 1 :=
    h_higman _ ⟨0, by simp [funext_iff]⟩
  have h_orbit (Y : Type) [Finite Y] [MulAction Δ Y] (y : Y) :
      f Y = f (orbitCompl Δ y) * f (Δ ⧸ stabilizer Δ y) := by
    obtain ⟨ι, π, h_exact⟩ := A.exists_isShortExact_permModule (mk' S) y
    exact h_mul (h_exact.restrictAlong _) (hA.diagonalPermModule hz_mem Y)
  have h_prod (K : Subgroup Δ) : f (V × Δ ⧸ K) = 1 := by
    -- `C e`: the functions `V → Δ ⧸ K → A`, where `V` is read as the hyperplane through `e`
    let B : DiscreteModule R G := A.diagonalPermModule U S (Δ ⧸ K)
    have hB : B.FiniteKilledFixedInj l U z 1 := hA.diagonalPermModule hz_mem (Δ ⧸ K)
    let C (e : Δ → ZMod l) : DiscreteModule R G :=
      letI : MulAction Δ V := hyperplaneAction e; B.diagonalPermModule U S V
    have hC (e : Δ → ZMod l) : (C e).FiniteKilledFixedInj l U z 1 :=
      letI : MulAction Δ V := hyperplaneAction e; hB.diagonalPermModule hz_mem V
    let e₁ : Δ → ZMod l := Pi.single 1 1
    have hC_higman : (C e₁).IsHigmanProjective U :=
      letI : MulAction Δ V := hyperplaneAction e₁
      isHigmanProjective_diagonalPermModule hB.nsmul_eq_zero hS_card (fun y : V ↦ e₁ 1 + y.val 1)
        fun y ↦ (sum_hyperplaneAction_toPerm_apply_one e₁ y).trans (by simp [e₁])
    have hV_killed (x : V) : l • x = 0 := by simp [Subtype.ext_iff, funext_iff, ZMod.natCast_self]
    -- curry, then pass from the hyperplane through `0` to the one through `e₁`
    calc f (V × Δ ⧸ K) = φ (C 0) (hC 0) :=
        apply_eq_of_equiv h_mul h_higman (.mk (.curry R A V (Δ ⧸ K)) fun _ ↦ rfl)
      _ = φ (C e₁) (hC e₁) :=
        apply_diagonalPermModule_eq_of_affine h_mul h_higman hV_killed
          (hyperplaneAction_toPerm_sub 0) (hyperplaneAction_toPerm_sub e₁) B (hC 0) (hC e₁)
      _ = 1 := h_higman (hC e₁) hC_higman
  -- `A` is the module of functions on the point `Δ ⧸ ⊤`
  have h_point : φ A hA = f (Δ ⧸ (⊤ : Subgroup Δ)) := by
    have : Subsingleton (Δ ⧸ (⊤ : Subgroup Δ)) := subsingleton_quotient_top
    have : Unique (Δ ⧸ (⊤ : Subgroup Δ)) := uniqueOfSubsingleton ⟦1⟧
    exact apply_eq_of_equiv h_mul h_higman (.mk (LinearEquiv.funUnique _ R A).symm fun _ ↦ rfl)
  have h_zero : (0 : V) ∈ MulAction.fixedPoints Δ V := fun g ↦
    Subtype.ext <| funext fun d ↦ (hyperplaneAction_toPerm_apply 0 g 0 d).trans (by simp)
  exact h_point.trans (eq_one_of_prod_quotient Δ f ⟨0, h_zero⟩ h_empty h_orbit h_prod ⊤)

end New.DiscreteModule
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Places.TameInertia
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instBorelSpaceUnits_solutions _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUOfNatMatrix _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsInt _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeGfMemSubgroupOfIsLevel _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableSpaceMatrix_solutions _root_.GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNontrivial𝔸f _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instPolishSpaceMatrixOfCountable_solutions _root_.GRHReadable.New.instPolishSpaceUnits_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isAddHaarMeasure_pi _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mem_span_singleton_iff_exists_mul _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Tame inertia, Frobenius on roots of unity over ℚ_p, the cyclotomic character, Weil pairs

This file studies how inertia and Frobenius elements act on roots of unity and on roots of a
uniformiser over a henselian local field, and in particular over `ℚ_p`. Over `ℚ_ℓ`, with `G_ℓ`
(`New.Gp ℓ`) its absolute Galois group, a Frobenius for `q` raises roots of unity of order prime to
`ℓ` to the `q`-th power, and inertia fixes them. For Weil pairs, degrees add under products and are
determined by the Galois element.

## Main definitions and results

* `New.Cohomology.exists_inertia_smul_eq_of_orbit_subset`,
  `New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`: inertia is transitive on the roots of an
  Eisenstein polynomial, in particular on the `n`-th roots of `π`.
* `New.IsLocalGalois.tame_inertia`: the tame theorem. Characters of inertia of order prime to the
  residue characteristic are governed by the action on an `n`-th root `y` of a uniformiser `π`.
  Its three parts are `New.IsLocalGalois.stabilizer_le_ker_of_pow_eq_one`,
  `New.IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot` and
  `New.IsLocalGalois.map_conj_eq_pow_of_isFrob`.
* `New.Selmer.apply_eq_pow_of_isFrob`: a Frobenius for `q` (`New.IsFrob`) raises a root of unity of
  order prime to `ℓ` to the `q`-th power.
* `New.Selmer.exists_inertia_cyclotomicGp_eq`: every natural number prime to `p` is a value of the
  `p`-adic cyclotomic character on inertia. Inertia permutes the primitive `p ^ (k + 1)`-th roots of
  unity transitively, and `New.Selmer.exists_cyclotomicGp_eq_of_isClosed` passes to the limit by
  compactness.
* `New.Period.IsWeilPair.eq_pow_of_isFrob`: for a homomorphism `j` from a group `Γ` to the absolute
  Galois group of `ℚ_p` and a Weil pair `(j s, m)`, the element `j s` determines `p ^ m`.

Notions from other files:
* `New.IsLocalGalois`: Γ = Gal(Ω/k), with Ω algebraically closed of characteristic 0, stabilises A,
  and A ∩ k is a discrete valuation ring with finite residue field. So k is a henselian local field.
* `New.IsUniformiser`: `π` is a uniformiser of `K` for `A`: an element of `K` lies in the maximal
  ideal of `A` exactly when its valuation is at most that of `π`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

/-!
## Tame characters of inertia and roots of a uniformiser

`A` is a valuation ring of the algebraically closed field `Ω`; `A x` means `A.valuation x`, and
`valuationVia k A π` is `A` of the image of `π` in `Ω`, and `A.valuation` is written
multiplicatively: value `1` means a unit of `A`, value below `1` the maximal ideal.
-/

namespace New

open _root_.GRHReadable.Polynomial _root_.Polynomial _root_.IsSepClosed _root_.MulAction _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.GRHReadable.Set _root_.Set _root_.QuotientGroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {Γ k Ω : Type*} [Group Γ] [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {π : kˣ} (hπ : IsUniformiser A π.val) {s : Γ} (hs : s ∈ inertiaGroup Γ A)
  {n : ℕ} (hn : A.valuation n = 1) {y : Ω} (hy : y ^ n = algebraMap k Ω π)

namespace Cohomology

/-! ### Inertia and roots of order prime to the residue characteristic -/

include hs hn hy

/-- Let `s` lie in the inertia group of `A` (`hs`), `n` be a unit of `A` (`hn`) and `y ^ n = π`
with `π` in `kˣ` (`hy`). Then `s ^ i • y / y = (s • y / y) ^ i` for every natural number `i`. -/
lemma inertia_pow_smul_div [SMulCommClass Γ k Ω] (i : ℕ) : s ^ i • y / y = (s • y / y) ^ i := by
  induction i with
  | zero => simp [ne_zero_of_tame_root hn hy]
  | succ i ih =>
    -- `s ^ i • y` is another `n`-th root of `π`, so `s` multiplies it by `s • y / y`.
    have root : (s ^ i • y) ^ n = algebraMap k Ω π := by simp [← smul_pow', hy]
    rw [pow_succ', mul_smul, smul_root_eq_ratio_mul hs hn hy root, mul_div_assoc, ih, pow_succ']

end Cohomology

include hπ

variable [TopologicalSpace Γ] [G : IsLocalGalois Γ k A]

/-! ### Transitivity of inertia on roots of a uniformiser -/

/-- Let `f` be a homomorphism on inertia with open kernel of index dividing `n ^ M`, with
`f g ^ n = 1` for all `g`; let `n` be a unit of `A` and `y₁ ^ (n ^ M * n) = π` for the
uniformiser `π` (the section hypothesis `hπ`). Then every element of inertia that fixes `y₁` lies
in the kernel of `f`. -/
private lemma IsLocalGalois.stabilizer_le_ker_of_pow_eq {P : Type*} [Monoid P] {n : ℕ}
    (hn : A.valuation n = 1) (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen)
    (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1) {M : ℕ} (card_dvd : f.ker.index ∣ n ^ M) {y₁ : Ω}
    (hy : y₁ ^ (n ^ M * n) = algebraMap k Ω π) :
    stabilizer (inertiaGroup Γ A) y₁ ≤ f.ker := by
  have h_fact : Fact f.ker.IsOpen := ⟨hf⟩
  obtain ⟨y₁_ne, ⟨N_ne⟩⟩ :=
    ne_zero_of_tame_root (A := A) (n := n ^ M * n) (by aesop) hy
  have hn_ne : NeZero n := ⟨right_ne_zero_of_mul N_ne⟩
  -- By Galois theory it is enough that an `r` fixing `y₁` fixes the fixed field of `f.ker`.
  intro r hr
  refine (fixingSubgroup_fixedFieldOf f.ker).le fun ⟨x, hx⟩ ↦ ?_
  apply eq_of_sub_eq_zero
  by_contra h_ne
  -- Otherwise `r x - x`, which `f.ker` fixes, has an orbit of size dividing `n ^ M * n`. As
  -- `y₁ ^ (n ^ M * n) = π`, it has the valuation of a power of `y₁`.
  have ker_le : f.ker ≤ stabilizer (inertiaGroup Γ A) (r • x - x) :=
    fun g hg ↦ mem_stabilizer_iff.2 (sub_mem (smul_mem_fixedPoints_of_normal r hx) hx ⟨g, hg⟩)
  obtain ⟨m, hm⟩ : (stabilizer (inertiaGroup Γ A) (r • x - x)).index ∣ n ^ M * n :=
    (index_dvd_of_le ker_le).trans (card_dvd.mul_right n)
  obtain ⟨d, hd⟩ := G.exists_valuation_pow_inertia_index hπ h_ne
  let w : Ω := (r • x - x) / y₁ ^ (m * d)
  have w_unit : A.valuation w = 1 := by
    simp_all [w, valuationVia, ← hy, zpow_mul, ← zpow_natCast, zpow_comm, zpow_left_inj₀,
      zpow_ne_zero]
  -- Each `r ^ i • w / w` is `1` modulo the maximal ideal, but their sum over `i < n`
  -- telescopes to a multiple of `r ^ n • x - x = 0`. So `n` would not be a unit.
  have pow_fix : r ^ n • x = x := hx ⟨r ^ n, by simp [hP]⟩
  have sum_eq : ∑ i ∈ range n, ((r ^ i).1 • w / w - 1) = -n := by
    -- `↓` rewrites the subgroup action before simp splits the sum
    simp [w, smul_div₀', ← sum_div, smul_sub, smul_smul, smul_eq_self_of_mem_zpowers _ hr,
      ← pow_succ, ↓← Subgroup.smul_def, sum_range_sub (r ^ · • x), pow_fix]
  have h_sum_lt : A.valuation (∑ i ∈ range n, ((r ^ i).1 • w / w - 1)) < 1 :=
    A.valuation.map_sum_lt' one_pos fun i _ ↦ valuation_smul_div_sub_one_lt_one (r ^ i).2 w_unit
  simp only [sum_eq, Valuation.map_neg, hn, lt_self_iff_false] at h_sum_lt

/-! ### The tame theorem -/

omit hπ in
/-- If `f` is trivial on the stabiliser of `y` in inertia (where `y ^ n = π`), then `f g = f s ^ i`
whenever `g` moves `y` by the `i`-th power of the ratio by which `s` moves it. -/
private lemma map_eq_pow_of_smul_div_eq (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π)
    {P : Type*} [Monoid P] {f : inertiaGroup Γ A →* P}
    (h_stab : stabilizer (inertiaGroup Γ A) y ≤ f.ker) (s g : inertiaGroup Γ A) (i : ℕ)
    (h_eq : (g : Γ) • y / y = ((s : Γ) • y / y) ^ i) : f g = f s ^ i := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  refine (f.eq_iff.mpr (h_stab ?_)).trans (map_pow f s i)
  simp_all [mul_smul, ← inertia_pow_smul_div s.property hn hy, Subgroup.smul_def]

omit hπ in
/-- First part of the tame theorem. Let `k` be a local field (`New.IsLocalGalois Γ k A`), `π` a
uniformiser of `k`, `n` a unit of `A` and `y ^ n = π`. A homomorphism `f` on inertia with open
kernel and `f g ^ n = 1` for all `g` is trivial on the stabiliser of `y` in inertia, so `f g`
depends only on `g y / y`. -/
lemma IsLocalGalois.stabilizer_le_ker_of_pow_eq_one (hπ : IsUniformiser A π.val)
    (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π) {P : Type*} [Monoid P]
    (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1) :
    stabilizer (inertiaGroup Γ A) y ≤ f.ker := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  -- The image of `f` has order dividing some `n ^ M`; pass to a root `y₁` with `y₁ ^ n ^ M = y`.
  obtain ⟨M, card_dvd⟩ : ∃ M : ℕ, f.ker.index ∣ n ^ M := by
    have h_finite := quotient_finite_of_isOpen _ hf
    -- Every element of the finite quotient by `f.ker` has order dividing `n`.
    exact IsPGroup.exists_card_dvd_pow fun g ↦ ⟨1, g.ind' (by simp [← mk_pow, hP])⟩
  obtain ⟨y₁, rfl⟩ := exists_pow_nat_eq y (n ^ M)
  rw [← pow_mul] at hy
  have hN : A.valuation ↑(n ^ M * n) = 1 := by aesop
  obtain ⟨y₁_ne, ⟨N_ne⟩⟩ := ne_zero_of_tame_root hN hy
  -- An `r` that fixes `y₁` fixes every `x` in the fixed field of `f.ker`, so by Galois theory it
  -- lies in `f.ker`.
  have deep : stabilizer (inertiaGroup Γ A) y₁ ≤ f.ker :=
    IsLocalGalois.stabilizer_le_ker_of_pow_eq hπ hn f hf hP card_dvd hy
  -- Now let `r` fix `y`; write `r y₁ / y₁ = ξ ^ n` and take `t` in inertia with `t y₁ = ξ y₁`.
  intro r hr
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Ω, ξ ^ n = r • y₁ / y₁ := exists_pow_nat_eq _ n
  have h_pow_eq : (ξ * y₁) ^ (n ^ M * n) = y₁ ^ (n ^ M * n) := by
    simp_all [mul_pow, pow_mul' ξ, div_pow]
  obtain ⟨t, t_ine, ht⟩ := G.exists_inertia_smul_eq_of_pow_eq hπ N_ne.pos hy h_pow_eq
  -- Then `r` and `t ^ n` move `y₁` alike, so `f r = f t ^ n = 1`.
  have same : f r = f (⟨t, t_ine⟩ ^ n) := by
    refine f.eq_iff.mpr (deep ?_)
    -- `t ^ n` multiplies `y₁` by `(t y₁ / y₁) ^ n = ξ ^ n = r y₁ / y₁`, as `r` does.
    have h_ratio : (t ^ n) • y₁ / y₁ = r • y₁ / y₁ := by
      rw [inertia_pow_smul_div t_ine hN hy n, ht, mul_div_cancel_right₀ ξ y₁_ne, hξ]
    simpa [mul_smul, inv_smul_eq_iff] using ((div_left_inj' y₁_ne).mp h_ratio).symm
  rw [MonoidHom.mem_ker, same, map_pow, hP]

omit hπ in
/-- Second part of the tame theorem. Assume `IsLocalGalois Γ k A`: `Γ` is the Galois group of an
algebraically closed field `Ω` of characteristic 0 over `k`, it stabilises the valuation subring
`A`, and `A ∩ k` is a discrete valuation ring with finite residue field. Let `π` be a uniformiser of
`k` for `A`, `n` a natural number that is a unit of `A`, `y ^ n = π`, and `f` a monoid homomorphism
on the inertia group of `A` with open kernel and `f g ^ n = 1` for all `g`. If `s` is in inertia and
`s • y / y` is a primitive `n`-th root of unity, then every value `f g` is a power `f s ^ i`. -/
lemma IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot (hπ : IsUniformiser A π.val)
    (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π) {P : Type*} [Monoid P]
    (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1)
    (s : inertiaGroup Γ A) (hs_prim : IsPrimitiveRoot (s • y / y) n) (g : inertiaGroup Γ A) :
    ∃ i : ℕ, f g = f s ^ i := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  -- `g y / y` is an `n`-th root of unity, hence a power of the primitive one `s y / y`.
  have h_root : ((g : Γ) • y / y) ^ n = 1 := by simp [div_pow, ← smul_pow', hy]
  obtain ⟨i, -, h_pow⟩ := hs_prim.eq_pow_of_pow_eq_one h_root
  exact ⟨i, map_eq_pow_of_smul_div_eq hn hy (stabilizer_le_ker_of_pow_eq_one hπ hn hy f hf hP) s g i
    h_pow.symm⟩

omit hπ in
/-- Third part of the tame theorem. Assume `IsLocalGalois Γ k A`: `Γ` is the Galois group of an
algebraically closed field `Ω` of characteristic 0 over `k`, it stabilises the valuation subring
`A`, and `A ∩ k` is a discrete valuation ring with finite residue field. Let `π` be a uniformiser of
`k` for `A`, `n` a natural number that is a unit of `A`, `y ^ n = π`, and `f` a monoid homomorphism
on the inertia group of `A` with open kernel and `f g ^ n = 1` for all `g`. If `s` is in inertia and
`φ` is a `q`-Frobenius (it stabilises `A` and `φ • x ≡ x ^ q` modulo the maximal ideal for all
`x ∈ A`), then `φ s φ⁻¹` is in inertia and `f (φ s φ⁻¹) = f s ^ q`. -/
lemma IsLocalGalois.map_conj_eq_pow_of_isFrob (hπ : IsUniformiser A π.val)
    (hn : A.valuation n = 1) (hy : y ^ n = algebraMap k Ω π) {P : Type*} [Monoid P]
    (f : inertiaGroup Γ A →* P) (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1)
    (s : inertiaGroup Γ A) {q : ℕ} {φ : Γ} (hφ : IsFrob A q φ) :
    f ⟨φ * s * φ⁻¹, hφ.conj_mem_inertiaGroup s⟩ = f s ^ q := by
  obtain ⟨y_ne, _⟩ := ne_zero_of_tame_root hn hy
  refine map_eq_pow_of_smul_div_eq hn hy (stabilizer_le_ker_of_pow_eq_one hπ hn hy f hf hP) s _ q ?_
  have h_root : ((s : Γ) • y / y) ^ n = 1 := by simp [div_pow, ← smul_pow', hy]
  -- `φ s φ⁻¹ y / y = φ (s y / y)`, and `φ` raises `n`-th roots of unity to the power `q`.
  simp [smul_root_eq_ratio_mul (b := _ • y) s.property hn hy, ← smul_pow', *, mul_smul,
    ← cyclotomicCharMod_eq_iff.mp (hφ.cyclotomicCharMod_eq hn)]

include hn hy in
/-- The tame theorem. Let `k` be a local field (the section instance `IsLocalGalois Γ k A`), `n` be
a unit of `A`, `y ^ n = π` a uniformiser of `k`, and `f` a homomorphism on inertia with open kernel
and `f g ^ n = 1` for all `g`. Then (a) `f` is trivial on the stabiliser of `y`, so `f g` depends
only on `g y / y`; and for `s` in inertia, (b) if `s y / y` is a primitive `n`-th root of unity,
every `f g` is a power of `f s`; (c) if `φ` is a `q`-Frobenius, `φ s φ⁻¹` is in inertia and
`f (φ s φ⁻¹) = f s ^ q`. The three parts are `New.IsLocalGalois.stabilizer_le_ker_of_pow_eq_one`,
`New.IsLocalGalois.exists_map_eq_pow_of_isPrimitiveRoot` and
`New.IsLocalGalois.map_conj_eq_pow_of_isFrob`.

Here `hπ`, `hn` and `hy` are the section hypotheses. The theorem treats one `n` at a time and does
not construct the map onto the inverse limit of roots of unity.

This is a finite-level form of the structure of tame inertia (Serre, Local Fields, IV §2), stated
for homomorphisms with open kernel that are killed by `n`. -/
lemma IsLocalGalois.tame_inertia {P : Type*} [Monoid P] (f : inertiaGroup Γ A →* P)
    (hf : f.ker.IsOpen) (hP : ∀ g : inertiaGroup Γ A, f g ^ n = 1) :
    -- (a)
    stabilizer (inertiaGroup Γ A) y ≤ f.ker ∧
    ∀ s : inertiaGroup Γ A,
      -- (b)
      (IsPrimitiveRoot (s • y / y) n → ∀ g : inertiaGroup Γ A, ∃ i : ℕ, f g = f s ^ i) ∧
      -- (c)
      ∀ (q : ℕ) (φ : Γ), IsFrob A q φ → ∃ h_mem :
      φ * s * φ⁻¹ ∈ inertiaGroup Γ A, f ⟨φ * s * φ⁻¹, h_mem⟩ = f s ^ q :=
  ⟨stabilizer_le_ker_of_pow_eq_one hπ hn hy f hf hP, fun s ↦
    ⟨exists_map_eq_pow_of_isPrimitiveRoot hπ hn hy f hf hP s, fun _ _ hφ ↦
      ⟨hφ.conj_mem_inertiaGroup s, map_conj_eq_pow_of_isFrob hπ hn hy f hf hP s hφ⟩⟩⟩

end New

/-!
## Weil pairs: products, powers and uniqueness of the degree

`New.Period.IsWeilPair s m` says that `s` in the absolute Galois group of `ℚ_p` acts on the residue
field of `ℚ̄_p` as `x ↦ x ^ (1 / p ^ m)`. The lemmas concern elements `j s`, where `j` is a
homomorphism from a group `Γ` to this Galois group.
-/

/-!
## Inertia and roots of unity of order prime to p

Over `ℚ_p`, inertia fixes the roots of unity of order prime to `p`
(`New.Selmer.apply_eq_self_of_mem_inertiaGroup`). For `f ≠ 0` the natural number `p ^ f - 1` is such
an order: it is nonzero (a `NeZero` instance) and prime to `p` (`New.Selmer.not_dvd_pow_sub_one`).
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Local.ArtinMap
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLevelLevelOf _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.IsProGalois end GRHReadable.New.IsProGalois
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
namespace GRHReadable.Valuation end GRHReadable.Valuation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local and global Artin maps, algebraic Hecke characters and tame inertia

The file defines the local Artin map `New.artinAt` with values in `Γ^ab`, the global Artin map
`New.artinMap` of a number field `K`, and algebraic Hecke characters. In the parts on number fields,
`Γ` is the Galois group (`IsProGalois Γ K Ω`) of an algebraically closed field `Ω` over `K`; `Ω` has
no binder here (it is fixed elsewhere), and `New.ClosurePlace` is the type of valuation subrings of
`Ω`. For a local field, the file shows that the local Artin map sends uniformisers to inverse
Frobenii. At a place of a number field, it proves the main properties of the local Artin map
`New.localArtin`: the defining formula, compatibility with norms, its image, its relation to
`New.artinAt`, and tame inertia.

## Main definitions and results

* `New.artinAt`: the local Artin map at `v`, with values in the topological abelianisation of `Γ`.
* `New.artinMap`: the global Artin map from the finite ideles of `K` to the abelianised Galois
  group. It is chosen (`Classical.epsilon`) so that each character of `Γ` takes on it the product of
  its values on the local Artin maps. This file does not prove that such a map exists;
  `New.abelianLift_artinMap_eq_finprod_of_exists` gives the product formula when one does.
* `New.algHeckeChars`, `New.AlgHeckeChar`: algebraic Hecke characters, as characters of the finite
  ideles (`New.AlgHeckeChar.character`) together with their infinity type
  (`New.AlgHeckeChar.infinityType`).
* `New.IsPlaceOver.isLocalArtin_localArtin`: the formula holds; the local theory in `ℚ̄_p` then
  applies.
* `New.IsTameGenerator`, `New.IsPlaceOver.exists_eq_pow_and_apply_conj_eq_pow`: tame generators of
  inertia, and the values on inertia of a homomorphism of exponent prime to `w`.
* `New.IsPlaceOver.tameGenerator`, `New.IsPlaceOver.tame_inertia`,
  `New.IsPlaceOver.exists_isTameUnit`: a chosen tame generator, and a unit of `K_w`
  whose symbol it is and whose residue generates the units of the residue field.

Notions from other files:
* `New.localArtin Γ A w`: a chosen homomorphism from `K_w^×` to the topological abelianisation of
  the decomposition group of `A`, pinned down on `K^×` by `New.IsLocalArtin`.
* `New.IsCompletionEmb w p Γ A j`: embeddings of `K_w` and of `Ω` (by `j`) in `ℚ̄_p` that induce `A`
  and make the decomposition group of `A` the Galois group of `ℚ̄_p` over `K_w`.
* `New.IsLocalArtin`: The homomorphism `f : Lˣ → Γ^ab` satisfies `New.Cohomology.classOfInvariant (χ
  (f x)) = −(δχ ∪ x)` for all continuous characters `χ` and all `x` in `Lˣ`.
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsPlaceOver`: The valuation subring `A` of `Ω` lies over the prime `w` of `K`: an integer of
  `K` is in the maximal ideal of `A` exactly when it lies in `w`.
* `New.QZChar.abelianLift`: The homomorphism induced by the continuous character χ on the
  topological abelianisation of Γ, with values in ℚ/ℤ written multiplicatively.

## Relation to the literature

Known result: Local class field theory, with Brauer invariant, Artin map, norms and tame symbol. It
is proved for henselian fields such as fixed fields of decomposition groups, with the norm index in
prime degree coming from Tate's lemma on the Herbrand quotient. Source: J.-P. Serre, Local Fields
(1979), XII–XIV; J. S. Milne, Class Field Theory (v4.03), I and III 2.

See also `Lib.ClassField.Avatar.LocalGlobalCompatibility` and `Lib.ClassField.Places.LocalFields`.
-/

noncomputable section

/-!
## The global Artin map and algebraic Hecke characters

* `New.star_locIdele`: complex conjugation of a CM field carries an idele with one component at `v`
  to the idele with the conjugate component at the conjugate place.
-/

/-!
## The local Artin map on uniformisers

One property of a homomorphism `F` with `New.IsLocalArtin Γ k A F`, the local Artin map of a local
field `k` with absolute Galois group `Γ` (`New.IsLocalGalois`).
-/

/-!
## The local Artin map at a place of a number field

Let `A` be a valuation subring of an algebraically closed `Ω` over the prime `w` of a number field
`K`, with decomposition group `D`. The map `New.localArtin` goes from `K_w^×` to `D^ab` and is
pinned down by `New.IsLocalArtin`: writing `Art` for `New.localArtin Γ A w`,
`χ (Art x) = -inv (χ, x)`, where `inv` is the local invariant (`New.Cohomology.classOfInvariant`
read backwards); so uniformisers go to inverse Frobenii.

`Γ` is the Galois group of `Ω / K`, and `(χ, x)` is the class `cyclicClass _ χ x` in `H²(D, Ω^×)`.
Valuations are multiplicative: `Valued.v x = exp (-n)` says that `x` has order `n` at `w`.
`New.FinPlace.q w`, written `w.q` or `q`, is the number of elements of the residue field.
-/

namespace New

open _root_.Filter _root_.WithZero _root_.Units _root_.Module _root_.LinearMap _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.Cohomology _root_.DFunLike _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.IsProGalois _root_.Valued
open scoped _root_.Classical

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

/-! ### Continuity of homomorphisms on `K_w^×` -/

namespace IsPlaceOver

open _root_.GRHReadable.Valuation _root_.Valuation

variable {K : Type} [Field K] [NumberField K] {w : FinPlace K}
variable [Algebra K Ω] {A : ClosurePlace}
variable (h : IsPlaceOver A w) [IsGalois K Ω]

include h

/-- For every `n` that is a unit at `A`, the tame generator multiplies some `n`-th root `y` of a
uniformiser `π` of `K` at `A` by a primitive `n`-th root of unity. -/
lemma exists_isPrimitiveRoot_tameGenerator_smul_div {n : ℕ} (hn : A.valuation n = 1) :
    ∃ (π : Kˣ) (y : Ω), IsUniformiser A π.val ∧ y ^ n = algebraMap K Ω π ∧
      IsPrimitiveRoot (h.tameGenerator • y / y) n :=
  h.exists_tameGenerator.choose_spec n hn

/-- The chosen element `New.IsPlaceOver.tameGenerator` is a tame generator of inertia at `A`. -/
lemma isTameGenerator_tameGenerator : IsTameGenerator h.tameGenerator :=
  fun _ hn ↦ h.exists_isPrimitiveRoot_tameGenerator_smul_div hn

/-- The structure of tame inertia at a place of a number field. Let `γ` be a tame generator at `A`,
and let `f` kill the elements of inertia near `1` and have `f g ^ n = 1` on inertia, with `n` prime
to `w`. For `s` in inertia, `f s` is a power of `f γ`, and conjugation by a `q`-Frobenius raises
`f s` to the power `q`. -/
lemma exists_eq_pow_and_apply_conj_eq_pow {γ : inertiaGroup Gal(Ω/K) A} (hγ : IsTameGenerator γ)
    {P : Type*} [Monoid P] (f : Gal(Ω/K) →* P)
    (hf : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) A → f g = 1)
    {n : ℕ} (hn : A.valuation n = 1) (hP : ∀ g ∈ inertiaGroup Gal(Ω/K) A, f g ^ n = 1)
    (s : inertiaGroup Gal(Ω/K) A) :
    -- (a) `f s` is a power of `f γ`
    (∃ i : ℕ, f s = f γ ^ i) ∧
    -- (b) conjugation by a `q`-Frobenius raises `f s` to the power `q`
    ∀ (q : ℕ) (φ : Gal(Ω/K)), IsFrob A q φ → f (φ * s * φ⁻¹) = f s ^ q := by
  -- Apply the local theorem `IsLocalGalois.tame_inertia` to the decomposition group `D` and its
  -- fixed field, with the root `y ^ n = π` on which the tame generator is primitive.
  obtain ⟨π, y, hπ, hy, h_prim⟩ := hγ n hn
  let D := decompGroup Gal(Ω/K) A
  let f' : inertiaGroup D A →* P := (f.domRestrict D).domRestrict _
  let incl (g : inertiaGroup Gal(Ω/K) A) : inertiaGroup D A := ⟨⟨g, g.property.left⟩, g.property⟩
  have h_open : IsOpen (SetLike.coe f'.ker) := isOpen_of_mem_nhds _ <|
    mem_of_superset (continuous_subtype_val.subtype_val.tendsto 1 hf) fun g hg ↦ hg g.property
  obtain ⟨h_galois, -, h_unif⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser Gal(Ω/K)
  have h_local : ∀ s : inertiaGroup D A,
      (IsPrimitiveRoot (s • y / y) n → ∀ g : inertiaGroup D A, ∃ i : ℕ, f' g = f' s ^ i) ∧
      ∀ (q : ℕ) (φ : D), IsFrob A q φ →
        ∃ h_mem : φ * s * φ⁻¹ ∈ inertiaGroup D A, f' ⟨φ * s * φ⁻¹, h_mem⟩ = f' s ^ q :=
    (h_galois.tame_inertia (h_unif hπ) hn hy f' h_open fun g ↦ hP _ g.property).right
  obtain ⟨h_gen, -⟩ := h_local (incl γ)
  obtain ⟨-, h_frob⟩ := h_local (incl s)
  refine ⟨h_gen h_prim (incl s), fun q φ hφ ↦ ?_⟩
  obtain ⟨h_mem, h_conj⟩ := h_frob q ⟨φ, hφ.left⟩ hφ
  exact h_conj

/-- The structure of tame inertia for the chosen tame generator. Let `f` kill the elements of
inertia near `1` and have `f g ^ n = 1` on inertia, with `n` prime to `w`. For `s` in inertia,
`f s` is a power of the image of the tame generator, and conjugation by a `q`-Frobenius raises
`f s` to the power `q`. -/
lemma tame_inertia {P : Type*} [Monoid P] (f : Gal(Ω/K) →* P)
    (hf : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) A → f g = 1)
    {n : ℕ} (hn : A.valuation n = 1) (hP : ∀ g ∈ inertiaGroup Gal(Ω/K) A, f g ^ n = 1)
    (s : inertiaGroup Gal(Ω/K) A) :
    -- (a) `f s` is a power of `f` at the tame generator
    (∃ i : ℕ, f s = f h.tameGenerator ^ i) ∧
    -- (b) conjugation by a `q`-Frobenius raises `f s` to the power `q`
    ∀ (q : ℕ) (φ : Gal(Ω/K)), IsFrob A q φ → f (φ * s * φ⁻¹) = f s ^ q :=
  h.exists_eq_pow_and_apply_conj_eq_pow h.isTameGenerator_tameGenerator f hf hn hP s

end IsPlaceOver

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.Algebra.FittingIdealsAndLengths
attribute [-instance] _root_.GRHReadable.New.Average.finite_largeWeightSubmodule _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations, relative lengths and Fitting ideals for Selmer group estimates

This file gives linear algebra for the Selmer group estimates. Conditions on a function `c : Γ → Bⁿ`
are written as relations: finitely supported matrix-valued `f` on `Γ` acting by `c ↦ ∑ γ, f γ • c γ`
(`New.relEval`). Sizes are lengths of modules in `ℕ∞`, and `addVal` is the valuation of a discrete
valuation ring, normalised to be 1 at a uniformiser. The zeroth Fitting ideal of a quotient is
controlled as relations are added.

## Main definitions and results

* `New.obeying R B`: the functions with values in `Bⁿ` killed by all relations in `R`. For
  `New.cocycleRelations ρ` these are the cocycles (`New.mem_obeying_cocycleRelations`).
* `New.relLength S T`: the length of `S / (S ⊓ T)`, with its monotonicity and additivity rules.
* `New.length_obeying_relationsOn_le`: the relations `New.relationsOn Z` of a finitely generated `Z`
  cut out a module of length at most `rank Z * length B`.
* `New.length_ker_le_addVal_det`, `New.exists_matrix_addVal_det_le_length`: lengths compared with
  valuations of determinants.
* `New.Lift.relLength_le_of_relations`: if `p ^ t L ≤ L'` and any `m + 1` elements of `L` killed by
  `p` modulo `L'` have a combination in `L'` with some coefficient `1`, the length of `L` modulo
  `L'` is at most `t m`.
* `New.Selmer.fittingIdeal.exists_addVal_le_relLength`: if `p ≠ 0`, `R` is Noetherian and
  `Φ (p • v) ∈ N` for all `v`, then for a condition `V` on the linear forms modulo `p`, some `c` of
  valuation at most the length modulo `V` of the forms that vanish on `Φ⁻¹ N` multiplies the Fitting
  ideal of an enlargement `K` of `N` into that of `N`; here `K` contains `Φ v` for every `v` killed
  by all the forms that satisfy `V`.

## Relation to the literature

Three standard properties of Fitting ideals are proved in the cases that are used, for fixed
generators: base change (Stacks Project, Tag 07ZA), the product rule for an exact sequence, and the
bound by a length.
-/

noncomputable section

/-!
## Modules cut out by matrix relations, their lengths and determinants

The classes `New.DVR` and `New.PadicIntegerRing` describe the coefficient rings: a discrete
valuation ring, and the integer ring of a finite extension of `ℚ_ℓ`.
-/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.LinearMap _root_.Finsupp _root_.LinearEquiv _root_.Finsupp.LinearEquiv _root_.IsDiscreteValuationRing _root_.GRHReadable.Ideal _root_.Ideal

variable {O O' Γ n A : Type*} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Ring A]
  {m M M' : Type*} [Fintype m] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  (S T : Submodule A M) (R : Set (Γ →₀ Matrix n n O))
  (B : Type*) [AddCommGroup B] [Module O B]
  {B' : Type*} [AddCommGroup B'] [Module O B']
  {c : Γ → n → B} (φ : B →ₗ[O] B') (e : O →+* O') (Z : Submodule O (Γ → n → O))
  {S' T' : Submodule A M'} (f : M →ₗ[A] M') {a p : O}

/-! ### Relations, the functions they kill, and lengths modulo a submodule -/

lemma relLength_ker : relLength S f.ker = length A (S.map f) := by
  rw [← f.range_domRestrict S]
  exact (f.domRestrict S).quotKerEquivRange.length_eq

/-- The length of `S` is the sum of its length modulo `T` and the length of `S ⊓ T`. -/
lemma relLength_add_length_inf : relLength S T + length A ↥(S ⊓ T) = length A S := by
  -- Additivity of length in `0 → S ⊓ T → S → S ⧸ T → 0`.
  have h_exact : Function.Exact (inclusion (inf_le_left : S ⊓ T ≤ S)) (T.submoduleOf S).mkQ := by
    rw [exact_iff, ker_mkQ, range_inclusion]
    simp [submoduleOf]
  rw [length_eq_add_of_exact _ _ (inclusion_injective _) (mkQ_surjective _) h_exact, add_comm,
    relLength]
@[simp]
lemma relLength_bot : relLength S ⊥ = length A S := by rw [← ker_id, relLength_ker, S.map_id]

variable {R B S T Z}

/-! ### Maps and monotonicity of relative lengths -/

/-- If a linear map `f` maps `S` into `S'` and every point of `S` mapped into `T'` lies in `T`,
then the length of `S` modulo `T` is at most that of `S'` modulo `T'`. -/
lemma relLength_le_of_mapsTo (h_maps : ∀ x ∈ S, f x ∈ S') (h_back : ∀ x ∈ S, f x ∈ T' → x ∈ T) :
    relLength S T ≤ relLength S' T' := by
  -- `S ⧸ f⁻¹ T'` surjects onto `S ⧸ T` and injects into `S' ⧸ T'`.
  let K : Submodule A S := (T'.submoduleOf S').comap (f.restrict h_maps)
  have hK : K ≤ T.submoduleOf S := fun x ↦ h_back x x.2
  calc relLength S T ≤ length A (S ⧸ K) := length_le_of_surjective _ (factor_surjective hK)
    _ ≤ relLength S' T' :=
      length_le_of_injective (mapQ K (T'.submoduleOf S') (f.restrict h_maps) le_rfl)
        (by simp [K, ← ker_eq_bot, ker_mapQ])

variable [DVR O]

/-! ### Length bounds over a discrete valuation ring -/

/-- Let `O` be a discrete valuation ring, `n` a nonempty finite type, `B` an `O`-module and `Z` a
finitely generated `O`-module of functions `Γ → Oⁿ`. A relation on `Z` is a finitely supported
family `f` of `n × n` matrices over `O` with `∑ γ, f γ * z γ = 0` for all `z ∈ Z`. The functions
`c : Γ → Bⁿ` with `∑ γ, f γ • c γ = 0` for every such relation form a submodule of length at most
`finrank O Z * length O B`. -/
lemma length_obeying_relationsOn_le [Nonempty n] [Module.Finite O Z] :
    length O (obeying (relationsOn Z) B) ≤ finrank O Z * length O B := by
  -- Fix an index `i`, and let `φ f` be the linear form `z ↦ relEval O f z i` on `Z`. A function
  -- `c` killed by the relations of `Z` gives the map `f ↦ relEval B f c i`, which factors through
  -- the quotient by `φ.ker` and determines `c`. That quotient embeds in the dual of `Z`, so it is
  -- free of rank at most that of `Z`.
  obtain ⟨i⟩ : Nonempty n := inferInstance
  let φ : (Γ →₀ Matrix n n O) →ₗ[O] Z →ₗ[O] O :=
    (((relEval (Γ := Γ) (O := O) (n := n) O).restrictScalars O).compr₂ (proj i)).compl₂ Z.subtype
  let ev : (((Γ →₀ Matrix n n O) ⧸ φ.ker) →ₗ[O] B) →ₗ[O] Γ → n → B :=
    pi fun g ↦ pi fun j ↦ applyₗ (φ.ker.mkQ (.single g (.single i j 1)))
  have h_image : obeying (relationsOn Z) B ≤ .map ev ⊤ := fun c hc ↦ by
    let ψ : (Γ →₀ Matrix n n O) →ₗ[O] B :=
      proj i ∘ₗ ((relEval (Γ := Γ) (O := O) (n := n) B).flip c).restrictScalars O
    have h_ker : φ.ker ≤ ψ.ker := fun f hf ↦ by
      -- Row `i` of `f`, with the other rows set to zero, is a relation on `Z`.
      have h_rel : Matrix.single i i (1 : O) • f ∈ relationsOn Z := fun z hz ↦ by
        simpa [φ] using LinearMap.congr_fun hf ⟨z, hz⟩
      simpa [ψ] using mem_obeying.1 hc _ h_rel
    exact ⟨φ.ker.liftQ ψ h_ker, mem_top, by simp [ev, ψ, Matrix.single, funext_iff]⟩
  let b : Basis (Fin (finrank O φ.range)) O ((Γ →₀ Matrix n n O) ⧸ φ.ker) :=
    (finBasis O φ.range).map φ.quotKerEquivRange.symm
  calc length O (obeying (relationsOn Z) B)
    _ ≤ length O (((Γ →₀ Matrix n n O) ⧸ φ.ker) →ₗ[O] B) :=
      (length_le_of_le_map ev ⊤ h_image).trans_eq length_top
    _ = length O (Fin (finrank O φ.range) → B) := (b.constr O).length_eq.symm
    _ = finrank O φ.range * length O B := by simp
    _ ≤ finrank O Z * length O B := by grw [φ.range.finrank_le, finrank_linearMap_self]

end New

/-!
## Relative lengths of p-adic integer modules

Lemmas on `New.relLength L L'`, the length of `L / (L ⊓ L')` ("the length of `L` modulo `L'`"), for
`ℤ_p`-submodules `L`, `L'`, `L''` of a module `V`, where `p` is a prime natural number (not the
`p : O` used above) and `m`, `n` are natural numbers.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.TameSelmerCocycles
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- The affine action of a cocycle `c` sends `u` to `c g + ρ g • u`. -/
private lemma affineAction_apply_eq (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    (g : Gal(Ω/E)) (u : n → B) : affineAction hc g u = c g + ρ g • u := by
  simp [affineAction, Units.smul_def]

lemma cocycle_apply_inv (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h) (g : Gal(Ω/E)) :
    c g⁻¹ = -(ρ g⁻¹ • c g) := by
  have h_one : c 1 = 0 := by simpa using hc 1 1
  rw [eq_neg_iff_add_eq_zero, ← hc, inv_mul_cancel, h_one]

/-- A cocycle that vanishes at the tame generator vanishes on inertia. In detail: let `A` be a place
of `Ω` over `P` and let `c` be a locally constant cocycle for the representation `ρ` with values in
`B ^ n`, where `ℓ ^ M` kills `B`. Assume that `ρ` is trivial on inertia at `A` near `1` and on the
`m`-th powers of inertia, and that `m * ℓ ^ M` is prime to `A`. If `c` is zero at the tame generator
of `A`, it is zero at every inertia element `γ`. -/
lemma cocycle_eq_zero_on_inertia_of_tameGenerator (hB : ∀ b : B, ℓ ^ M • b = 0)
    (hA : IsPlaceOver A P) (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    (h_exp : ∀ i ∈ inertiaGroup Gal(Ω/E) A, ρ (i ^ m) = 1)
    (h_open : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) A → ρ g = 1)
    (γ : inertiaGroup Gal(Ω/E) A) (h_prime : A.valuation (m * ℓ ^ M : ℕ) = 1)
    (hc_lc : IsLocallyConstant c) (h_zero : c hA.tameGenerator = 0) : c γ = 0 := by
  -- The affine action is trivial on inertia near `1` and kills `m * ℓ ^ M`-th powers of inertia,
  -- so it is tame, and `γ` acts as a power of the tame generator.
  have h_one : c 1 = 0 := by simpa using hc 1 1
  have h_near : ∀ᶠ g in nhds 1, g ∈ inertiaGroup Gal(Ω/E) A → affineAction hc g = 1 := by
    filter_upwards [hc_lc.eventually_eq 1, h_open] with g hg_const hg_triv hg_inertia
    simp [Equiv.ext_iff, affineAction_apply_eq, hg_const, h_one, hg_triv hg_inertia]
  -- `g ^ m` acts as a translation, and translations are killed by `ℓ ^ M`.
  have h_pow (g : Gal(Ω/E)) (hg : g ∈ inertiaGroup Gal(Ω/E) A) :
      affineAction hc g ^ (m * ℓ ^ M) = 1 := by
    rw [pow_mul, ← map_pow]
    simp [affineAction, Equiv.ext_iff, Units.smul_def, coe_pow, ← map_pow ρ, h_exp g hg, hB,
      Function.comp_def, funext_iff]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, affineAction hc γ = affineAction hc hA.tameGenerator ^ a :=
    (hA.tame_inertia (affineAction hc) h_near h_prime h_pow γ).1
  -- `c g` is the image of `0` under `g`, and the tame generator fixes `0`.
  have h_apply (g : Gal(Ω/E)) : affineAction hc g 0 = c g := by simp [affineAction_apply_eq]
  rw [← h_apply γ, ha, coe_pow, Function.iterate_fixed ((h_apply _).trans h_zero)]

/-- A locally constant cocycle `c` for `ρ` that vanishes on the inertia group of a place `A'` over
`v` and at a Frobenius element there vanishes on the decomposition group of `A'`. -/
lemma eq_zero_on_decompGroup {A' : ClosurePlace} {v : FinPlace E} (hA' : IsPlaceOver A' v)
    (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h) (hc_lc : IsLocallyConstant c)
    (h_zero : ∀ g ∈ inertiaGroup Gal(Ω/E) A', c g = 0) {φ : Gal(Ω/E)} (hφ : IsFrob A' v.q φ)
    (hφ_zero : c φ = 0) (g : decompGroup Gal(Ω/E) A') : c g = 0 :=
  -- The zeros of `c` form an open subgroup containing inertia and `φ`.
  hA'.decompGroup_le hφ (U := cocycleKer ρ hc) (hc_lc {0}) h_zero hφ_zero g.2

/-- Let `A'` be a place of `Ω` over `v`, and let `ρ` be trivial on the inertia groups above `v`.
A cocycle `c` for `ρ` that vanishes on the inertia group of `A'` vanishes on every inertia group
above `v`. -/
lemma eq_zero_on_inertiaAbove {A' : ClosurePlace} {v : FinPlace E} (hA' : IsPlaceOver A' v)
    (hρ : ∀ g : Gal(Ω/E), g ∈ inertiaAbove {v} → ρ g = 1)
    (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h)
    (h_zero : ∀ g ∈ inertiaGroup Gal(Ω/E) A', c g = 0) :
    ∀ g ∈ inertiaAbove {v}, c g = 0 := by
  intro g hg_above
  have h_triv : ρ g = 1 := hρ g hg_above
  obtain ⟨v', rfl : v' = v, A'', hA'', hg⟩ := hg_above
  -- The inertia groups above `v` are conjugate: `A'` is `s • A''` for some `s`.
  obtain ⟨s, rfl⟩ := hA''.exists_smul Gal(Ω/E) hA'
  exact add_eq_right.mp <| calc
    c g + c s⁻¹ = c (g * s⁻¹) := by rw [hc, h_triv, one_smul]
    _ = c (s⁻¹ * (s * g * s⁻¹)) := by simp [mul_assoc]
    _ = c s⁻¹ := by rw [hc, h_zero _ (hg.conj s), smul_zero, add_zero]

/-- Let `A` be a place of `Ω` over `P`, prime to `ℓ`, let `ℓ ^ M` kill `B`, let `θ` be an
endomorphism of `Gal(Ω/E)` and let `ρ ∘ θ` be trivial on inertia at `A`. A locally constant cocycle
for `ρ ∘ θ` that vanishes at the tame generator vanishes on inertia at `A`. -/
lemma eq_zero_on_inertiaGroup_of_tameGenerator (hB : ∀ b : B, ℓ ^ M • b = 0) (hA : IsPlaceOver A P)
    (hP : P ∉ placesDividing E ℓ) (θ : Gal(Ω/E) →* Gal(Ω/E))
    (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ (θ g) • c h)
    (hθ : ∀ g ∈ inertiaGroup Gal(Ω/E) A, ρ (θ g) = 1)
    (hc_lc : IsLocallyConstant c) (h_zero : c hA.tameGenerator = 0) :
    ∀ g ∈ inertiaGroup Gal(Ω/E) A, c g = 0 := fun g hg ↦
  -- The case `m = 1` of `cocycle_eq_zero_on_inertia_of_tameGenerator`, as `ℓ` is a unit at `A`.
  cocycle_eq_zero_on_inertia_of_tameGenerator hB hA (ρ := ρ.comp θ) hc (m := 1) (by simpa)
    (.of_forall hθ) ⟨g, hg⟩ (by simp [hA.valuation_natCast_eq_one_iff.2 hP]) hc_lc h_zero

/-- Let `P` be a place of the CM field `E` prime to `ℓ`, let `A` be a place of `Ω` over `P` and let
`ℓ ^ M` kill `B`. Let `v` be `P` or its complex conjugate, and let `ρ` be unramified at `v`. For a
side `b`, write `idOrConjInv b g` for `g` or `(conjGal g)⁻¹` according to `b`, where `conjGal g` is
the conjugate of `g` by complex conjugation. Then vanishing at two elements detects vanishing at
`v`. Precisely, there are a side `b` and a place `A'` over `v` such that every cocycle `c` in
`selmerModule ρ S L B` that is zero at `idOrConjInv b` of the tame generator at `A` is unramified at
`v`. If it is also zero at `idOrConjInv b φ` for a Frobenius element `φ` at `A`, it is zero on the
decomposition group at `A'`. Here `selmerModule ρ S L B` consists of the locally constant cocycles
for `ρ` in `B ^ n` that are zero on inertia above places outside `S` and obey the relations `L`. -/
lemma exists_conj_side_detects [NumberField.IsCMField E] (hB : ∀ b : B, ℓ ^ M • b = 0)
    (hA : IsPlaceOver A P) (hP : P ∉ placesDividing E ℓ) {v : FinPlace E}
    (hρ : ∀ g : Gal(Ω/E), g ∈ inertiaAbove {v} → ρ g = 1) (hv : v = P ∨ v = star P) :
    ∃ (b : Bool) (A' : ClosurePlace), IsPlaceOver A' v ∧
      ∀ {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)},
      ∀ c : Gal(Ω/E) → n → B, c ∈ selmerModule ρ S L B →
        c (idOrConjInv b hA.tameGenerator) = 0 →
        (∀ g : Gal(Ω/E), g ∈ inertiaAbove {v} → c g = 0) ∧
        ∀ φ : Gal(Ω/E), IsFrob A P.q φ → c (idOrConjInv b φ) = 0 →
          ∀ g : decompGroup Gal(Ω/E) A', c g = 0 := by
  -- The side `v = P` uses `A`, and the side `v = star P` the conjugate place.
  obtain rfl | rfl := hv
  · refine ⟨true, A, hA, fun {S L} c hc h_gen ↦ ?_⟩
    obtain ⟨h_cocycle, -, -, h_locConst⟩ := mem_selmerModule_iff.1 hc
    have h_unram : ∀ g ∈ inertiaGroup Gal(Ω/E) A, c g = 0 :=
      eq_zero_on_inertiaGroup_of_tameGenerator hB hA hP (MonoidHom.id Gal(Ω/E)) h_cocycle
        (fun g hg ↦ hρ g ⟨v, rfl, A, hA, hg⟩) h_locConst h_gen
    exact ⟨eq_zero_on_inertiaAbove hA hρ h_cocycle h_unram,
      fun φ hφ hφ_zero ↦ eq_zero_on_decompGroup hA h_cocycle h_locConst h_unram hφ hφ_zero⟩
  · -- Argue as in the first case with `c ∘ conjGal`, a cocycle for `ρ ∘ conjGal`.
    refine ⟨false, conjPlace A, hA.conjPlace_star, fun {S L} c hc h_gen ↦ ?_⟩
    obtain ⟨h_cocycle, -, -, h_locConst⟩ := mem_selmerModule_iff.1 hc
    have h_of_inv (g : Gal(Ω/E)) (hg : c (conjGal g)⁻¹ = 0) : c (conjGal g) = 0 := by
      simpa [hg] using cocycle_apply_inv h_cocycle (conjGal g)⁻¹
    have h_conj_unram : ∀ g ∈ inertiaGroup Gal(Ω/E) A, c (conjGal g) = 0 :=
      eq_zero_on_inertiaGroup_of_tameGenerator hB hA hP conjGal (c := c ∘ conjGal)
        (by simp [h_cocycle])
        (fun g hg ↦ hρ _ ⟨star P, rfl, conjPlace A, hA.conjPlace_star, hg.conjPlace_conjGal⟩)
        (h_locConst.comp_continuous continuous_conjGal) (h_of_inv hA.tameGenerator h_gen)
    have h_unram (g : Gal(Ω/E)) (hg : g ∈ inertiaGroup Gal(Ω/E) (conjPlace A)) : c g = 0 := by
      simpa using h_conj_unram (conjGal g) (conjGal_mem_inertiaGroup_iff.1 (by simpa using hg))
    exact ⟨eq_zero_on_inertiaAbove hA.conjPlace_star hρ h_cocycle h_unram, fun φ hφ hφ_zero ↦
      eq_zero_on_decompGroup hA.conjPlace_star h_cocycle h_locConst h_unram
        (by simp [hφ.conjPlace_conjGal] : IsFrob (conjPlace A) (star P).q (conjGal φ))
        (h_of_inv φ hφ_zero)⟩

end TameCocycles

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SelmerLevels
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer cocycles, N-units, split places and the equivariant S-unit theorem

This file prepares the counting of Selmer groups over a number field `K`. Here `G` is the profinite
Galois group of an algebraically closed field `Ω` over `K`, and finite places of `Ω` are valuation
subrings (`ClosurePlace`), and `B N` is the valuation of `N` at `B`. `New.DiscreteUnits Ω` is `Ωˣ`
written additively, and `New.Z1` are the continuous 1-cocycles.

## Main definitions and results

* `New.IsLargeLevel.sUnits`, `New.IsLargeLevel.fixedSUnits`, `New.IsLargeLevel.fixedSUnitsRep`: the
  `N`-units of `Ω`, those fixed by an open normal subgroup `U`, and the latter as a representation
  of `G ⧸ U`.
* `New.selmerZ1`: cocycles with local conditions.
* `New.IsLargeLevel.SplitPlaces`: a family of distinct primes outside `N`, each with a Frobenius
  element in `U`. Here `N` is adapted to `U`: inertia above primes not dividing `N` lies in `U`, and
  the primes dividing `N` generate the class groups of the number fields between `K` and the fixed
  field of `U`.
* `New.IsLargeLevel.dirichlet_fixedSUnits`: for an open normal subgroup `Q` of `G`, the `N`-units of
  the fixed field of `Q`, times `ℤ`, form a finitely generated group of rank at most the number of
  places of that field above `N` and infinity, and have linearly independent equivariant additive
  maps to `ℝ` indexed by these places.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.
* `New.IsPlaceOver`: the valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `New.IsFrob`: for a given q, σ stabilises A and σx ≡ x^q modulo the maximal ideal of A for every x
  in A.
* `New.inertiaAbove`: for a set S of primes of K, the union of the inertia groups in Gal(Ω/K) of all
  valuation subrings of Ω over a prime in S.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` and `Lib.ClassField.Places.LocalFields` for
sources.
-/

noncomputable section

namespace New

variable {G K R X : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R]
  (m N : ℕ) [NeZero m] [MulAction G X]
  (I : Set G) {M : DiscreteModule R G} (x : Z1 M.ρ) (V : DiscreteModule R Gal(Ω/K)) {v : FinPlace K}
  {B : ClosurePlace} (U : OpenNormalSubgroup G)

open _root_.NeZero _root_.NumberField _root_.Pointwise _root_.MulSemiringAction _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.QuotientGroup

/-! ### Inertia, places above `N` and cocycles -/

/-- A continuous 1-cocycle that vanishes on the inertia group and at a Frobenius element of a
place `B` above the prime `v`, whose residue field has `v.q` elements, vanishes on the
decomposition group of `B`. -/
lemma DiscreteModule.Z1.eq_zero_on_decompGroup {M : DiscreteModule R G} (x : Z1 M.ρ)
    {v : FinPlace K} {B : ClosurePlace} {φ : G} (h : IsPlaceOver B v) (hφ : IsFrob B v.q φ)
    (h_ine : ∀ g ∈ inertiaGroup G B, x.val g = 0) (h_frob : x.val φ = 0) :
    ∀ g ∈ decompGroup G B, x.val g = 0 := by
  obtain ⟨hx_cont, hx_mul⟩ := x.property
  -- the zeros of `x` form an open subgroup that contains inertia and `φ`
  exact h.decompGroup_le (U := cocycleKer M.ρ hx_mul) hφ
    (hx_cont.isOpen_preimage {0} (isOpen_discrete {0})) h_ine h_frob

/-! ### Selmer cocycles, `N`-units and split places -/

end New

/-!
## Places above N and infinity and the equivariant unit theorem

For an open normal subgroup `Q` of `G`, `New.IsLargeLevel.fixedSUnits N Q` is the group of `N`-units
of `Ω` fixed by `Q`, written additively, with its action of `G ⧸ Q`. The unit theorem is stated for
its product with `ℤ`: this summand shifts all the logarithms at infinity at once and makes up for
the `- 1` in Dirichlet's rank.
-/

section EquivariantUnits

open _root_.Quot _root_.NumberField _root_.Pointwise _root_.MulAction _root_.NumberField.InfinitePlace _root_.Units _root_.NumberField.Units _root_.GRHReadable.Matrix _root_.Matrix _root_.NeZero _root_.GRHReadable.Function _root_.Function _root_.Module _root_.Matrix.Module _root_.LinearMap _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal

namespace New

variable (G : Type)
  {K : Type} [Group G] [TopologicalSpace G] [Field K] [NumberField K] (N : ℕ) [NeZero N]

variable [Algebra K Ω] [MulSemiringAction G Ω] [IsProGalois G K Ω]

/-- Let the profinite group `G` act on `Ω` as the Galois group of `Ω` over the number field `K`,
let `N ≠ 0`, and let the valuation subring `A v` of `Ω` lie over `v` for each prime `v` of `K`.
Lift each prime `v` dividing `N` to `A v`, and each infinite place of `K` to a chosen infinite
place of `Ω` over it. The lifts lie in `PlaceAboveLevel N`: the valuation subrings of `Ω` in which
`N` has valuation below one, together with the infinite places of `Ω`. Then sending a place of `K`
above `N` or infinity to the orbit of its lift is a bijection onto the `G`-orbits of
`PlaceAboveLevel N`. -/
lemma PlaceAboveLevel.bijective_orbits (G : Type) {K : Type} [Group G] [TopologicalSpace G]
    [Field K] [NumberField K] (N : ℕ) [NeZero N] [Algebra K Ω] [MulSemiringAction G Ω]
    [IsProGalois G K Ω] {A : FinPlace K → ClosurePlace}
    (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v) :
    let liftFinite (v : {v : FinPlace K | (N : 𝓞 K) ∈ v.asIdeal}) :
        {B : ClosurePlace // B.valuation N < 1} :=
      ⟨A v, (hA v).valuation_natCast_lt_one_iff.mpr v.property⟩
    let liftInfinite : InfinitePlace K → InfinitePlace Ω := surjInv comap_surjective
    Bijective
      (Quotient.mk (orbitRel G (PlaceAboveLevel N)) ∘ Sum.map liftFinite liftInfinite) := by
  intro liftFinite liftInfinite
  have comap_lift (w : InfinitePlace K) : (liftInfinite w).comap (algebraMap K Ω) = w :=
    surjInv_eq comap_surjective w
  constructor
  · -- Injectivity: two places of `Ω` in one orbit lie over the same place of `K`.
    rintro (v | v) (w | w) h_eq
    · obtain ⟨g, hg⟩ := Quotient.exact h_eq
      have h_smul : g • A w = A v := congrArg Subtype.val (Sum.inl.inj hg)
      have h_over : IsPlaceOver (A v) (w : FinPlace K) := by
        rw [← h_smul]
        exact (hA w).smul g
      exact congrArg Sum.inl (Subtype.ext ((hA v).unique h_over))
    · obtain ⟨g, hg⟩ := Quotient.exact h_eq
      cases hg
    · obtain ⟨g, hg⟩ := Quotient.exact h_eq
      cases hg
    · obtain ⟨g, hg⟩ := Quotient.exact h_eq
      have h_smul : MulSemiringAction.toAlgEquiv K Ω g • liftInfinite w = liftInfinite v :=
        Sum.inr.inj hg
      have h_under :
          (liftInfinite w).comap (algebraMap K Ω) = (liftInfinite v).comap (algebraMap K Ω) :=
        InfinitePlace.mem_orbit_iff.1 ⟨MulSemiringAction.toAlgEquiv K Ω g, h_smul⟩
      rw [comap_lift, comap_lift] at h_under
      rw [h_under]
  · -- Surjectivity: `G` is transitive on the places of `Ω` over a given place of `K`.
    rintro ⟨⟨B, hB⟩ | u⟩
    · obtain ⟨v, hv⟩ : ∃ v : FinPlace K, IsPlaceOver B v :=
        exists_isPlaceOver_of_val_ne_one K out hB.ne
      obtain ⟨g, hg⟩ : ∃ g : G, g • B = A v := hv.exists_smul G (hA v)
      exact ⟨.inl ⟨v, hv.valuation_natCast_lt_one_iff.1 hB⟩,
        sound ⟨g, congrArg Sum.inl (Subtype.ext hg)⟩⟩
    · let w : InfinitePlace K := u.comap (algebraMap K Ω)
      obtain ⟨g, hg⟩ : ∃ g : G, MulSemiringAction.toAlgAut G K Ω g • u = liftInfinite w :=
        (toAlgAut_surjective G).exists.1 (mem_orbit_iff.2 (comap_lift w).symm)
      exact ⟨.inr w, sound ⟨g, congrArg Sum.inr hg⟩⟩

end New

end EquivariantUnits

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SplitPrimeReciprocity
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Cohomology end GRHReadable.New.Cohomology
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.DiscreteModule.trivialisedCocycles end GRHReadable.New.DiscreteModule.trivialisedCocycles
namespace GRHReadable.New.DiscreteUnits end GRHReadable.New.DiscreteUnits
namespace GRHReadable.New.QZ end GRHReadable.New.QZ
namespace GRHReadable.New.QZChar end GRHReadable.New.QZChar
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Trivialised cocycles and power residue relations at split primes

Let `G` act on a discrete module `V`. A trivialised cocycle is a pair `(f, z)` of a continuous map
`z : G → V` vanishing on `I` and a map `f : X → V` with `g • f x = f (g • x) + z g`; when `X` is
nonempty, `z` is then a cocycle. At split primes off `N`, the values of such cocycles on tame
generators `γ i` of inertia satisfy linear relations.

## Main definitions and results

* `New.DiscreteModule.trivialisedCocycles`: pairs `(f, z)` of a continuous `z : G → V` vanishing on
  `I` and `f : X → V` with `g • f x = f (g • x) + z g`; so `z` is the coboundary of `f x` on the
  stabiliser of `x`.
* `New.DiscreteModule.trivialisedCocycles.exists_mem_of_orbit_reps`,
  `New.DiscreteModule.trivialisedCocycles.corestrict_mem`: such pairs are built from data at one
  point per orbit, and by corestriction.
* `New.DiscreteModule.trivialisedCocycles.hasFewCocycles_of_isShortExact`: the bound `(#V) ^ k` for
  the number of such pairs (`New.DiscreteModule.HasFewCocycles`) passes from the ends of a short
  exact sequence to the middle term.
* `New.IsLargeLevel.SplitPlaces.exists_powerResidueSymbols` (as one conjunction,
  `power_residue_reciprocity`): the `m`-th power residue symbols of the `N`-units of the field of
  `U` give linear relations among these values when `V` is trivial on `U`. If the field of `U` is
  totally complex, solutions of the relations give such cocycles.

Notions from other files:
* `New.DiscreteModule R G`: an `R`-module `V` with the discrete topology and a continuous `R`-linear
  action `ρ` of `G`; `New.DiscreteModule.restrictTo` restricts the action to a subgroup.
* `New.Z1`: the `R`-module of continuous 1-cocycles of `ρ`, that is, of continuous maps
  `f : G → M` with `f (g * h) = f g + ρ g (f h)`.
* `New.IsLargeLevel.SplitPlaces`: Split places for `U`. The subgroup `U` fixes the `m`-th roots of
  unity, and `m` divides `N`.
* `New.IsLargeLevel.fixedSUnits`: The N-units of the fixed field of U; `fixedSUnitsRep` is the
  action of G / U on them.
* `New.IsTameGeneratorFor`: γ lies in the inertia group of A, and γy/y is the root of unity
  `New.rootPowHom Ω m 1` for some m-th root y of some uniformiser π of K for A.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

/-! ## Cocycles trivialised at places and corestriction -/

section TrivialisedCocycles

open _root_.GRHReadable.Function _root_.Function _root_.QuotientGroup _root_.MulAction _root_.Quotient _root_.QuotientGroup.Quotient _root_.MulAction.Quotient _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.GRHReadable.AddSubgroup _root_.AddSubgroup

namespace New.DiscreteModule

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (X : Type) [MulAction G X]
  (I : Set G) (V : DiscreteModule R G) {A B C : DiscreteModule R G} {ι : A.Hom B} {π : B.Hom C}

variable {X I V} in
/-- Membership in `New.DiscreteModule.trivialisedCocycles`, written out. -/
lemma mem_trivialisedCocycles {f : X → V} {z : G → V} :
    (f, z) ∈ V.trivialisedCocycles X I ↔
      Continuous z ∧ (∀ (g : G) (x : X), V.ρ g (f x) = f (g • x) + z g) ∧ ∀ g ∈ I, z g = 0 :=
  Iff.rfl

namespace trivialisedCocycles

/-- For a discrete `G`-module `V` over `R`, a `G`-set `X` and `I ⊆ G`, the trivialised cocycles
`V.trivialisedCocycles X I` are pairs of a map `f : X → V` and a continuous `z : G → V` vanishing on
`I`, with `g • f x = f (g • x) + z g` for all `g`, `x`. For a short exact sequence
`0 → A → B → C → 0` of discrete `G`-modules with maps `ι`, `π`, the number of trivialised cocycles
of `B` equals the number for `A` times the size of the image of the map `map X I π` that `π` induces
into those of `C`. -/
lemma card_eq_of_isShortExact (h_ses : A.IsShortExact ι π) :
    Nat.card (B.trivialisedCocycles X I) =
      Nat.card (A.trivialisedCocycles X I) * Nat.card (map X I π).range := by
  obtain ⟨hι_inj, hι_exact, -⟩ := h_ses
  -- The maps induced on trivialised cocycles are again injective and exact in the middle.
  have h_inj : Injective (map X I ι) := by simp [Injective, map, hι_inj.comp_left.eq_iff]
  have h_exact : Exact (map X I ι) (map X I π) := by
    rintro ⟨⟨f, z⟩, h_cont, h_triv, h_zero⟩
    constructor
    · -- Choose preimages pointwise; the injective map `ι` reflects the three conditions.
      intro h_ker
      obtain ⟨hf_zero, hz_zero⟩ : π ∘ f = 0 ∧ π ∘ z = 0 :=
        Prod.ext_iff.mp (Subtype.ext_iff.mp h_ker)
      choose f' hf' using fun y : X ↦ (hι_exact (f y)).mp (congrFun hf_zero y)
      choose z' hz' using fun g : G ↦ (hι_exact (z g)).mp (congrFun hz_zero g)
      obtain rfl : ι ∘ f' = f := funext hf'
      obtain rfl : ι ∘ z' = z := funext hz'
      refine ⟨⟨(f', z'), ?_, fun g y ↦ hι_inj ?_, fun g hg ↦ hι_inj ?_⟩, rfl⟩
      · simpa [comp_def, leftInverse_invFun hι_inj _] using
          (continuous_of_discreteTopology (f := invFun ι)).comp h_cont
      · simpa [ι.isIntertwining] using h_triv g y
      · simpa using h_zero g hg
    · rintro ⟨p, hp⟩
      rw [← hp]
      ext y <;> exact hι_exact.apply_apply_eq_zero _
  rw [← card_top, card_eq_mul_of_exact _ _ h_inj h_exact]
  simp

variable {X I V} {k : ℕ}

/-- Let the points `x i` represent the orbits of `G` on `X`, and let `z` be a cocycle that vanishes
on `I`. If `m i` trivialises `z` on the stabiliser of `x i` for each `i`, then `z` has a
trivialisation `f` on all of `X` with `f (x i) = m i`. -/
lemma exists_mem_of_orbit_reps {κ : Sort*} {x : κ → X}
    (hx : Bijective (Quotient.mk (orbitRel G X) ∘ x)) {z : G → V} (hz : z ∈ Z1 V.ρ)
    (hI : ∀ g ∈ I, z g = 0) (m : κ → V)
    (h_stab : ∀ (i : κ) (g : G), g • x i = x i → z g = V.ρ g (m i) - m i) :
    ∃ f : X → V, (f, z) ∈ V.trivialisedCocycles X I ∧ ∀ i : κ, f (x i) = m i := by
  -- Write each point as `y = s y • x (i y)` and transport: `f y = s y • m (i y) - z (s y)`.
  obtain ⟨hz_cont, hz_cocycle⟩ : Continuous z ∧ ∀ g h : G, z (g * h) = z g + V.ρ g (z h) := hz
  have index_unique (i j : κ) (g : G) (hg : g • x j = x i) : i = j := hx.injective (sound ⟨g, hg⟩)
  have exists_rep (y : X) : ∃ i : κ, ∃ g : G, g • x i = y :=
    (hx.surjective ⟦y⟧).imp fun i hi ↦ Quotient.exact hi.symm
  -- The value `a • m j - z a` depends only on the point `a • x j`.
  have h_well (j : κ) (a b : G) (hab : a • x j = b • x j) :
      V.ρ a (m j) - z a = V.ρ b (m j) - z b := by
    have h_fixes : (b⁻¹ * a) • x j = x j := by rw [mul_smul, hab, inv_smul_smul]
    have h_cocycle : z a = z b + V.ρ b (z (b⁻¹ * a)) := by rw [← hz_cocycle, mul_inv_cancel_left]
    rw [h_cocycle, h_stab j _ h_fixes, map_sub, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel_left]
    abel
  obtain ⟨i, s, hs⟩ : ∃ (i : X → κ) (s : X → G), ∀ y : X, s y • x (i y) = y := by
    simpa only [Classical.skolem] using exists_rep
  refine ⟨fun y ↦ V.ρ (s y) (m (i y)) - z (s y),
    mem_trivialisedCocycles.mpr ⟨hz_cont, fun g y ↦ ?_, hI⟩, fun j ↦ ?_⟩
  · have h_point : (g * s y) • x (i y) = g • y := by rw [mul_smul, hs]
    have h_index : i (g • y) = i y := index_unique _ _ ((s (g • y))⁻¹ * (g * s y)) <| by
      rw [mul_smul, h_point, inv_smul_eq_iff, hs]
    have h_same_point : s (g • y) • x (i y) = (g * s y) • x (i y) := by rw [h_point, ← h_index, hs]
    have h_value : V.ρ (s (g • y)) (m (i y)) - z (s (g • y)) =
        V.ρ (g * s y) (m (i y)) - z (g * s y) := h_well (i y) _ _ h_same_point
    simp only [h_index, h_value, hz_cocycle, map_mul, map_sub, Module.End.mul_apply]
    abel
  · have h_index : j = i (x j) := index_unique _ _ (s (x j)) (hs _)
    have h_fix : s (x j) • x j = x j := by simpa only [← h_index] using hs (x j)
    simp only [← h_index, h_stab j _ h_fix, sub_sub_cancel]

/-- Corestriction. Let `P` be an open subgroup of finite index that contains `I`, let `I` be
stable under conjugation, and let `(f, c)` be a trivialised cocycle for `P` and `I`.
With `s x = x.out` the chosen representative of the coset `x ∈ G / P`, the pair of
`y ↦ ∑ x, s x • f ((s x)⁻¹ • y)` and `g ↦ ∑ x, s x • c ((s x)⁻¹ * g * s (g⁻¹ • x))`
is a trivialised cocycle for `G` and `I`. -/
lemma corestrict_mem [IsTopologicalGroup G] (P : OpenSubgroup G) [Fintype (G ⧸ P.toSubgroup)]
    (hI : ∀ g ∈ I, g ∈ P ∧ ∀ s : G, s⁻¹ * g * s ∈ I)
    {f : X → V} {c : P.toSubgroup → V}
    (h_mem : (f, c) ∈ (V.restrictTo P).trivialisedCocycles X (Subtype.val ⁻¹' I)) :
    (fun y : X ↦ ∑ x : G ⧸ P.toSubgroup, V.ρ x.out (f (x.out⁻¹ • y)),
      fun g : G ↦ ∑ x : G ⧸ P.toSubgroup, V.ρ x.out
        (c ⟨x.out⁻¹ * g * (g⁻¹ • x).out, out_inv_mul_mul_out_mem P.toSubgroup g x⟩)) ∈
      V.trivialisedCocycles X I := by
  obtain ⟨h_cont, h_triv, h_zero⟩ :
      Continuous c ∧
        (∀ (u : P.toSubgroup) (y : X), (V.restrictTo P).ρ u (f y) = f (u • y) + c u) ∧
        ∀ u ∈ Subtype.val ⁻¹' I, c u = 0 :=
    mem_trivialisedCocycles.mp h_mem
  have hI_le (g : G) (hg : g ∈ I) : g ∈ P := (hI g hg).left
  have hI_conj (g : G) (hg : g ∈ I) (s : G) : s⁻¹ * g * s ∈ I := (hI g hg).right s
  refine mem_trivialisedCocycles.mpr ⟨?_, fun g y ↦ ?_, fun g hg ↦ ?_⟩
  · fun_prop
  · -- Match the term of the coset `g⁻¹ • x` on the left with the term of `x` on the right.
    simp only [map_sum, ← Finset.sum_add_distrib]
    refine (Fintype.sum_equiv (toPerm g⁻¹) _ _ fun x ↦ ?_).symm
    -- The trivialisation of `c` for `u = (s x)⁻¹ * g * s (g⁻¹ • x)` in `P`, moved by `s x`.
    have h_term : V.ρ (x.out⁻¹ * g * (g⁻¹ • x).out) (f ((g⁻¹ • x).out⁻¹ • y)) =
        f (x.out⁻¹ • g • y) +
          c ⟨x.out⁻¹ * g * (g⁻¹ • x).out, out_inv_mul_mul_out_mem P.toSubgroup g x⟩ := by
      have h_point : (x.out⁻¹ * g * (g⁻¹ • x).out) • (g⁻¹ • x).out⁻¹ • y = x.out⁻¹ • g • y := by
        simp [mul_smul]
      rw [← h_point]
      exact h_triv ⟨x.out⁻¹ * g * (g⁻¹ • x).out, out_inv_mul_mul_out_mem P.toSubgroup g x⟩
        ((g⁻¹ • x).out⁻¹ • y)
    rw [← map_add, ← h_term, ← Module.End.mul_apply, ← map_mul, mul_assoc,
      mul_inv_cancel_left, map_mul, Module.End.mul_apply, toPerm_apply]
  · -- All conjugates of `g` lie in `I`, hence in `P`: `g` fixes every coset and each term is `0`.
    have h_fix (x : G ⧸ P.toSubgroup) : g⁻¹ • x = x := by
      induction x using QuotientGroup.induction_on with
      | H s => simpa [QuotientGroup.eq] using hI_le _ (hI_conj g hg s)
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h_mem_I : x.out⁻¹ * g * (g⁻¹ • x).out ∈ I := by
      simpa [h_fix] using hI_conj g hg x.out
    have h_value :
        c ⟨x.out⁻¹ * g * (g⁻¹ • x).out, out_inv_mul_mul_out_mem P.toSubgroup g x⟩ = 0 :=
      h_zero _ h_mem_I
    rw [h_value, map_zero]

end trivialisedCocycles

end New.DiscreteModule

end TrivialisedCocycles

/-!
## Power residue relations among values on inertia at split primes

Fix primes `s.v i` off `N` with places `s.valuationSubring i` of `Ω`, Frobenii `s.φ i` in the open
normal subgroup `U` of `G = Gal(Ω/K)`, and tame generators `γ i` of inertia at
`s.valuationSubring i`. We describe the values `z (γ i)` of cocycles `z` that are trivialised above
`N` and infinity and vanish on the inertia `I` at all other primes off `N`.

`New.DiscreteUnits Ω` is `Ωˣ` written additively (as the discrete module `unitsModule G`;
`(unitsModule G).H0` is its `G`-invariants, and `ofBase` maps the units of the fixed field onto
them), so `m • r = y` means `r ^ m = y`, `unitsRep g r - r` is `g r / r`, and `New.rootPowHom Ω m a`
is `ζ ^ a` for a fixed primitive `m`-th root of unity `ζ`, and `cyclotomicCharMod Ω m g` is the
`c : ZMod m` with `g ζ = ζ ^ c`.
-/

namespace New

variable {G K R : Type} [Group G] [TopologicalSpace G] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction G Ω] [IsProGalois G K Ω] [CommRing R] {m N : ℕ} [NeZero m]
  {ι : Type} {U : OpenNormalSubgroup G} {A : ClosurePlace} {v : FinPlace K}
  {V : DiscreteModule R G} [Module (ZMod m) V]
  {I : Set G} (s : IsLargeLevel.SplitPlaces m N I U ι)

open _root_.NumberField _root_.GRHReadable.New.DiscreteModule _root_.GRHReadable.New.DiscreteModule.trivialisedCocycles _root_.GRHReadable.New.Cohomology _root_.GRHReadable.New.DiscreteUnits _root_.NeZero _root_.GRHReadable.Subgroup _root_.Subgroup _root_.QuotientGroup _root_.NumberField.InfinitePlace _root_.GRHReadable.New.QZChar _root_.GRHReadable.New.QZ _root_.ZModModule

attribute [local instance low] Fintype.ofFinite

omit [IsProGalois G K Ω] in
/-- Let `G` act on `Ω` as the Galois group of `Ω` over a field `L`. An element `g` of `G` that fixes
an infinite place `u` of `Ω` is `1` or a complex conjugation. -/
lemma eq_one_or_isComplexConj {L : Type} [Field L] [Algebra L Ω] [hG : IsProGalois G L Ω]
    {g : G} {u : InfinitePlace Ω} (h_smul : MulSemiringAction.toAlgAut G ℚ Ω g • u = u) :
    g = 1 ∨ IsComplexConj g := by
  -- `g` fixes the embedding that defines `u`, or conjugates it
  have h_stab : MulSemiringAction.toAlgAut G ℚ Ω g ∈
      MulAction.stabilizer Gal(Ω/ℚ) (InfinitePlace.mk u.embedding) := by
    rwa [MulAction.mem_stabilizer_iff, u.mk_embedding]
  obtain h_fix | h_conj := (mem_stabilizer_mk_iff u.embedding _).mp h_stab
  · -- `g` acts trivially on `Ω`, and the action is faithful
    exact .inl (hG.faithful.eq_of_smul_eq_smul (by simpa [AlgEquiv.ext_iff] using h_fix))
  · exact .inr ⟨u.embedding, h_conj.eq⟩

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.CocycleCounts
attribute [-instance] _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.AutChar.apply_det_ratEmbed _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_onHom _root_.GRHReadable.New.G.coe_det _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.det_snd _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.Grading.mem_unipotent _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reduction _root_.GRHReadable.New.Modulus.primAddChar_reduction _root_.GRHReadable.New.Modulus.reduction_algebraMap _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.ratMap_mul_toAdele _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.WeilData.baseChange_upsilonU1 _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detFin _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.det_atPlace _root_.GRHReadable.New.det_fst _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.finVec_zero _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pairChar_apply _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.ratCoordMatrix_stdSpace _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_homSigns _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.DiscreteModule.trivialisedCocycles end GRHReadable.New.DiscreteModule.trivialisedCocycles
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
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

/-! ## The count for modules with a central scalar -/

section GreenbergWilesBound

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.GRHReadable.Nat _root_.Nat _root_.Set.Nat _root_.GRHReadable.New.DiscreteModule _root_.GRHReadable.New.DiscreteModule.trivialisedCocycles _root_.Quotient _root_.Set.Quotient _root_.GRHReadable.Subgroup _root_.Subgroup _root_.commutatorElement

attribute [local instance low] Fintype.ofFinite

/-- The exact count over an open subgroup `B` of `G = Gal(Ω/K)` that contains `U` and `z`. Let `K`
be totally complex, let `S` be split places for `l`, and let `z` fix the `l`-th roots of unity.
Suppose (`hfix`) that for every `x` fixed by the Frobenii `S.φ i` with `l • x` an `N`-unit fixed
by `U`, every `g` fixing `l • x` fixes `z x - x`. Let `U ≤ Q` in `B`, with `Q` fixing the `l`-th
roots of unity, and let `W` be a `B`-module that is finite, killed by `l`, fixed by `Q`, with
`z - 1` injective, and projective over `B/Q` in Higman's sense. Then `W` has exactly
`#W ^ (#(ι × G/B) + 1)` trivialised cocycles. -/
private lemma New.IsLargeLevel.SplitPlaces.card_trivialised_restrict_of_isHigmanProjective
    {K R ι : Type} [Field K] [EmbeddedNumberField K] [CommRing R] {l N : ℕ} [Fact l.Prime]
    [NeZero N] {I : Set Gal(Ω/K)} [Fintype ι] [IsTotallyComplex K]
    {U : OpenNormalSubgroup Gal(Ω/K)} (S : SplitPlaces l N I U ι) {z : Gal(Ω/K)}
    (hz : (cyclotomicCharMod Ω l z).1 = (1 : ℕ))
    (hfix : ∀ x : DiscreteUnits Ω, l • x ∈ fixedSUnits N U → (∀ i : ι, unitsRep (S.φ i) x = x) →
      ∀ g : Gal(Ω/K), unitsRep g (l • x) = l • x →
        unitsRep g (unitsRep z x - 1 • x) = unitsRep z x - 1 • x)
    {B : OpenSubgroup Gal(Ω/K)} (hUB : U.toOpenSubgroup.toSubgroup ≤ B) (hzB : z ∈ B)
    (Q : OpenNormalSubgroup B.toSubgroup) (hUQ : U.toOpenSubgroup.toSubgroup.subgroupOf B ≤ Q)
    (hQ : ∀ g ∈ Q, cyclotomicCharMod Ω l g = 1) {W : DiscreteModule R B.toSubgroup}
    (hW : W.FiniteKilledFixedInj l Q ⟨z, hzB⟩ 1)
    (hhig : W.IsHigmanProjective Q.toOpenSubgroup.toSubgroup) :
    W.HasFewCocycles (PlaceAboveLevel N) ((↑) ⁻¹' I) (Fintype.card (ι × Gal(Ω/K) ⧸ B.1) + 1) ∧
      Nat.card (W.trivialisedCocycles (PlaceAboveLevel N) ((↑) ⁻¹' I)) =
        Nat.card W ^ (Fintype.card (ι × Gal(Ω/K) ⧸ B.1) + 1) := by
  classical
  -- With `1` among the coset representatives, the `S.φ i` are among the Frobenii over `B`.
  let S' := S.liftToSubgroup B Q hUB hUQ hQ (update out ⟦1⟧ 1) (by clear * -; grind [out_eq'])
  refine (S'.card_trivialised_of_isHigmanProjective hW hhig fun x hx hφ g ↦ ?_).imp_right
    fun heq ↦ heq hz (isTotallyComplex_of_algebra K _)
  -- `using!`: the Frobenius of `S'` at `(i, ⟦1⟧)` is `S.φ i` only after unfolding `liftToSubgroup`.
  have hφ_S (i : ι) : unitsRep (S.φ i) x = x := by simpa [S', liftToSubgroup] using! hφ ⟨i, ⟦1⟧⟩
  -- `l • x` is an `N`-unit fixed by `U`, as it is one fixed by `Q ≥ U`.
  have hx_U : l • x ∈ fixedSUnits N U := ⟨hx.1, fun u ↦ hx.2 ⟨⟨u, hUB u.2⟩, hUQ u.2⟩⟩
  exact hfix x hx_U hφ_S g (hx.2 g)

/-- The exact count for modules killed by `l`. Let `S`, `z` and `hfix` be as in
`card_trivialised_restrict_of_isHigmanProjective`, with `z` central modulo `U` and fixing the `l`-th
roots of unity, and let `K` be totally complex. Suppose that for every short exact sequence
`W₁ → W → W₂` of `G`-modules, with `W` finite, killed by `l`, fixed by `U` and with `z - 1`
injective, the induced map on trivialised cocycles of `W` and `W₂` is onto. Then every such `W` has
exactly `#W ^ (#ι + 1)` trivialised cocycles: the ratio of the two counts is multiplicative, and `1`
on projective modules. -/
private lemma New.IsLargeLevel.SplitPlaces.card_trivialised_eq_of_map_range_eq_top
    {K R ι : Type} [Field K] [EmbeddedNumberField K] [CommRing R] {l N : ℕ} [Fact l.Prime]
    [NeZero N] {I : Set Gal(Ω/K)} [Fintype ι] [IsTotallyComplex K]
    {U : OpenNormalSubgroup Gal(Ω/K)} (S : SplitPlaces l N I U ι) {z : Gal(Ω/K)}
    (hz : (cyclotomicCharMod Ω l z).1 = (1 : ℕ))
    (hcentral : ∀ g : Gal(Ω/K), ⁅z, g⁆ ∈ U)
    (hfix : ∀ x : DiscreteUnits Ω, l • x ∈ fixedSUnits N U → (∀ i : ι, unitsRep (S.φ i) x = x) →
      ∀ g : Gal(Ω/K), unitsRep g (l • x) = l • x →
        unitsRep g (unitsRep z x - 1 • x) = unitsRep z x - 1 • x)
    (hlift : ∀ {W₁ W W₂ : DiscreteModule R Gal(Ω/K)} {j : W₁.Hom W} {π : W.Hom W₂},
      IsShortExact j π → W.FiniteKilledFixedInj l U z 1 → (map (PlaceAboveLevel N) I π).range = ⊤)
    (W : DiscreteModule R Gal(Ω/K)) (hW : W.FiniteKilledFixedInj l U z 1) :
    Nat.card (W.trivialisedCocycles (PlaceAboveLevel N) I) = Nat.card W ^ (Fintype.card ι + 1) := by
  let ratio (X : DiscreteModule R Gal(Ω/K)) (_ : X.FiniteKilledFixedInj l U z 1) : ℚ≥0 :=
    Nat.card (X.trivialisedCocycles (PlaceAboveLevel N) I) / (Nat.card X ^ (Fintype.card ι + 1) : ℕ)
  have hone : ratio W hW = 1 := by
    refine IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective R l U ratio hcentral
      (fun hses hX ↦ ?_)
      hW fun hX hhig ↦ ?_
    · simp [ratio, mul_pow, hses.card_eq_card_mul_card, mul_div_mul_comm,
      card_eq_of_isShortExact _ I hses,
        hlift hses hX]
    · -- The count for a projective module is exact.
      have hX_finite : Finite _ := hX.finite
      simp [ratio, S.card_trivialisedCocycles_eq_of_isHigmanProjective hX hhig
        (fun x hx hφ g ↦ hfix x hx hφ g (hx.2 g)) hz]
  exact cast_injective (eq_of_div_eq_one hone)

/-- A trivialised cocycle `p = (trivialisation, cocycle)` is determined by its trivialisation. -/
private lemma New.DiscreteModule.trivialisedCocycles.fst_injective {R G X : Type} [CommRing R]
    [Group G] [TopologicalSpace G] [MulAction G X] [Nonempty X] {I : Set G}
    (W : DiscreteModule R G) :
    Injective fun p : W.trivialisedCocycles X I ↦ (p : (X → W) × (G → W)).fst := by
  rintro ⟨⟨f, c⟩, -, h_triv, -⟩ ⟨⟨f', c'⟩, -, h_triv', -⟩ (rfl : f = f')
  obtain ⟨y⟩ : Nonempty X := inferInstance
  have h_cocycle (g : G) : c g = c' g := add_left_cancel ((h_triv g y).symm.trans (h_triv' g y))
  exact Subtype.ext (Prod.ext rfl (funext h_cocycle))

/-- Lifting from an upper bound that projective modules attain. Let `l` be prime, `U` open normal in
the compact group `G`, and `z` central modulo `U`. Consider the modules `F` that are finite, killed
by `l`, fixed by `U` and on which `ρ z - 1` is injective. Suppose each has between one and `#F ^ k`
trivialised cocycles, and those projective over `G ⧸ U` in Higman's sense have at least `#F ^ k`.
Then along a short exact sequence `W₁ → W → W₂` with `W` such a module, every trivialised cocycle
of `W₂` lifts to `W`. -/
private lemma New.DiscreteModule.trivialisedCocycles.map_range_eq_top_of_hasFewCocycles
    {R G X : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MulAction G X] {I : Set G} {l k : ℕ} [Fact l.Prime]
    {U : OpenNormalSubgroup G} {z : G} (hcentral : ∀ g : G, ⁅z, g⁆ ∈ U)
    (h_upper : ∀ F : DiscreteModule R G,
      F.FiniteKilledFixedInj l U z 1 → F.HasFewCocycles X I k)
    (h_proj : ∀ F : DiscreteModule R G, F.FiniteKilledFixedInj l U z 1 → F.IsHigmanProjective U →
      Nat.card F ^ k ≤ Nat.card (F.trivialisedCocycles X I))
    {W₁ W W₂ : DiscreteModule R G} {j : W₁.Hom W} {π : W.Hom W₂} (hses : IsShortExact j π)
    (hW : W.FiniteKilledFixedInj l U z 1) :
    (map X I π).range = ⊤ := by
  classical
  -- If the count is maximal for `B`, cocycles lift and the count is maximal for the submodule `A`.
  have h_squeeze {A B C : DiscreteModule R G} {u : A.Hom B} {v : B.Hom C}
      (h_exact : IsShortExact u v) (hB : B.FiniteKilledFixedInj l U z 1)
      (h_max : Nat.card B ^ k ≤ Nat.card (B.trivialisedCocycles X I)) :
      (map X I v).range = ⊤ ∧ Nat.card A ^ k ≤ Nat.card (A.trivialisedCocycles X I) :=
    (hasFewCocycles_of_isShortExact h_exact (h_upper A (hB.left_of_isShortExact h_exact))
      (h_upper C (hB.right_of_isShortExact h_exact))).right h_max
  -- Embed `W` by constants in the module `F` of functions on a quotient of `G ⧸ U` that
  -- `exists_diagonalPermModule_isHigmanProjective` provides; it is projective, as the indicator of
  -- `1` has trace one.
  obtain ⟨Z, hZ_normal, hperm⟩ := exists_diagonalPermModule_isHigmanProjective R l U hcentral
  let Y : Type := (G ⧸ (U : Subgroup G)) ⧸ Z
  let F : DiscreteModule R G := W.diagonalPermModule U Z Y
  have hF : F.FiniteKilledFixedInj l U z 1 := (hperm hW Y).left
  have hF_proj : F.IsHigmanProjective U :=
    (hperm hW Y).right (Pi.single 1 1) fun y ↦ by simp [inv_mul_eq_one, Pi.single_apply]
  let const : W.Hom F := ⟨LinearMap.const, fun _ ↦ rfl⟩
  obtain ⟨-, -, h_mkQ_surj⟩ := isShortExact_submodule _ _ const.range.2
  have hW_max : Nat.card W ^ k ≤ Nat.card (W.trivialisedCocycles X I) :=
    (h_squeeze (u := const) ⟨const_injective, const.1.exact_map_mkQ_range, h_mkQ_surj⟩ hF
      (h_proj F hF hF_proj)).right
  exact (h_squeeze hses hW hW_max).left

/-- Lifting by corestriction. Let `B` be an open subgroup of finite index prime to `l` that contains
the conjugation-stable set `I`. Let `π : W → W₂` be onto, with `I` fixing `W` and `l` killing `W₂`,
and let `πB` be `π` as a map of `B`-modules. If every trivialised cocycle of `W₂` for `B` lifts to
`W`, then so does every trivialised cocycle of `W₂` for `G`. -/
private lemma New.DiscreteModule.trivialisedCocycles.map_range_eq_top_of_restrictTo
    {R G X : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G X] [Nonempty X] {I : Set G} {B : OpenSubgroup G} [Fintype (G ⧸ B.toSubgroup)]
    (hI : ∀ g ∈ I, g ∈ B ∧ ∀ t : G, t⁻¹ * g * t ∈ I) {l : ℕ} (hcop : l.Coprime B.toSubgroup.index)
    {W W₂ : DiscreteModule R G} {π : W.Hom W₂} (hπ_surj : Surjective π)
    (h_fix : ∀ g ∈ I, ∀ m : W, W.ρ g m = m) (h_kill : ∀ u : W₂, l • u = 0)
    {πB : (W.restrictTo B).Hom (W₂.restrictTo B)} (hπB : ∀ m : W, πB m = π m)
    (h_lift : (map X ((↑) ⁻¹' I) πB).range = ⊤) :
    (map X I π).range = ⊤ := by
  refine (map X I π).range_eq_top.mpr fun ⟨⟨f, x⟩, hx_cont, hfx, hxI⟩ ↦ ?_
  -- Lift the restriction of `(f, x)` to a trivialised cocycle `(q, c)` of `W` for `B`.
  have h_res : (f, x ∘ (↑)) ∈ (W₂.restrictTo B).trivialisedCocycles X ((↑) ⁻¹' I) :=
    ⟨by fun_prop, fun g ↦ hfx g, fun g ↦ hxI g⟩
  obtain ⟨⟨⟨q, c⟩, hq⟩, hπq⟩ := (map X ((↑) ⁻¹' I) πB).range_eq_top.mp h_lift ⟨_, h_res⟩
  have hπq_apply (y : X) : π (q y) = f y :=
    (hπB (q y)).symm.trans (congrFun (congrArg Prod.fst (Subtype.ext_iff.mp hπq)) y)
  -- The corestriction of `(q, c)` maps to `i • f + ∑ x δ`, with `i` the index of `B`; remove the
  -- constant `∑ x δ = π m` and invert `i` modulo `l`.
  obtain ⟨m, hm⟩ : ∃ m : W, π m = ∑ δ : G ⧸ B.toSubgroup, x δ.out := hπ_surj _
  have h_const : (fun _ : X ↦ m, fun g : G ↦ W.ρ g m - m) ∈ W.trivialisedCocycles X I :=
    ⟨by fun_prop, by simp, fun g hg ↦ sub_eq_zero.mpr (h_fix g hg m)⟩
  obtain ⟨a, b, hab⟩ : IsCoprime (l : ℤ) B.toSubgroup.index := hcop.isCoprime
  have h_invert (y : X) : b • B.toSubgroup.index • f y = f y := by
    simpa [add_smul, mul_smul, h_kill] using congrArg (· • f y) hab
  -- The trivialisation determines the cocycle, so only first components need be compared.
  refine ⟨⟨_, zsmul_mem (sub_mem (corestrict_mem B hI hq) h_const) b⟩, fst_injective W₂ ?_⟩
  simpa [trivialisedCocycles.map, π.isIntertwining, hπq_apply, hfx, hm, index, funext_iff,
    Finset.sum_add_distrib] using h_invert

open _root_.OpenSubgroup in
/-- Let `P` be an open subgroup of index prime to `l` that contains all commutators `⁅z, g⁆`. Then
some open subgroup `B ≥ P` normalises `P` and contains `z`, and both the index of `P` in `B` and the
index of `B` are prime to `l`. -/
private lemma OpenSubgroup.exists_le_normal_mem_coprime_index {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (P : OpenSubgroup G) {l : ℕ}
    (hcop : l.Coprime P.toSubgroup.index) {z : G} (hcentral : ∀ g : G, ⁅z, g⁆ ∈ P) :
    ∃ B : OpenSubgroup G,
      P ≤ B ∧
      (P.toSubgroup.subgroupOf B).Normal ∧
      z ∈ B ∧
      l.Coprime (P.toSubgroup.subgroupOf B).index ∧
      l.Coprime B.toSubgroup.index := by
  -- Take the normaliser of `P`.
  let B : OpenSubgroup G := ⟨_, isOpen_mono P.toSubgroup.le_normalizer P.isOpen⟩
  have hz (g : G) : g ∈ P ↔ z * g * z⁻¹ ∈ P := by
    rw [show z * g * z⁻¹ = ⁅z, g⁆ * g by simp [commutatorElement_def],
      mul_mem_cancel_left (hcentral g)]
  have hcop_mul : l.Coprime (P.toSubgroup.relIndex B * B.toSubgroup.index) := by
    rwa [relIndex_mul_index le_normalizer]
  exact ⟨B, le_normalizer, normal_in_normalizer, hz, coprime_mul_iff_right.mp hcop_mul⟩

/-- Let `K` be totally complex and `r ≠ 0`, and let `s` be split places for `U` indexed by the
finite type `ι`, at levels `l ^ r` and `N`: distinct primes prime to `N` with Frobenii `s.φ i` in
`U`, where `I` is the union of the inertia groups above the other primes prime to `N`. Let `V` be
finite, killed by `l ^ r`, fixed by `U`, with `ρ(z) − 1` injective; let `z` have `l`-adic cyclotomic
character `1` and all `⁅z, g⁆` in `U`; and let `U` fix every `x ∈ Ωˣ` that the Frobenii `s.φ i` fix
and whose `l ^ r`-th power is an `N`-unit of the field of `U`. Then `V` has at least one and at most
`#V ^ (#ι + 1)` cocycles trivialised at the places above `N` and infinity (`PlaceAboveLevel N`) and
on `I`.

This is only an upper bound in the spirit of the Greenberg–Wiles formula: it counts trivialised
cocycles over a totally complex field, given such an element `z`, and its statement involves no dual
Selmer group. -/
theorem New.IsLargeLevel.SplitPlaces.hasFewCocycles_of_central {K R ι : Type} [Field K]
    [EmbeddedNumberField K] [CommRing R] {l r N : ℕ} [Fact l.Prime] [NeZero N] {I : Set Gal(Ω/K)}
    {V : DiscreteModule R Gal(Ω/K)} [Fintype ι] [IsTotallyComplex K]
    {U : OpenNormalSubgroup Gal(Ω/K)} (s : SplitPlaces (l ^ r) N I U ι) (hr : r ≠ 0) {z : Gal(Ω/K)}
    (hV : V.FiniteKilledFixedInj (l ^ r) U z 1) (hcyc : cyclotomicChar Ω l z = 1)
    (hcentral : ∀ g : Gal(Ω/K), ⁅z, g⁆ ∈ U) (hdetect : s.FrobeniiDetectRoots) :
    V.HasFewCocycles (PlaceAboveLevel N) I (Fintype.card ι + 1) := by
  classical
  -- Over a group `B` normalising an `l`-Sylow group `P/U` the count of trivialised cocycles of a
  -- module killed by `l` is squeezed to its maximum, so they lift along exact sequences, over `B`
  -- and by corestriction over the whole group. The count is then multiplicative, hence exact by
  -- `IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective`; finally `V` is filtered by modules
  -- killed by `l`.
  have hlr : l ∣ l ^ r := dvd_pow_self l hr
  have hz : (cyclotomicCharMod Ω l z).1 = (1 : ℕ) :=
    cyclotomicCharMod_eq_of_dvd hlr (by simp [cyclotomicCharMod_prime_pow_eq, hcyc])
  obtain ⟨P, hUP, hcop : l.Coprime P.1.index, hP : ∀ g ∈ P, ∃ k, g ^ l ^ k ∈ U⟩ :=
    exists_open_sylow l U
  have hfix (x : DiscreteUnits Ω) (hx : l • x ∈ fixedSUnits N U)
      (hφ : ∀ i : ι, unitsRep (s.φ i) x = x) :
      ∀ g : Gal(Ω/K), unitsRep g (l • x) = l • x →
        unitsRep g (unitsRep z x - 1 • x) = unitsRep z x - 1 • x :=
    s.fixes_sub_of_frobeniiDetectRoots hlr hdetect hz hcentral x hx hφ
  -- The split places serve for `l` in place of `l ^ r`.
  let S : SplitPlaces l N I U ι :=
    { s with
      dvd_level := hlr.trans s.dvd_level,
      cyclotomicCharMod_eq_one g hg := cyclotomicCharMod_eq_one_of_dvd hlr
        (s.cyclotomicCharMod_eq_one g hg) }
  -- An open subgroup `B` normalises `P` and contains `z`, whose commutators lie in `U ≤ P`.
  obtain ⟨B, hPB, hnormal, hzB, hcopP, hcopB⟩ : ∃ B : OpenSubgroup Gal(Ω/K), P ≤ B ∧
      (P.1.subgroupOf B).Normal ∧ z ∈ B ∧
      l.Coprime (P.1.subgroupOf B).index ∧ l.Coprime B.1.index :=
    P.exists_le_normal_mem_coprime_index hcop fun g ↦ hUP (hcentral g)
  have hUB : (U : Subgroup Gal(Ω/K)) ≤ B := hUP.trans hPB
  -- The data over the fixed field of `B`, where each split place has one place above it for each
  -- coset of `B`.
  let U' : OpenNormalSubgroup B.1 := ⟨U.1.comap _ (by fun_prop), U.2.subgroupOf B⟩
  let I' : Set B.1 := (↑) ⁻¹' I
  let z' : B.1 := ⟨z, hzB⟩
  let k := Fintype.card (ι × Gal(Ω/K) ⧸ B.1) + 1
  -- Upper bound: filter by `P`-invariants; modules fixed by `P` are projective over `B/P`, whose
  -- order is prime to `l`.
  have hupper : ∀ (W : DiscreteModule R B.1) (_ : W.FiniteKilledFixedInj l U' z' 1),
      W.HasFewCocycles (PlaceAboveLevel N) I' k := by
    refine devissage_induction l.pow_one (P.1.subgroupOf B) U' (fun g ↦ hP g) (fun W _ hW ↦ ?_)
      fun hses _ h₁ h₂ ↦ (hasFewCocycles_of_isShortExact hses h₁ h₂).1
    have h_finite_index : Finite (B.1 ⧸ P.1.subgroupOf B) :=
      (P.1.subgroupOf B).quotient_finite_of_isOpen P.2.preimage_val
    refine (S.card_trivialised_restrict_of_isHigmanProjective hz hfix hUB hzB
      ⟨⟨_, P.2.preimage_val⟩, hnormal⟩ (fun g hg ↦ hUP hg) (fun g hg ↦ ?_) hW
      (hW.isHigmanProjective_of_coprime hcopP)).1
    -- A power `g ^ l ^ i` lies in `U`, and `t ^ l ^ i = t` in `ZMod l`.
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (g : Gal(Ω/K)) ^ l ^ i ∈ U := hP g hg
    show cyclotomicCharMod Ω l (g : Gal(Ω/K)) = 1
    simpa [← Units.val_eq_one] using S.cyclotomicCharMod_eq_one _ hi
  -- Modules that are projective over `B/U` attain the bound.
  have hproj (F : DiscreteModule R B.1) (hF : F.FiniteKilledFixedInj l U' z' 1)
      (hhig : F.IsHigmanProjective U') :
      Nat.card F ^ k ≤ Nat.card (F.trivialisedCocycles (PlaceAboveLevel N) I') := by
    have h_card : Nat.card (F.trivialisedCocycles (PlaceAboveLevel N) I') = Nat.card F ^ k :=
      (S.card_trivialised_restrict_of_isHigmanProjective hz hfix hUB hzB U' le_rfl
        (fun g ↦ S.cyclotomicCharMod_eq_one g) hF hhig).right
    exact h_card.ge
  -- So cocycles lift over `B`, hence by corestriction over the whole group.
  have hlift {W₁ W W₂ : DiscreteModule R Gal(Ω/K)} {j : W₁.Hom W} {π : W.Hom W₂}
      (hses : IsShortExact j π) (hW : W.FiniteKilledFixedInj l U z 1) :
      (map (PlaceAboveLevel N) I π).range = ⊤ := by
    have hWB : (W.restrictTo B).FiniteKilledFixedInj l U' z' 1 :=
      ⟨hW.finite, hW.nsmul_eq_zero, fun g hg ↦ hW.trivialOn g hg, hW.injective⟩
    have hI (g : Gal(Ω/K)) (hg : g ∈ I) : g ∈ B ∧ ∀ t : Gal(Ω/K), t⁻¹ * g * t ∈ I :=
      (s.mem_and_conj_mem g hg).imp_left fun hgU ↦ hUB hgU
    let πB : (W.restrictTo B).Hom (W₂.restrictTo B) := ⟨π.toLinearMap, fun g ↦ π.isIntertwining' g⟩
    have hliftB : (map (PlaceAboveLevel N) I' πB).range = ⊤ :=
      map_range_eq_top_of_hasFewCocycles (U := U') (z := z') (fun g ↦ hcentral g) hupper hproj
        (hses.restrictAlong _) hWB
    -- Corestriction from `B` to the whole group.
    have hsurj : Surjective π := hses.right.right
    have hI_fix (g : Gal(Ω/K)) (hg : g ∈ I) (m : W) : W.ρ g m = m :=
      hW.trivialOn g (s.mem_and_conj_mem g hg).left m
    have hkill : ∀ u : W₂, l • u = 0 := (hW.right_of_isShortExact hses).nsmul_eq_zero
    have hπB (m : W) : πB m = π m := rfl
    exact map_range_eq_top_of_restrictTo hI hcopB hsurj hI_fix hkill hπB hliftB
  -- Filter `V` by modules killed by `l`; for those the count is exact.
  refine devissage_induction rfl U U (fun g hg ↦ ⟨0, by simpa⟩) (fun W hW hW' ↦ ?_)
    (fun hses _ h₁ h₂ ↦ (hasFewCocycles_of_isShortExact hses h₁ h₂).1) V hV
  have h_count : Nat.card (W.trivialisedCocycles (PlaceAboveLevel N) I) =
      Nat.card W ^ (Fintype.card ι + 1) :=
    S.card_trivialised_eq_of_map_range_eq_top hz hcentral hfix hlift W hW'
  exact mem_of_eq_of_mem h_count ⟨by simp [hW.finite], le_rfl⟩

end GreenbergWilesBound
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SelmerRelations
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.IsLargeLevel end GRHReadable.New.IsLargeLevel
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations at split primes and their number (Greenberg–Wiles)

Relations are families of additive maps `n i` on `M` such that `∑ i, n i (x (γ i)) = 0` for all
Selmer cocycles `x`, with `γ i` elements at auxiliary split primes. They take the place of the dual
Selmer group.

* `New.selmerZ1.card_mul_pow_le`: a bound for trivialised cocycles gives a bound for Selmer
  cocycles.
* `New.selmerZ1.exists_splitPlaces_frob_mem_coset`, `New.selmerZ1.exists_three_values`: split primes
  with Frobenius elements in given cosets, and trivialised cocycles with given values at them.
* `New.selmerZ1.card_relations_ge`: a lower bound for the number of relations.

Notions from other files:
* `New.DiscreteUnits`: The multiplicative group Ω^×, written additively. Here Ω is an algebraic
  closure of ℚ that contains each `EmbeddedNumberField` K, and a `ClosurePlace` is a finite place of
  Ω.
* `New.unitsRep`: the ℤ-linear representation of `G` on Ω^× (written additively) coming from the
  action of `G` on the field Ω by ring automorphisms.
* `New.DiscreteModule`: A discrete Γ-module over R: an R-module with the discrete topology and a
  continuous R-linear action of the topological group Γ.
* `New.IsLargeLevel.fixedSUnits`: The N-units of the fixed field of U: the N-units of Ω that are
  fixed by U.
* `New.IsLargeLevel.SplitPlaces`: Split places for `U`: distinct primes `s.v i` not dividing `N`,
  each with a Frobenius element `s.φ i` in `U`, where `U` fixes the `m`-th roots of unity and
  `m ∣ N`. The set `I` is the union of the inertia groups over the other primes not dividing `N`.
* `New.DiscreteModule.trivialisedCocycles`: pairs of f : X → V and continuous z : G → V vanishing on
  I, with g f(g⁻¹x) = f(x) + z(g) for all g, x. Here X is `New.PlaceAboveLevel q`, the places of Ω
  above q and infinity.

## Relation to the literature

Known; see `Lib.ClassField.GreenbergWiles.CocycleCounts` for sources.
-/

namespace New.selmerZ1

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.QuotientGroup _root_.NumberField.InfinitePlace _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.GRHReadable.New.IsLargeLevel _root_.Submodule _root_.Filter _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.Pi _root_.Finset.Pi _root_.NeZero
variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]
  {M : DiscreteModule R Gal(Ω/K)} {S : Finset (FinPlace K)} {A : FinPlace K → ClosurePlace}

/-- Let `N` lie in every prime of `S`, let `A v` lie over `v`, let complex conjugations act
trivially on `M`, and let `y` be a Selmer cocycle (`selmerZ1`) that may ramify at the split primes
of `s` and is, for each prime `v` dividing `N`, the coboundary of `a v` on the decomposition group
of `A v`. Then `y` vanishes on the set `I` of `s` and is trivialised above `N` and infinity by a map
with the values `a w` at the chosen places over the primes dividing `N` and the infinite places
`w`. -/
lemma exists_trivialisation_of_mem (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v)
    {L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M)}
    (hcM : ∀ {c : Gal(Ω/K)}, IsComplexConj c → M.ρ c = 1) {m N : ℕ} [NeZero m] [NeZero N]
    {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)} {ι : Type} (s : SplitPlaces m N I U ι)
    (hT : ∀ v ∈ S, ↑N ∈ v.1) {y : Gal(Ω/K) → M} (hy : y ∈ selmerZ1 M S A L (range s.v))
    (a : {v : FinPlace K | (N : 𝓞 K) ∈ v.1} ⊕ InfinitePlace K → M)
    (h_dec : ∀ (v : FinPlace K) (hv : ↑N ∈ v.1), ∀ g ∈ decompGroup Gal(Ω/K) (A v),
      y g = M.ρ g (a (.inl ⟨v, hv⟩)) - a (.inl ⟨v, hv⟩)) :
    ∃ f : PlaceAboveLevel N → M, (f, y) ∈ M.trivialisedCocycles (PlaceAboveLevel N) I ∧
      ∀ i : ↑{v : FinPlace K | ↑N ∈ v.asIdeal} ⊕ InfinitePlace K, f (Sum.map
        (fun v : {v : FinPlace K | (N : 𝓞 K) ∈ v.1} ↦
          ⟨A v, (hA v).valuation_natCast_lt_one_iff.mpr v.2⟩)
        (surjInv (comap_surjective (k := K))) i) = a i := by
  obtain ⟨⟨h_coc, h_unr⟩, -, h_real⟩ := hy
  refine trivialisedCocycles.exists_mem_of_orbit_reps (PlaceAboveLevel.bijective_orbits _ N hA)
    h_coc (I := I) (fun g hg ↦ ?_) a ?_
  · obtain ⟨v, hv⟩ := (s.mem_inertia_iff g).1 hg
    exact h_unr g ⟨v, by grind⟩
  rintro (⟨v, hv⟩ | w) g h_fix
  · exact h_dec v hv g (congrArg Subtype.val (Sum.inl.inj h_fix))
  -- The stabiliser of an infinite place holds only `1` and a complex conjugation.
  rcases eq_one_or_isComplexConj (Sum.inr.inj h_fix) with rfl | hc
  · have h_one : y 1 = 0 := by simpa using h_coc.2 1 1
    simp [h_one]
  · have h_conj : y g = 0 := h_real g hc
    simp [h_conj, hcM hc]

/-- Selmer cocycles against trivialised cocycles. Let the discrete module `M` be unramified outside
`S`, let complex conjugations act trivially on it, let `A v` lie over `v`, and let `L v` contain
the local coboundaries for `v ∈ S`. If `N` lies in every prime of `S` and there are at most `#M ^ k`
cocycles that vanish on `I` and are trivialised above `N` and infinity, then the number of Selmer
cocycles that may ramify at the split primes of `s`, times `#M ^ (#S + #(infinite places of K))`,
is at most `#M ^ k * ∏ v ∈ S, #Z_v`. Here `M` is finite, `Z_v` is the group of the local cocycles in
`L v`, and the Selmer cocycles (`selmerZ1`) are those in `L v` at `v ∈ S` that vanish at complex
conjugations and on inertia outside `S` and the split primes.

It replaces part of the Greenberg–Wiles formula: an upper bound on Selmer cocycles only, with no
dual Selmer group. -/
theorem card_mul_pow_le (hu : ∀ g ∈ inertiaAbove (S : Set (FinPlace K))ᶜ, M.ρ g = 1)
    (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v)
    (L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M))
    (hL : ∀ v ∈ S, (coboundaryMap (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ).range ≤ L v)
    (hcM : ∀ {c : Gal(Ω/K)}, IsComplexConj c → M.ρ c = 1) {m : ℕ} [NeZero m] [Finite M]
    {k N : ℕ} {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)}
    {ι : Type} [NeZero N] (s : SplitPlaces m N I U ι)
    (hk : M.HasFewCocycles (PlaceAboveLevel N) I k) (hT : ∀ v ∈ S, ↑N ∈ v.1) :
    Nat.card (selmerZ1 M S A L (range s.v)) * Nat.card M ^ (#S + card (InfinitePlace K)) ≤
      Nat.card M ^ k *
        ∏ v ∈ S, Nat.card ↥(L v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ) := by
  -- Let `T` be the primes dividing `N`. A Selmer cocycle `y` with a vector `a w` for each place `w`
  -- in `T` or at infinity is sent by `F` to local data of `y - coboundaryMap M.ρ (a v)`, `v ∈ T`.
  -- The kernel of `F` embeds in the trivialised cocycles, and the quotient by it in the target of
  -- `F`.
  let Y : Submodule R (Gal(Ω/K) → M) := selmerZ1 M S A L (range s.v)
  let J (v : FinPlace K) : Submodule R (decompGroup Gal(Ω/K) (A v) → M) :=
    L v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ
  let T : Set (FinPlace K) := {v : FinPlace K | ↑N ∈ v.1}
  have : Finite T := finite_natCast_mem N
  obtain ⟨h_pos, h_few⟩ := hk
  have : Finite (M.trivialisedCocycles (PlaceAboveLevel N) I) := (Nat.card_pos_iff.1 h_pos).2
  choose frob h_frob using fun v : FinPlace K ↦ (hA v).exists_isFrob Gal(Ω/K)
  have h_coc (y : Y) : y.1 ∈ Z1 M.ρ := y.2.1.1
  have h_loc (y : Y) (v : FinPlace K) (hv : v ∈ S) :
      (fun g : decompGroup Gal(Ω/K) (A v) ↦ y.1 g) ∈ J v :=
    ⟨y.2.2.1 v hv, (h_coc y).1.comp continuous_subtype_val, fun g h ↦ (h_coc y).2 g h⟩
  have h_cob (v : FinPlace K) (hv : v ∈ S) (a : M) :
      coboundaryMap (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ a ∈ J v :=
    ⟨hL v hv ⟨a, rfl⟩, ((M.restrictTo _).coboundary a).2⟩
  have h_unr (y : Y) : ∀ g ∈ inertiaAbove (S ∪ range s.v)ᶜ, y.1 g = 0 := y.2.1.2
  -- The local data: the restriction in `J v` for `v ∈ S`, the value at a Frobenius for `v ∈ T \ S`.
  let F : Y × (T ⊕ InfinitePlace K → M) →+ (∀ v : S, J v) × (↥(T \ S) → M) :=
    .mk' (fun (y, a) ↦
      (fun ⟨v, hv⟩ ↦ ⟨_, sub_mem (h_loc y v hv) (h_cob v hv (a (.inl ⟨v, hT v hv⟩)))⟩,
        fun v ↦ (y - coboundaryMap M.ρ (a (.inl ⟨v, v.2.1⟩))) (frob v)))
      fun p p' ↦ by ext <;> simp [add_sub_add_comm]
  -- In the kernel, `y` is the coboundary of `a v` on the decomposition group at each `v ∈ T`.
  have h_dec (y : Y) (a : T ⊕ InfinitePlace K → M) (h : F (y, a) = 0) (v : FinPlace K)
      (hv : v ∈ T) (g : Gal(Ω/K)) (hg : g ∈ decompGroup Gal(Ω/K) (A v)) :
      y.1 g = M.ρ g (a (.inl ⟨v, hv⟩)) - a (.inl ⟨v, hv⟩) := by
    rw [← sub_eq_zero]
    by_cases hS : v ∈ S
    · exact congrFun (congrArg Subtype.val (congrFun (congrArg Prod.fst h) ⟨v, hS⟩)) ⟨g, hg⟩
    -- Off `S`, the difference is a cocycle that vanishes on inertia and at the Frobenius `frob v`.
    let z : Z1 M.ρ := ⟨y, h_coc y⟩ - M.coboundary (a (.inl ⟨v, hv⟩))
    have hz_frob : z.1 (frob v) = 0 := congrFun (congrArg Prod.snd h) ⟨v, hv, hS⟩
    have hz_inertia : ∀ τ ∈ inertiaGroup Gal(Ω/K) (A v), z.1 τ = 0 := by
      intro τ hτ
      have h_not : v ∉ ↑S ∪ range s.v := by
        clear h
        grind [s.level_notMem]
      have hy_τ : y.1 τ = 0 := h_unr y τ ⟨v, h_not, A v, hA v, hτ⟩
      simp [z, hy_τ, hu τ ⟨v, hS, A v, hA v, hτ⟩]
    exact Z1.eq_zero_on_decompGroup z (hA v) (h_frob v) hz_inertia hz_frob g hg
  -- So the vectors `a w` extend to a trivialisation of `y` at all places of `Ω` above them.
  choose f hf h_val using fun x : F.ker ↦
    exists_trivialisation_of_mem hA hcM s hT x.1.1.2 x.1.2 (h_dec x.1.1 x.1.2 x.2)
  -- The trivialisation determines `y` and all the vectors `a w`.
  have h_inj : Injective fun x : F.ker ↦
      (⟨(f x, x.1.1.1), hf x⟩ : M.trivialisedCocycles (PlaceAboveLevel N) I) := by
    intro x x' h
    obtain ⟨h_f, h_y⟩ : f x = f x' ∧ x.1.1.1 = x'.1.1.1 := Prod.mk.inj (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext (Subtype.ext h_y) (funext fun i ↦ by rw [← h_val, h_f, h_val]))
  have h_ker : Nat.card F.ker ≤ Nat.card M ^ k :=
    (Nat.card_le_card_of_injective _ h_inj).trans h_few
  have : ∀ v : FinPlace K, Finite (J v) := fun v ↦
    .inter_of_right (((hA v).isLocalGalois_and_residueCard_eq_and_isUniformiser _).1.finite_Z1
      (M.restrictTo _)) _
  have h_index : F.ker.index ≤ Nat.card ((∀ v : S, J v) × (↥(T \ S) → M)) :=
    (AddSubgroup.index_ker F).trans_le F.range.card_le_card_addGroup
  have h_count : Nat.card (Y × (T ⊕ InfinitePlace K → M)) ≤
      Nat.card M ^ k * Nat.card ((∀ v : S, J v) × (↥(T \ S) → M)) :=
    F.ker.card_mul_index.ge.trans (mul_le_mul' h_ker h_index)
  -- As `#T = #(T \ S) + #S`, the factor `#M ^ #(T \ S)` cancels from both sides.
  have h_split : (T \ ↑S).ncard + #S = T.ncard := by
    simpa using ncard_sdiff_add_ncard_of_subset (t := T) hT
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (Nat.card_pos (α := M)) (T \ ↑S).ncard)
  calc
    _ = Nat.card Y * Nat.card M ^ (T.ncard + card (InfinitePlace K)) := by rw [← h_split]; ring
    _ ≤ Nat.card M ^ k * ((∏ v ∈ S, Nat.card (J v)) * Nat.card M ^ (T \ ↑S).ncard) := by
      simpa [Nat.card_fun, Nat.card_pi, ← S.prod_attach] using h_count
    _ = _ := by ring

/-- Counting relations. Here `s` gives distinct primes `s.v i` of `K` not dividing `q`, each with a
place above it whose Frobenius lies in `U`; `U` fixes the `m`-th roots of unity, `m ∣ q`, and `I` is
the union of inertia groups above the other primes not dividing `q`. Let `M` be unramified outside
`S`, let complex conjugations act trivially on `M`, let `A v` lie over `v`, and let `L v` contain
the local coboundaries for `v ∈ S`. Assume that `q` lies in every prime of `S`, that at most
`#M ^ (#ι + 1)` cocycles zero on `I` are trivialised above `q` and infinity, and that the Selmer
cocycles without extra ramification lie among those that may ramify at the `s.v i` and vanish at all
`γ i`. Then the number of families `n` of maps into `QZ` (ℚ/ℤ) with `∑ i, n i (x (γ i)) = 0` for all
Selmer cocycles `x` that may ramify at the `s.v i`, times `#M` and the orders of the groups of local
cocycles in `L v`, `v ∈ S`, is at least `#M ^ (#S + #(infinite places of K))` times the number of
Selmer cocycles without extra ramification. -/
lemma card_relations_ge (hu : ∀ g ∈ inertiaAbove (S : Set (FinPlace K))ᶜ, M.ρ g = 1)
    (hA : ∀ v : FinPlace K, IsPlaceOver (A v) v)
    (L : ∀ v : FinPlace K, Submodule R (decompGroup Gal(Ω/K) (A v) → M))
    (hL : ∀ v ∈ S, (coboundaryMap (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ).range ≤ L v)
    (hcM : ∀ {c : Gal(Ω/K)}, IsComplexConj c → M.ρ c = 1) {m : ℕ} [NeZero m] [Finite M]
    {q : ℕ} {U : OpenNormalSubgroup Gal(Ω/K)} {I : Set Gal(Ω/K)}
    {ι : Type} [NeZero q] [Fintype ι] (s : SplitPlaces m q I U ι) (γ : ι → Gal(Ω/K))
    (hS : ∀ v ∈ S, ↑q ∈ v.1) (h_few : M.HasFewCocycles (PlaceAboveLevel q) I (card ι + 1))
    (h_le : selmerZ1 M S A L ∅ ≤ selmerZ1 M S A L (range s.v))
    (h_zero : ∀ x ∈ selmerZ1 M S A L ∅, ∀ i : ι, x (γ i) = 0) :
    Nat.card (selmerZ1 M S A L ∅) * Nat.card M ^ (#S + card (InfinitePlace K)) ≤
      Nat.card {n : ι → M →+ QZ | ∀ x ∈ selmerZ1 M S A L (range s.v), ∑ i : ι, n i (x (γ i)) = 0} *
        Nat.card M *
        ∏ v ∈ S, Nat.card ↥(L v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ) := by
  -- The relations form the annihilator of `Z` under the pairing `(x, n) ↦ ∑ i, n i (x (γ i))`,
  -- whose left kernel contains `selmerZ1 M S A L ∅`. Counting the annihilator gives `perp`, and
  -- `card_mul_pow_le` bounds `#Z` because there are few trivialised cocycles.
  let pair : (Gal(Ω/K) → M) →+ (ι → M →+ QZ) →+ QZ :=
    ∑ i : ι, (evalAddMonoidHom _ i).flip.comp (evalAddMonoidHom _ (γ i))
  set Z : AddSubgroup (Gal(Ω/K) → M) := (selmerZ1 M S A L (range s.v)).toAddSubgroup
  set ann : ℕ :=
    Nat.card {n : ι → M →+ QZ | ∀ x ∈ selmerZ1 M S A L (range s.v), ∑ i, n i (x (γ i)) = 0}
  set loc : ℕ := ∏ v ∈ S, Nat.card ↥(L v ⊓ Z1 (M.restrictTo (decompGroup Gal(Ω/K) (A v))).ρ)
  have ker_ge : Nat.card (selmerZ1 M S A L ∅) ≤ Nat.card ↥(pair.ker ⊓ Z) := by
    have ker_finite : (↑(pair.ker ⊓ Z) : Set (Gal(Ω/K) → M)).Finite :=
      (finite_unramified_cocycles M (S.finite_toSet.union (finite_range s.v))).subset
        fun _ ⟨_, h_unr, _⟩ ↦ h_unr
    refine Nat.card_mono (s := selmerZ1 M S A L ∅) ker_finite fun x hx ↦ ⟨?_, h_le hx⟩
    ext
    simp [pair, h_zero x hx]
  have perp : ann * Nat.card Z = Nat.card M ^ card ι * Nat.card ↥(pair.ker ⊓ Z) := by
    have ann_eq : ann = Nat.card (pairingAnnihilator pair Z) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun n ↦ by
        simp [pair, Z, pairingAnnihilator, ← SetLike.mem_coe, AddSubgroup.coe_copy])
    rw [ann_eq, card_pairingAnnihilator_mul_card pair (.refl _) Z]
    simp [Nat.card_pi]
  have Z_le : Nat.card Z * Nat.card M ^ (#S + card (InfinitePlace K)) ≤
      Nat.card M ^ (card ι + 1) * loc := card_mul_pow_le hu hA L hL hcM s h_few hS
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (Nat.card_pos (α := M)) (card ι))
  calc
    Nat.card M ^ card ι *
          (Nat.card (selmerZ1 M S A L ∅) * Nat.card M ^ (#S + card (InfinitePlace K)))
      ≤ ann * (Nat.card Z * Nat.card M ^ (#S + card (InfinitePlace K))) := by
        rw [← mul_assoc, ← mul_assoc, perp]
        gcongr
    _ ≤ ann * (Nat.card M ^ (card ι + 1) * loc) := by gcongr
    _ = Nat.card M ^ card ι * (ann * Nat.card M * loc) := by ring

end New.selmerZ1
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.Relations
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.finite_torsionBy _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.DiscreteModule end GRHReadable.New.DiscreteModule
namespace GRHReadable.New.IsLargeLevel end GRHReadable.New.IsLargeLevel
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Relations at split primes

Let `M` be a discrete Galois module with local conditions at a finite set `S` of primes; `Z(P)`
(`cocycles P`) is the group of cocycles allowed at each prime of `S`, zero at complex conjugations,
unramified outside `S ∪ P`. A relation is a function on an open normal subgroup `U` with values in
the dual of `M` that has the properties of the restriction of a dual cocycle, among them the
reciprocity law at primes that are split for `U`. The module of relations takes the place of the
dual Selmer group: at a split prime where the relation `y` is unramified, `y(φ)(z(γ))` is the local
pairing of `y` with a cocycle `z`.

* `New.SplitPrime`, `New.RelationSetting`: split primes, and the module with its local conditions.
* `New.RelationSetting.relations`: the relations off a finite set `T`; there are finitely many if
  `M` is finite.
* `New.RelationSetting.exists_splitPlaces_forall_exists_mem_relations`: one family of split primes
  gives relations at all split primes.
* `New.RelationSetting.exists_card_cocycles_le`: a lower bound for the number of relations.

Notions from other files:
* `New.IsLargeLevel.SplitPlaces`: a family `s` of distinct primes `s.v i` prime to a level `q`, with
  Frobenius elements `s.φ i` in `U` at places `s.valuationSubring i` above `s.v i`; inertia at the
  primes prime to `q` lies in `U`, and `I` is the union of the inertia groups above those primes not
  in the family. Its property `FrobeniiDetectRoots` says that an `m`-th root of a `q`-unit of the
  field of `U` that all `s.φ i` fix is fixed by `U`.
* `New.IsLargeLevel.fixedSUnits q U`: the `q`-units of the field of `U`; `New.unitsRep` is the
  Galois action on `Ωˣ`, written additively.
* `New.cyclotomicCharMod`: the cyclotomic character modulo `m`.

## Relation to the literature

Part of a known result: Greenberg–Wiles formula, as a lower bound for the dual side. See
`Lib.ClassField.GreenbergWiles.CocycleCounts`. Source: Darmon, Diamond, Taylor, Fermat's Last
Theorem, Theorem 2.19; the case that is used is proved here.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DiscreteModule _root_.Fintype _root_.commutatorElement

variable {K R : Type} [Field K] [EmbeddedNumberField K] [CommRing R]

namespace RelationSetting

variable {M : DiscreteModule R Gal(Ω/K)} {m : ℕ} [NeZero m] (D : RelationSetting M m)

lemma cocycles_mono : Monotone D.cocycles := fun _ _ hP _ ⟨⟨hz_cocycle, hz_unram⟩, hz_local⟩ ↦
  ⟨⟨hz_cocycle, fun τ ⟨v, hv, hτ⟩ ↦
    hz_unram τ ⟨v, fun h ↦ hv (Set.union_subset_union_right _ hP h), hτ⟩⟩, hz_local⟩

section Family

open _root_.GRHReadable.New.IsLargeLevel _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- Let the primes of `S` divide `q`. A cocycle in `Z(P)` vanishes at a tame generator at the split
prime `s.v i` when `s.v i ∉ P`, since it is unramified there. -/
lemma apply_eq_zero_of_notMem (hS : ∀ v ∈ D.localPrimes, ↑q ∈ v.asIdeal) {I : Set Gal(Ω/K)}
    {J : Type} (s : SplitPlaces m q I D.subgroup J) {i : J} {γ : Gal(Ω/K)}
    (hγ : IsTameGeneratorFor (K := K) m (s.valuationSubring i) γ) {P : Set (FinPlace K)}
    {z : Gal(Ω/K) → M} (hz : z ∈ D.cocycles P) (hi : s.v i ∉ P) : z γ = 0 := by
  obtain ⟨⟨-, hz_unram⟩, -⟩ := hz
  obtain ⟨hγ_inertia, -⟩ := hγ
  have hi_notMem_S : s.v i ∉ D.localPrimes := fun h ↦ s.level_notMem i (hS _ h)
  exact hz_unram γ
    ⟨s.v i, not_or_intro hi_notMem_S hi, s.valuationSubring i, s.isPlaceOver i, hγ_inertia⟩

end Family

/-- A case of the formula of Greenberg and Wiles (Darmon–Diamond–Taylor, Theorem 2.19), giving only
a lower bound. Let `K` be totally complex, `M` finite and killed by `ℓ ^ r` with `r ≠ 0`, and let
`σ` fix the `ℓ`-power roots of unity, be central modulo `U` and fix no nonzero element of `M`. If
`p` can be avoided, there is a finite set `T ⊇ S` of primes not dividing `p` with `#Z(∅) · #M ^
(#S + r₂) ≤ #(relations off T) · #M · ∏_{v ∈ S} #A_v`, where `A_v` (`localCocycles v`) is the group
of allowed local cocycles at `v` and `r₂` is the number of infinite places. The factor `#M` comes
from the `#M` coboundaries, which are the dual cocycles vanishing on `U`. -/
theorem exists_card_cocycles_le {ℓ r : ℕ} [Fact ℓ.Prime] [IsTotallyComplex K] [Finite M]
    (D : RelationSetting M (ℓ ^ r)) (hr : r ≠ 0) {σ : Gal(Ω/K)} (hσ_cyc : cyclotomicChar Ω ℓ σ = 1)
    (hσ_comm : ∀ g : Gal(Ω/K), ⁅σ, g⁆ ∈ D.subgroup) (hσ_fix : ∀ a : M, M.ρ σ a = a → a = 0)
    {p : ℕ} [NeZero p] (hp : D.Avoids p) :
    ∃ T : Finset (FinPlace K), D.localPrimes ⊆ T ∧ (∀ v ∈ T, ↑p ∉ v.asIdeal) ∧
      Nat.card (D.cocycles ∅) * Nat.card M ^ (#D.localPrimes + card (InfinitePlace K)) ≤
        Nat.card (D.relations T) * Nat.card M * ∏ v ∈ D.localPrimes,
          Nat.card (D.localCocycles v) := by
  obtain ⟨q, _, ι, _, I, s, γ, T, hS, hST, hTp, h_detect, hγ, h_forms⟩ :=
    D.exists_splitPlaces_forall_exists_mem_relations hp
  refine ⟨T, hST, hTp, ?_⟩
  -- There are few trivialised cocycles, hence many forms that kill the values at the `γ i`.
  have h_inj : Injective ⇑(M.ρ σ - ((1 : ℕ) : Module.End R M)) :=
    (injective_iff_map_eq_zero _).2 fun a ha ↦ hσ_fix a (by simpa [sub_eq_zero] using ha)
  have h_few : M.HasFewCocycles (PlaceAboveLevel q) I (card ι + 1) :=
    s.hasFewCocycles_of_central hr ⟨inferInstance, D.nsmul_eq_zero, D.apply_eq_of_mem, h_inj⟩
      hσ_cyc hσ_comm h_detect
  let F : Set (ι → M →+ QZ) := {ν | ∀ z ∈ D.cocycles (Set.range s.v), ∑ i, ν i (z (γ i)) = 0}
  have h_count : Nat.card (D.cocycles ∅) * Nat.card M ^ (#D.localPrimes + card (InfinitePlace K)) ≤
      Nat.card F * Nat.card M * ∏ v ∈ D.localPrimes, Nat.card (D.localCocycles v) :=
    selmerZ1.card_relations_ge D.unramified D.isPlaceOver D.allowed D.coboundary_le
      D.ρ_eq_one_of_isComplexConj s γ hS h_few (D.cocycles_mono (Set.empty_subset _))
      fun z hz i ↦ D.apply_eq_zero_of_notMem hS s (hγ i) hz (Set.notMem_empty _)
  -- Every form is the restriction of a relation to the Frobenius elements.
  have h_le : Nat.card F ≤ Nat.card (D.relations T) := by
    choose y hy y_val using fun ν : F ↦ h_forms ν.1 ν.2
    refine Nat.card_le_card_of_injective (fun ν : F ↦ ⟨y ν, hy ν⟩) fun ν ν' h ↦
      Subtype.ext (funext fun i ↦ ?_)
    rw [← y_val ν i, ← y_val ν' i, Subtype.mk.inj h]
  exact h_count.trans (by gcongr)

end RelationSetting

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.CoefficientRings
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instLinearOrderIdealOFlat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Period.FrobGal.galAct _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.actOFlat _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraAinfWittCFlat _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAlgebraPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instAlgebraWittVector_solutions _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharPResidueFieldOFlat _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulAinfWittCFlat _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFaithfulSMulPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteAinfSpanInsertSetSingletonXi _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgClosedCFlat _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instMulSemiringActionCFlat _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instPerfectRingMultiplicativeOfModuleNNRat_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulCommClassPadicIntOfIsScalarTowerOfSMulDistribClassAinf _root_.GRHReadable.New.Period.instSMulCommClassPadicIntWittVector_solutions _root_.GRHReadable.New.Period.instSMulDistribClassAinfWittCFlat _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpOfFrobGal _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAwayOCCastPadicComplex _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactNotIsUnitOCCast _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAbsIntegrallyClosedOC _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAdicCompleteOCSpanSingletonSetCast _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instMulSemiringActionGpOC _root_.GRHReadable.New.instNonemptyWeylIndex _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.OC.coe_smul _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.epsPow_one _root_.GRHReadable.New.Period.frobEnd_algebraMap _root_.GRHReadable.New.Period.frobEnd_tau _root_.GRHReadable.New.Period.frobEnd_teichmuller _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.Period.not_p_dvd_xi _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.smul_frobEnd _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.Period.theta_iterate_frobEnd_mu _root_.GRHReadable.New.Period.theta_smul _root_.GRHReadable.New.Period.theta_tau_ne_zero _root_.GRHReadable.New.Period.theta_teichmuller _root_.GRHReadable.New.Period.theta_xi _root_.GRHReadable.New.Period.untilt_epsTilt _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coefficient rings of ℓ-adic lattices, and length versus cardinality of modules

The coefficient rings over which ℓ-adic lattices are taken, and, for modules over an ℓ-adic
integer ring, a comparison of length with cardinality.

* `New.card_eq_pow_length`: over an ℓ-adic integer ring R with residue field k, a module of finite
  length has #k ^ length elements.
* `New.length_le_of_card_le`, `New.length_le_of_card_dvd`: an inequality of cardinalities (the
  smaller module being finite) or a divisibility of cardinalities gives an inequality of lengths.
* `New.CoeffRing ℓ`: the rings of integers O of finite Galois extensions of ℚ_ℓ inside ℚ̄_ℓ. Each is
  a finite ℤ_ℓ-module, compact, and a discrete valuation ring with divisibility read from the norm
  (`New.CoeffRing.dvd_iff_norm_le`).
* `New.CoeffRing.eventually_mem`: an element of norm at most 1 lies in all sufficiently large
  coefficient rings. That the rings are directed by inclusion is an instance.

Three imported notions occur in the statements:

* `New.ThePrime ℓ`: the class saying that ℓ is prime, which fixes the prime ℓ in scope;
* `New.DVR O`: O is an integral domain and a discrete valuation ring;
* `New.PadicIntegerRing R ℓ`: R is a discrete valuation ring of characteristic 0, finite and free
  over ℤ_ℓ, with finite quotients by nonzero ideals.
-/

-- These instances on subalgebras get priority 10, so that other instances are tried first.
open _root_.Subalgebra in
attribute [instance 10] instSMulSubtypeMem instMulActionSubtypeMem moduleLeft
  instDistribMulActionSubtypeMem instSMulWithZeroSubtypeMem instMulActionWithZeroSubtypeMem

namespace New

open _root_.PadicInt _root_.IsDiscreteValuationRing _root_.NeZero _root_.IsLocalRing _root_.Module _root_.IntermediateField _root_.minpoly _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.GRHReadable.Nat _root_.Nat

variable {R : Type*} (ℓ : ℕ) [ThePrime ℓ] {X Y : Type} [CommRing R]

/-- Let R be an ℓ-adic integer ring (`New.PadicIntegerRing R ℓ`: a discrete valuation ring of
characteristic 0, finite and free over ℤ_ℓ, with finite quotients by nonzero ideals) with residue
field k. An R-module X of finite length has #k ^ length X elements. -/
lemma card_eq_pow_length [PadicIntegerRing R ℓ] [AddCommGroup X] [Module R X]
    (hX : length R X < ⊤) :
    Nat.card X = Nat.card (ResidueField R) ^ (length R X).lift hX := by
  -- induction on a composition series: each simple quotient is a copy of the residue field
  induction length_ne_top_iff.1 hX.ne with
  | of_subsingleton => simp [card_unique]
  | @of_simple_quotient M _ _ N h_simple hN ih =>
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 h_simple
    obtain rfl : I = IsLocalRing.maximalIdeal R := eq_maximalIdeal hI
    have h_card : Nat.card (M ⧸ N) = Nat.card (ResidueField R) := card_congr e.toEquiv
    have h_length : length R M = length R N + 1 := by
      rw [length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
        (LinearMap.exact_subtype_mkQ N), length_eq_one R (M ⧸ N)]
    -- #M = #(M ⧸ N) * #N, and the induction hypothesis gives #N
    rw [N.card_eq_card_quotient_mul_card, h_card, ih (length_ne_top_iff.2 hN).lt_top]
    simp [h_length, pow_succ, mul_comm]

/-- The residue field of an ℓ-adic integer ring R is finite: it is the quotient of R by a nonzero
ideal. -/
lemma PadicIntegerRing.finite_residueField [PadicIntegerRing R ℓ] : Finite (ResidueField R) :=
  Ring.HasFiniteQuotients.finiteQuotient (not_a_field R)

/-- Let R be an ℓ-adic integer ring, and let X and Y be R-modules. If X is finite and #X ≤ #Y, then
length X ≤ length Y. The inequality forces Y to be finite too, since `Nat.card X` is positive and
`Nat.card` is 0 for an infinite type. -/
lemma length_le_of_card_le [PadicIntegerRing R ℓ] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [Finite X] (h_card : Nat.card X ≤ Nat.card Y) :
    length R X ≤ length R Y := by
  have : Finite (ResidueField R) := PadicIntegerRing.finite_residueField ℓ
  have : Finite Y := Nat.finite_of_card_ne_zero (Nat.card_pos.trans_le h_card).ne'
  have hX : length R X < ⊤ := length_ne_top.lt_top
  have hY : length R Y < ⊤ := length_ne_top.lt_top
  -- both cardinalities are powers of the size of the residue field: compare the exponents
  have h_exponent : (length R X).lift hX ≤ (length R Y).lift hY := by
    rwa [card_eq_pow_length ℓ hX, card_eq_pow_length ℓ hY,
      pow_le_pow_iff_right₀ Finite.one_lt_card] at h_card
  simpa using h_exponent

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.SelmerData
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.coe_toIntQpBar _root_.GRHReadable.New.CoeffRing.normLength_natCast_mul _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.isUnit_iff_residueAt_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_letterProj _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.Hom.wittMap_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.frobEUnit_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.inr_smul _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.letterOp_pow_mk _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.valueAt_zero _root_.GRHReadable.New.Lift.KummerChart.Letter.stepBack _root_.GRHReadable.New.Lift.KummerChart.coord₀_one _root_.GRHReadable.New.Lift.KummerChart.frobE_ne_zero _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.phiInvToBdR_eq_zero_iff _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Selmer.ofGalPlus_toGalPlus _root_.GRHReadable.New.Selmer.toGalPlus_mem_cyclotomicKerPlus_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.ellVal_ell _root_.GRHReadable.New.ellVal_pow _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isHeckeFunction_basicDoubleCoset _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOrZero_eq_zero _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

namespace SelmerDatum

open _root_.IsDiscreteValuationRing _root_.Module _root_.Matrix.Module

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n)

lemma isUnit_ζ_sub_one : IsUnit (T.ζ - 1) :=
  isUnit_of_mul_isUnit_right (x := T.ζ + 1)
    (by simpa [sq, mul_self_sub_one] using T.isUnit_sq_sub_one)

/-- Let `T` be a Selmer datum and `w ∣ ℓ` a place. The restrictions to the decomposition group at
`w` of the cocycles for `T.ρ` with values in `(O / a) ^ n` that obey the local conditions
`T.localRelations` form a module of length at most `rk (T.Z w) · len (O / a)`. -/
lemma length_localCocycles_le_finrank_mul (a : O) (w : placesDividing E ℓ) :
    length O (localCocycles T.ρ T.localRelations (placeOver w.1) (QuotSpan a)) ≤
      finrank O (T.Z w) * length O (QuotSpan a) := by
  have : Module.Finite O (T.Z w) := T.finite_Z w
  have : Nonempty n := T.nonempty
  refine (length_mono ?_).trans (length_obeying_relationsOn_le (Z := T.Z w))
  -- A local cocycle that obeys `T.localRelations` obeys the relations that hold on `Z_w`.
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨-, -, h_obey, -⟩ := mem_selmerModule_iff.1 hz
  exact T.mem_obeying_localRelations_iff.1 h_obey w

/-- The members of a tied Selmer group, which are cocycles with values in `(O / a) ^ n`, vanish at
the element `γ_*` of `T`: this is one of the defining relations. -/
lemma apply_γ_eq_zero {ι : Type} {q : ℕ} {R J : Finset (FinPlace E)}
    {x : FinPlace E → AuxPrimeData E q × (ι → O)} {i : ι} {a : O}
    {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer R J x i a) : z T.γ = 0 := by
  obtain ⟨-, -, h_obey, -⟩ := mem_selmerModule_iff.1 hz
  simpa using mem_obeying.1 h_obey (Finsupp.single T.γ 1) (by simp [classRelations])

end SelmerDatum

section Values

/-! ### Values at conjugate elements, and Selmer cocycles -/

open _root_.Matrix.Module

variable {E n O B : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  [CommRing O] [CommRing B] [Algebra O B]

/-- Let `z ∈ selmerModule ρ S L B`: a locally constant cocycle that is unramified outside `S` and
obeys the relations `L`. If `S ⊆ P ∪ Q` and `K ⊆ L`, then `z` is a Selmer cocycle (`New.selmerZ1`)
for the following conditions: unramified outside `P ∪ Q`, and for each `v ∈ P` the restriction to
the decomposition group at the chosen place `A v` is that of a cocycle obeying `K`
(`localCocycles`). -/
lemma mem_selmerZ1_of_mem_selmerModule {E n O B : Type} [Field E] [EmbeddedNumberField E]
    [NumberField.IsCMField E] [Fintype n] [CommRing O] [CommRing B] [Algebra O B] [DecidableEq n]
    [TopologicalSpace B] [DiscreteTopology B] {ρ : Gal(Ω/E) →* Matrix n n O}
    {S P Q : Set (FinPlace E)} {K L : Set (Gal(Ω/E) →₀ Matrix n n O)} {z : Gal(Ω/E) → n → B}
    {A : FinPlace E → ClosurePlace} {hρ : Continuous (Function.uncurry
      fun (g : Gal(Ω/E)) (b : n → B) ↦ actionRep O (n → B) ρ g b)}
    (hz : z ∈ selmerModule ρ S L B) (hKL : K ⊆ L) (hS : S ⊆ P ∪ Q) :
    z ∈ selmerZ1 (.of (actionRep O (n → B) ρ) hρ) P A
      (fun v : FinPlace E ↦ localCocycles ρ K (A v) B) Q := by
  -- `z` is unramified outside `S`, hence outside `P ∪ Q`.
  obtain ⟨h_cocycle, h_unram, -, h_const⟩ :=
    mem_selmerModule_iff.1 (mem_selmerModule_of_subset hz .rfl hS)
  refine ⟨⟨⟨h_const.continuous, h_cocycle⟩, h_unram⟩, fun v _ ↦ ?_, fun g hg ↦ ?_⟩
  · exact ⟨z, mem_selmerModule_of_subset hz hKL (Set.subset_univ S), rfl⟩
  · -- `E` is totally complex, so there is no complex conjugation in `Gal(Ω/E)`.
    exact (IsComplexConj.false_of_isTotallyComplex hg).elim

end Values

section Sah

/-! ### Classes as functions on the group `H` generated by commutators -/

open _root_.Matrix.Module _root_.GRHReadable.Subgroup _root_.Subgroup _root_.commutatorElement

namespace SelmerDatum

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {O n : Type} [CommRing O] [PadicIntegerRing O ℓ]
  [Fintype n] [DecidableEq n] (T : SelmerDatum ℓ S₀ g₀ O n)

/-- The element `γ_* = T.γ` acts on `T` by the scalar `ζ_* = T.ζ`. -/
lemma ρ_γ : T.ρ T.γ = T.ζ • 1 := by simpa [idOrConjInv] using T.ρ_eq_smul_one true

/-- The element `γ_*^{-c} = (conjGal T.γ)⁻¹` acts on `T` by the scalar `ζ_* = T.ζ`. -/
lemma ρ_conjGal_γ_inv : T.ρ (conjGal T.γ)⁻¹ = T.ζ • 1 := by
  simpa [idOrConjInv] using T.ρ_eq_smul_one false

/-- The `ℓ`-adic cyclotomic character is `1` at `γ_* = T.γ`, which lies in an inertia group at a
place prime to `ℓ`. -/
lemma cyclotomicChar_γ : cyclotomicChar Ω ℓ T.γ = 1 := by
  obtain ⟨v, ⟨-, hvℓ⟩, A, hA, hγ⟩ := T.γ_mem_inertiaAbove
  exact cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨v, hvℓ, A, hA, hγ⟩

lemma commutator_γ_mem (g : Gal(Ω/E)) : ⁅g, T.γ⁆ ∈ T.sahGroup := subset_closure (.inl ⟨g, rfl⟩)

/-- A subgroup that contains all commutators with `γ_* = T.γ` and with `γ_*^c = conjGal T.γ`
contains the group `T.sahGroup` that they generate. -/
lemma sahGroup_le {K : Subgroup Gal(Ω/E)} (hγ : ∀ g : Gal(Ω/E), ⁅g, T.γ⁆ ∈ K)
    (hγ' : ∀ g : Gal(Ω/E), ⁅g, conjGal T.γ⁆ ∈ K) : T.sahGroup ≤ K :=
  (closure_le K).2 (Set.union_subset (Set.range_subset_iff.2 hγ) (Set.range_subset_iff.2 hγ'))

variable {T}

/-- Homomorphisms to commutative groups are trivial on `H = T.sahGroup`, which is generated by
commutators. -/
lemma map_eq_one_of_mem_sahGroup {C : Type*} [CommGroup C] (χ : Gal(Ω/E) →* C) {h : Gal(Ω/E)}
    (hh : h ∈ T.sahGroup) : χ h = 1 := by
  refine T.sahGroup_le (K := χ.ker) ?_ ?_ hh <;>
    simp [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

/-- The group `H = T.sahGroup`, generated by commutators with `γ_* = T.γ` and its conjugate
`γ_*^c`, acts trivially through `T.ρ`, because `γ_*` and `γ_*^c` act by scalars. -/
lemma ρ_eq_one_of_mem_sahGroup {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) : T.ρ h = 1 := by
  have h_comm {δ : Gal(Ω/E)} (hδ : T.ρ δ = T.ζ • 1) (g : Gal(Ω/E)) :
      Commute (T.ρ.toHomUnits g) (T.ρ.toHomUnits δ) := Units.ext (by simp [hδ])
  suffices h ∈ T.ρ.toHomUnits.ker by simpa [Units.ext_iff] using this
  refine T.sahGroup_le (fun g ↦ ?_) (fun g ↦ ?_) hh <;>
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  · exact h_comm T.ρ_γ g
  · simpa using (h_comm T.ρ_conjGal_γ_inv g).inv_right

section Cocycles

variable {B : Type} [AddCommGroup B] [Module O B]

/-- The map `b ↦ T.ρ T.γ • b - b` is bijective on `n → B`, since `γ_* = T.γ` acts by the scalar
`ζ_* = T.ζ` and `ζ_* - 1` is a unit. -/
lemma bijective_γ_smul_sub (T : SelmerDatum ℓ S₀ g₀ O n) {B : Type} [AddCommGroup B]
    [Module O B] : Function.Bijective fun b : n → B ↦ T.ρ T.γ • b - b := by
  simpa [T.ρ_γ, sub_smul] using T.isUnit_ζ_sub_one.smul_bijective (β := n → B)

end Cocycles

end SelmerDatum

end Sah

end New.Selmer

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Congruences.Selmer.Count
attribute [-instance] _root_.GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Modulus.instDecidableEqResidueRing _root_.GRHReadable.New.Modulus.instFiniteElemFinPlacePlaces _root_.GRHReadable.New.Modulus.instFintypeResidueRing _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsCMFieldSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The group `T.sahGroup` generated by the commutators `[g, γ_*]` and `[g, γ_*^c]` acts
trivially on `T / ℓ ^ M` and on the roots of unity of order `ℓ ^ N`. -/
lemma mem_reductionKer_of_mem_sahGroup {h : Gal(Ω/E)} (hh : h ∈ T.sahGroup) :
    h ∈ T.reductionKer M N :=
  T.mem_reductionKer.2
    ⟨by simp [reduceModPow, ρ_eq_one_of_mem_sahGroup hh], map_eq_one_of_mem_sahGroup _ hh⟩

/-- Inertia at a prime outside `T.places` acts trivially on `T / ℓ ^ M` and on the roots of unity
of order `ℓ ^ N`. -/
lemma mem_reductionKer_of_mem_inertiaAbove {g : Gal(Ω/E)}
    (hg : g ∈ inertiaAbove (T.places : Set (FinPlace E))ᶜ) : g ∈ T.reductionKer M N := by
  have h_cyc : cyclotomicChar Ω ℓ g = 1 := cyclotomicChar_eq_one_of_mem_inertiaAbove
    (hg.imp fun _ hv ↦ ⟨fun h ↦ hv.1 (T.placesDividing_subset h), hv.2⟩)
  exact ⟨by simp [reduceModPow, T.unramified g hg], by simp [cyclotomicCharMod_prime_pow_eq, h_cyc]⟩

variable {V : ι → Gal(Ω/E) → Prop} {W : Set Gal(Ω/E)} {P₀ : FinPlace E} {J : Finset (FinPlace E)}
  {x : FinPlace E → AuxPrimeData E (ℓ ^ N) × (ι → O)} {i : ι}

/-- Let `J` be a set of tied primes with first prime `P₀`, and let `z` be in the Selmer group modulo
`a` that may ramify at `T.places ∪ R ∪ R̄` and obeys the ties on `J`. Then `z` vanishes at the tame
generator `γ_{P₀}` (`side = true`) and at `γ_{P₀}^{-c}` (`side = false`), as `s_{P₀} = 0`. -/
lemma apply_first_tameGenerator_eq_zero_of_mem_tiedSelmer (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    {R : Finset (FinPlace E)} {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer R J x i a)
    (side : Bool) :
    z (idOrConjInv side (x P₀).1.tameGenerator) = 0 := by
  obtain ⟨-, -, h_obeys, -⟩ := mem_selmerModule_iff.1 hz
  simpa [hp.first_slope] using mem_obeying.1 h_obeys _ (.inr ⟨(⟨P₀, hp.first_mem⟩, side), rfl⟩)

open scoped _root_.Classical in
/-- Let `J` be a set of tied primes with first prime `P₀`, let `a ∣ ℓ ^ M`, and let `z` be in the
Selmer group modulo `a` that may ramify at `S ∪ R ∪ R̄`, for `S = T.places`, and obeys the ties on
`J`. Then `P₀` can be removed from `R`: the cocycle `z` is unramified outside `S ∪ I ∪ Ī`, where
`I = R \ {P₀}`, and obeys the same relations, namely the ties and `T.classRelations` (the local
conditions `T.localRelations` and vanishing at `γ_* = T.γ`). -/
lemma mem_selmerModule_erase (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) (ha : a ∣ ℓ ^ M)
    {R : Finset (FinPlace E)} {z : Gal(Ω/E) → n → QuotSpan a} (hz : z ∈ T.tiedSelmer R J x i a) :
    z ∈ selmerModule T.ρ (unionWithConj T.places (R.erase P₀))
      (T.classRelations ∪ tieRelations J x i) (QuotSpan a) := by
  refine mem_selmerModule_of_eq_zero_on_inertiaAbove hz .rfl fun v hv ↦ ?_
  obtain ⟨hvS, hv₀⟩ : v ∉ T.places ∧ (v = P₀ ∨ v = star P₀) := by
    grind only [unionWithConj, = mem_union, = mem_image, = mem_erase, = Set.mem_sdiff, = mem_coe]
  have h_aux : IsAuxPrimeDataAt (placesDividing E ℓ) P₀ (x P₀).1 :=
    hp.isAuxPrimeDataAt P₀ hp.first_mem
  have h_unr : ∀ g ∈ inertiaAbove {v}, T.ρ g = 1 :=
    fun g ⟨u, hu, h_inertia⟩ ↦ T.unramified g ⟨u, by simp_all, h_inertia⟩
  obtain ⟨-, -, h_tame : h_aux.isPlaceOver.tameGenerator = (x P₀).1.tameGenerator⟩ :=
    h_aux.tame_gen
  obtain ⟨side, B, -, h_side⟩ := exists_conj_side_detects (nsmul_quot_eq_zero ha)
    h_aux.isPlaceOver h_aux.notMem h_unr hv₀
  rw [h_tame] at h_side
  exact (h_side z hz (T.apply_first_tameGenerator_eq_zero_of_mem_tiedSelmer hp hz side)).1

open scoped _root_.Classical in
/-- Let `J` be a set of tied primes with first prime `P₀`, where `V i g` says that `g` acts
trivially on `T / ℓ ^ M`, let `M < N` and `a ∣ ℓ ^ M`, and let `A v` be a place over each prime `v`.
Put `S' = T.places ∪ I ∪ Ī` with `I = J \ {P₀}`. Let `c` be a locally constant cocycle with values
in `T / a` that is unramified outside a set `S ⊆ S' ∪ P` and obeys relations `K` containing the
local conditions `T.localRelations` and the ties on `J`. Then `c` lies in the group `Z(P)` of
`T.tiedSetting`: the cocycles unramified outside `S' ∪ P` that agree on the decomposition group at
`A v`, for each `v ∈ S'`, with a cocycle that obeys the local conditions and the ties. -/
lemma mem_cocycles_tiedSetting (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v})
    {S P : Set (FinPlace E)} {K : Set (Gal(Ω/E) →₀ Matrix n n O)}
    {c : Gal(Ω/E) → n → QuotSpan a} (hc : c ∈ selmerModule T.ρ S K (QuotSpan a))
    (hK : T.localRelations ∪ tieRelations J x i ⊆ K)
    (hS : S ⊆ unionWithConj T.places (J.erase P₀) ∪ P) :
    c ∈ (T.tiedSetting hp hV hN ha A).cocycles P :=
  letI : TopologicalSpace (QuotSpan a) := ⊥
  haveI : DiscreteTopology (QuotSpan a) := ⟨rfl⟩
  mem_selmerZ1_of_mem_selmerModule hc hK hS

/-- Let `J` be a set of tied primes with first prime `P₀`, where `V i g` says that `g` acts
trivially on `T / ℓ ^ M`, let `M < N` and `a ∣ ℓ ^ M`, and let `A v` be a place over each prime `v`.
Then the absolute norm `q = P₀.q` of the prime `P₀` can be avoided in the setting `T.tiedSetting`:
it is prime to `ℓ ^ N`, no prime of `T.places ∪ I ∪ Ī` with `I = J \ {P₀}` divides it, and the
inertia groups above the primes of `E` that divide it lie in the kernel `T.reductionKer M N` of the
action on `T / ℓ ^ M` and on the `ℓ ^ N`-th roots of unity. -/
lemma tiedSetting_avoids (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) :
    (T.tiedSetting hp hV hN ha A).Avoids P₀.q := by
  classical
  have h_places_notMem {v : FinPlace E} (hv : v ∈ T.places) : v ∉ placesDividing E P₀.q :=
    hp.notMem_placesDividing v (.inl (T.subset hv))
  have h_later {v : FinPlace E} (hv : v ∈ J.erase P₀) : v ∉ placesDividing E P₀.q :=
    hp.notMem_placesDividing v (.inr (mem_erase.1 hv).symm)
  refine ⟨(hp.isAuxPrimeDataAt P₀ hp.first_mem).norm_modEq.coprime_of_modEq_one.symm,
    fun v (hv : v ∈ unionWithConj T.places (J.erase P₀)) ↦ ?_,
    fun v hv B hB g hg ↦
      T.mem_reductionKer_of_mem_inertiaAbove ⟨v, fun h ↦ h_places_notMem h hv, B, hB, hg⟩⟩
  simp only [unionWithConj, mem_union, mem_image] at hv
  obtain hv | hv | ⟨w, hw, rfl⟩ := hv
  exacts [h_places_notMem hv, h_later hv, mt star_mem_placesDividing.1 (h_later hw)]

/-- Let `J` be a set of tied primes, let `a ∣ ℓ ^ M`, and let `v ∉ T.places` be a prime of `J` or
the conjugate of one. At a suitable place `B` over `v`, the module of local cocycles that obey the
local conditions `T.localRelations` and the ties on `J` is no longer than `T / a`: such a cocycle is
determined by its value at `φ_v` if `v ∈ J`, or at `φ_w^{-c}` if `v = w̄` with `w ∈ J`. -/
lemma exists_length_localCocycles_tied_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x) (ha : a ∣ ℓ ^ M)
    {v : FinPlace E} (hv : v ∈ unionWithConj T.places J) (hvS : v ∉ T.places) :
    ∃ B : ClosurePlace, IsPlaceOver B v ∧
      length O (localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) B (QuotSpan a)) ≤
        length O (n → QuotSpan a) := by
  classical
  obtain ⟨w, hw, hvw⟩ : ∃ w ∈ J, v = w ∨ v = star w := by
    grind only [unionWithConj, = mem_union, = mem_image]
  have h_unr : ∀ g ∈ inertiaAbove {v}, T.ρ g = 1 :=
    fun g ⟨u, hu, h_inertia⟩ ↦ T.unramified g ⟨u, by simp_all, h_inertia⟩
  have h_aux : IsAuxPrimeDataAt (placesDividing E ℓ) w (x w).1 := hp.isAuxPrimeDataAt w hw
  obtain ⟨-, -, h_tame : h_aux.isPlaceOver.tameGenerator = (x w).1.tameGenerator⟩ :=
    h_aux.tame_gen
  obtain ⟨side, B, hB, h_side⟩ := exists_conj_side_detects (nsmul_quot_eq_zero ha)
    h_aux.isPlaceOver h_aux.notMem h_unr hvw
  rw [h_tame] at h_side
  let Z : Submodule O (Gal(Ω/E) → n → QuotSpan a) :=
    selmerModule T.ρ .univ (T.localRelations ∪ tieRelations J x i) (QuotSpan a)
  -- A tied cocycle that vanishes at the Frobenius element vanishes at the tame generator, so on
  -- the whole decomposition group.
  have h_detects : ∀ c ∈ Z, c (idOrConjInv side (x w).1.frob) = 0 →
      ∀ g : decompGroup Gal(Ω/E) B, c g = 0 := by
    intro c hc hφ
    obtain ⟨-, -, h_obeys : c ∈ obeying (tieRelations J x i) (QuotSpan a), -⟩ :=
      mem_selmerModule_iff.1 (mem_selmerModule_of_subset hc Set.subset_union_right .rfl)
    have hγ : c (idOrConjInv side (x w).1.tameGenerator) = 0 := by
      rw [mem_obeying_tieRelations_iff.1 h_obeys w hw side, hφ, smul_zero]
    exact (h_side c hc hγ).2 _ h_aux.isFrob hφ
  refine ⟨B, hB, ?_⟩
  let res : (Gal(Ω/E) → n → QuotSpan a) →ₗ[O] decompGroup Gal(Ω/E) B → n → QuotSpan a :=
    .funLeft O _ (decompGroup Gal(Ω/E) B).subtype
  calc length O (Z.map res) = relLength Z (LinearMap.ker res) := (relLength_ker Z res).symm
    _ ≤ relLength (⊤ : Submodule O (n → QuotSpan a)) ⊥ :=
        relLength_le_of_mapsTo (.proj (idOrConjInv side (x w).1.frob)) (fun _ _ ↦ Submodule.mem_top)
          fun c hc hφ ↦ funext (h_detects c hc hφ)
    _ = length O (n → QuotSpan a) := by rw [relLength_bot, length_top]

/-- Let `J` be a set of tied primes, where `V i g` says that `g` acts trivially on `T / ℓ ^ M`, and
let `M < N` and `a ∣ ℓ ^ M`. Put `S = T.places`. Let `Sel(J) = T.tiedSelmer J J x i a` be the module
of cocycles with values in `T / a` that are unramified outside `S ∪ J ∪ J̄`, vanish at `γ_* = T.γ`
and obey the local conditions `T.localRelations` and the ties on `J`. Let
`Z(∅) = (T.tiedSetting hp hV hN ha A).cocycles ∅`. Then `len (T / a) + len Sel(J) ≤ len Z(∅)`. -/
lemma length_add_length_tiedSelmer_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) :
    length O (n → QuotSpan a) + length O (T.tiedSelmer J J x i a) ≤
      length O ((T.tiedSetting hp hV hN ha A).cocycles ∅) := by
  classical
  let Z : Submodule O (Gal(Ω/E) → n → QuotSpan a) := (T.tiedSetting hp hV hN ha A).cocycles ∅
  let ev : (Gal(Ω/E) → n → QuotSpan a) →ₗ[O] n → QuotSpan a := .proj T.γ
  have h_onto : Z.map ev = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y ↦ ?_
    obtain ⟨b, rfl⟩ := T.bijective_γ_smul_sub.surjective y
    exact Submodule.mem_map_of_mem (f := ev) <| T.mem_cocycles_tiedSetting hp hV hN ha A
      (T.coboundary_mem_selmerModule hp hV ha b) .rfl fun _ hv ↦ .inl (mem_union_left _ hv)
  -- A tied class is unramified at the first prime and its conjugate.
  have h_ker : T.tiedSelmer J J x i a ≤ Z ⊓ LinearMap.ker ev := fun c hc ↦
    ⟨T.mem_cocycles_tiedSetting hp hV hN ha A (T.mem_selmerModule_erase hp ha hc)
      (Set.union_subset_union_left _ Set.subset_union_left) Set.subset_union_left,
      T.apply_γ_eq_zero hc⟩
  calc length O (n → QuotSpan a) + length O (T.tiedSelmer J J x i a)
      ≤ length O (n → QuotSpan a) + length O ↥(Z ⊓ LinearMap.ker ev) :=
        add_le_add_right (length_mono h_ker) _
    _ = relLength Z (LinearMap.ker ev) + length O ↥(Z ⊓ LinearMap.ker ev) := by
        rw [relLength_ker, h_onto, length_top]
    _ = length O Z := relLength_add_length_inf Z (LinearMap.ker ev)

open scoped _root_.Classical in
/-- A case of the Greenberg–Wiles inequality. Let `J` be a set of tied primes, where `V i g` says
that `g` acts trivially on `T / ℓ ^ M`, let `M < N` and `a ∣ ℓ ^ M`, and let `A v` be a place over
each prime `v`. Put `S' = T.places ∪ I ∪ Ī` with `I = J \ {P₀}`. For a suitable finite set `R` of
primes, `len Z(∅) + (#S' + f) len (T / a) ≤ len Sel^* + len (T / a) + ∑_{v ∈ S'} len L_v`. Here
`L_v` is the module of restrictions to the decomposition group at `A v` of the cocycles that obey
the local conditions `T.localRelations` and the ties on `J`, and `Z(∅)` is the module of cocycles
with values in `T / a`, unramified outside `S'`, whose restriction at `A v` lies in `L_v` for all
`v ∈ S'`. Further, `f` is the number of infinite places of `E` and `Sel^*` is the dual Selmer module
`T.dualSelmer` of relations off `R \ {P₀, P̄₀}`. -/
lemma exists_length_cocycles_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M)
    (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) :
    ∃ R : Finset (FinPlace E),
      length O ((T.tiedSetting hp hV hN ha A).cocycles ∅) +
          (#(unionWithConj T.places (J.erase P₀)) + Core.numInfPlaces E) •
            length O (n → QuotSpan a) ≤
        length O (T.dualSelmer hp hV hN ha A R) + length O (n → QuotSpan a) +
          ∑ v ∈ unionWithConj T.places (J.erase P₀),
            length O (localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) (A v)
              (QuotSpan a)) := by
  have : NeZero a := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) ha⟩
  let D : RelationSetting (T.reductionModule ha) (ℓ ^ N) := T.tiedSetting hp hV hN ha A
  let d : ℕ := #(unionWithConj T.places (J.erase P₀)) + Core.numInfPlaces E
  -- The element `γ_*` fixes the roots of unity, is central modulo `D.subgroup` and fixes no nonzero
  -- vector.
  have h_comm (g : Gal(Ω/E)) : ⁅T.γ, g⁆ ∈ D.subgroup := by
    rw [← commutatorElement_inv]
    exact inv_mem (T.mem_reductionKer_of_mem_sahGroup (T.commutator_γ_mem g))
  have h_fix (b : n → QuotSpan a) (hb : T.ρ T.γ • b = b) : b = 0 :=
    T.bijective_γ_smul_sub.injective (by simp [hb])
  have : NeZero P₀.q := ⟨P₀.one_lt_q.ne_bot⟩
  obtain ⟨R, -, h_avoid, h_card :
      Nat.card (D.cocycles ∅) * Nat.card (n → QuotSpan a) ^ d ≤
        Nat.card (D.relations R) * Nat.card (n → QuotSpan a) *
          ∏ v ∈ D.localPrimes, Nat.card (D.localCocycles v)⟩ :=
    D.exists_card_cocycles_le hN.ne_bot T.cyclotomicChar_γ h_comm h_fix
      (T.tiedSetting_avoids hp hV hN ha A)
  have hP₀ : P₀ ∈ placesDividing E P₀.q := P₀.1.absNorm_mem
  have hR : R \ {P₀, star P₀} = R := by
    simpa using And.intro (mt (h_avoid _) (not_not.2 hP₀))
      (mt (h_avoid _) (not_not.2 (star_mem_placesDividing.2 hP₀)))
  refine ⟨R, ?_⟩
  rw [dualSelmer, hR]
  -- Write both sides as orders of modules and pass to lengths.
  have h_prod : Nat.card (D.cocycles ∅ × (Fin d → n → QuotSpan a)) ≤
      Nat.card ((D.relations R × (n → QuotSpan a)) × ∀ v : D.localPrimes, D.localCocycles v) := by
    rwa [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin,
      Nat.card_pi (α := D.localPrimes), prod_coe_sort D.localPrimes fun v ↦
        Nat.card (D.localCocycles v)]
  have : Finite (D.cocycles ∅) :=
    (selmerZ1.finite_unramified_cocycles (T.reductionModule ha)
      (D.localPrimes.finite_toSet.union Set.finite_empty)).subset inf_le_left
  calc length O (D.cocycles ∅) + d • length O (n → QuotSpan a)
      = length O (D.cocycles ∅ × (Fin d → n → QuotSpan a)) := by simp [length_prod]
    _ ≤ length O ((D.relations R × (n → QuotSpan a)) × ∀ v : D.localPrimes, D.localCocycles v) :=
        length_le_of_card_le ℓ h_prod
    _ = length O (D.relations R) + length O (n → QuotSpan a) +
          ∑ v ∈ D.localPrimes, length O (D.localCocycles v) := by
        rw [length_prod, length_prod, length_pi_of_fintype O (ι := D.localPrimes),
          sum_coe_sort D.localPrimes fun v ↦ length O (D.localCocycles v)]
    _ ≤ _ := add_le_add_right (sum_le_sum fun v _ ↦ length_mono inf_le_left) _

/-- The modules of local cocycles with values in `T / a` that obey the local conditions, at the
places above `ℓ`, have total length at most `(#{w ∣ ℓ} + f) len (T / a)`, where `f` is the number of
infinite places. Indeed, the module at `w` has length at most `rk Z_w · len (O / a)` for the module
`Z_w = T.Z w` of the datum, and the datum has `∑_w rk Z_w ≤ (#{w ∣ ℓ} + f) rk T`. -/
lemma sum_length_localCocycles_placesDividing_le (a : O) :
    ∑ w : placesDividing E ℓ, length O (localCocycles T.ρ T.localRelations (placeOver w.1)
      (QuotSpan a)) ≤
      (Fintype.card (placesDividing E ℓ) + Core.numInfPlaces E) • length O (n → QuotSpan a) :=
  calc ∑ w : placesDividing E ℓ, length O
         (localCocycles T.ρ T.localRelations (placeOver w.1) (QuotSpan a))
      ≤ ∑ w : placesDividing E ℓ, finrank O (T.Z w) * length O (QuotSpan a) :=
        sum_le_sum fun w _ ↦ T.length_localCocycles_le_finrank_mul a w
    _ ≤ ((Fintype.card (placesDividing E ℓ) + Core.numInfPlaces E) * Fintype.card n : ℕ) *
          length O (QuotSpan a) := by
        rw [← sum_mul, ← Nat.cast_sum]
        exact mul_le_mul_left (Nat.cast_le.2 T.sum_finrank_Z_le) _
    _ = (Fintype.card (placesDividing E ℓ) + Core.numInfPlaces E) • length O (n → QuotSpan a) := by
        rw [length_pi_of_fintype, sum_const, card_univ, smul_smul, nsmul_eq_mul]

/-- For `a ≠ 0`, the modules of local cocycles with values in `T / a` that obey the local
conditions, at the fixed places above the primes of `S = T.places`, have total length at most
`(#S + f) len (T / a) + lt_S(T)`. Here `f` is the number of infinite places and
`lt_S(T) = T.placesTerm` is the sum over the places of `S` prime to `ℓ` of the local terms, the
largest excess of the length of the local cocycles over that of `T / a` as `a ≠ 0` varies. -/
lemma sum_length_localCocycles_placeOver_le (ha : a ≠ 0) :
    ∑ v ∈ T.places, length O (localCocycles T.ρ T.localRelations (placeOver v) (QuotSpan a)) ≤
      (#T.places + Core.numInfPlaces E) • length O (n → QuotSpan a) + T.placesTerm := by
  classical
  let lenQuot : ℕ∞ := length O (n → QuotSpan a)
  let lenLocal (v : FinPlace E) : ℕ∞ :=
    length O (localCocycles T.ρ T.localRelations (placeOver v) (QuotSpan a))
  let Sℓ : Finset (FinPlace E) := {v ∈ T.places | v ∈ placesDividing E ℓ}
  let SPrimeToℓ : Finset (FinPlace E) := {v ∈ T.places | v ∉ placesDividing E ℓ}
  have h_above : ∑ v ∈ Sℓ, lenLocal v ≤ (#Sℓ + Core.numInfPlaces E) • lenQuot := by
    have hSℓ (v : FinPlace E) : v ∈ Sℓ ↔ v ∈ placesDividing E ℓ :=
      mem_filter.trans (and_iff_right_of_imp fun hv ↦ T.placesDividing_subset hv)
    rw [sum_subtype Sℓ hSℓ lenLocal, ← Fintype.card_of_subtype Sℓ hSℓ]
    exact T.sum_length_localCocycles_placesDividing_le a
  -- At a place prime to `ℓ` all classes are allowed, and the local term bounds their excess.
  have h_other : ∑ v ∈ SPrimeToℓ, lenLocal v ≤ #SPrimeToℓ • lenQuot + T.placesTerm := by
    rw [← sum_const, placesTerm, placeTerms, ← sum_add_distrib]
    refine sum_le_sum fun v _ ↦ ?_
    have h_drop : lenLocal v ≤ length O (localCocycles T.ρ ∅ (placeOver v) (QuotSpan a)) :=
      length_mono (Submodule.map_mono fun _ hc ↦
        mem_selmerModule_of_subset hc (Set.empty_subset _) .rfl)
    refine h_drop.trans (tsub_le_iff_left.1 ?_)
    exact le_iSup₂_of_le a ha le_rfl
  calc ∑ v ∈ T.places, lenLocal v = ∑ v ∈ Sℓ, lenLocal v + ∑ v ∈ SPrimeToℓ, lenLocal v :=
        (sum_filter_add_sum_filter_not T.places _ lenLocal).symm
    _ ≤ (#Sℓ + Core.numInfPlaces E) • lenQuot + (#SPrimeToℓ • lenQuot + T.placesTerm) :=
        add_le_add h_above h_other
    _ = (#T.places + Core.numInfPlaces E) • lenQuot + T.placesTerm := by
        rw [← card_filter_add_card_filter_not (s := T.places) (· ∈ placesDividing E ℓ)]
        simp only [add_nsmul, Sℓ, SPrimeToℓ]
        abel

open scoped _root_.Classical in
/-- Let `J` be a set of tied primes with first prime `P₀` and let `a ∣ ℓ ^ M`. Put `S' = S ∪ I ∪ Ī`
with `S = T.places` and `I = J \ {P₀}`. For suitable places `A v` over the primes `v`, the modules
at `A v`, for `v ∈ S'`, of local cocycles that obey the local conditions `T.localRelations` and the
ties on `J` have total length at most `(#S' + f) len (T / a) + lt_S(T)`. Here `f` is the number of
infinite places of `E` and `lt_S(T) = T.placesTerm` is the sum of the local terms at the places of
`S` prime to `ℓ`. -/
lemma exists_sum_length_localCocycles_tied_le (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (ha : a ∣ ℓ ^ M) :
    ∃ A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v},
      ∑ v ∈ unionWithConj T.places (J.erase P₀),
          length O (localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) (A v) (QuotSpan a)) ≤
        (#(unionWithConj T.places (J.erase P₀)) + Core.numInfPlaces E) • length O (n → QuotSpan a) +
          T.placesTerm := by
  let lenQuot : ℕ∞ := length O (n → QuotSpan a)
  let lenLocal (B : ClosurePlace) : ℕ∞ :=
    length O (localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) B (QuotSpan a))
  let S' : Finset (FinPlace E) := unionWithConj T.places (J.erase P₀)
  -- Above `S` take the fixed places, and above `I ∪ Ī` the places of the ties.
  have h_places (v : FinPlace E) : ∃ B : {B : ClosurePlace // IsPlaceOver B v},
      (v ∈ T.places → B = placeOver v) ∧ (v ∈ S' \ T.places → lenLocal B ≤ lenQuot) := by
    by_cases hv : v ∈ S' \ T.places
    · obtain ⟨B, hB, h_le⟩ := T.exists_length_localCocycles_tied_le (x := x) (i := i) hp ha
        (v := v) (by grind) (mem_sdiff.1 hv).2
      exact ⟨⟨B, hB⟩, by grind, fun _ ↦ h_le⟩
    · exact ⟨⟨placeOver v, v.isPlaceOver_placeOver⟩, by grind⟩
  choose A hA h_tied using h_places
  refine ⟨A, ?_⟩
  -- On `S` the ties only shrink the modules of local cocycles.
  have h_shrink (v : FinPlace E) (hv : v ∈ T.places) :
      lenLocal (A v) ≤
        length O (localCocycles T.ρ T.localRelations (placeOver v) (QuotSpan a)) := by
    rw [hA v hv]
    exact length_mono (Submodule.map_mono fun _ hc ↦
      mem_selmerModule_of_subset hc Set.subset_union_left .rfl)
  have h_S : ∑ v ∈ T.places, lenLocal (A v) ≤
      (#T.places + Core.numInfPlaces E) • lenQuot + T.placesTerm :=
    (sum_le_sum h_shrink).trans
      (T.sum_length_localCocycles_placeOver_le (ne_zero_of_dvd_ne_zero (NeZero.ne _) ha))
  have h_sub : T.places ⊆ S' := subset_union_left
  calc ∑ v ∈ S', lenLocal (A v)
      = ∑ v ∈ S' \ T.places, lenLocal (A v) + ∑ v ∈ T.places, lenLocal (A v) :=
        (sum_sdiff h_sub).symm
    _ ≤ #(S' \ T.places) • lenQuot + ((#T.places + Core.numInfPlaces E) • lenQuot + T.placesTerm) :=
        add_le_add ((sum_le_sum h_tied).trans_eq (sum_const lenQuot)) h_S
    _ = (#S' + Core.numInfPlaces E) • lenQuot + T.placesTerm := by
        simp only [← card_sdiff_add_card_eq_card h_sub, add_nsmul, add_assoc]

/-- Let `J` be a set of tied primes, where `V i g` says that `g` acts trivially on `T / ℓ ^ M`, and
let `M < N` and `a ∣ ℓ ^ M`. Put `S = T.places`. Let `Sel(J) = T.tiedSelmer J J x i a` be the module
of cocycles with values in `T / a` that are unramified outside `S ∪ J ∪ J̄` (first argument `J`),
vanish at `γ_* = T.γ` and obey the local conditions `T.localRelations` and the ties on `J` (second
argument `J`). For suitable places `A v` of `Ω` over the primes `v` and a finite set `R` of primes,
`Sel(J)` is no longer than its dual `T.dualSelmer`, up to the sum `T.placesTerm` of the local terms
at the places of `S` prime to `ℓ`. -/
theorem exists_length_tiedSelmer_le_oai (hp : IsTiedPrimes ℓ S₀ V W N P₀ J x)
    (hV : ∀ g : Gal(Ω/E), V i g ↔ reduceModPow ℓ M T.ρ g = 1) (hN : M < N) (ha : a ∣ ℓ ^ M) :
    ∃ (A : ∀ v : FinPlace E, {A : ClosurePlace // IsPlaceOver A v}) (R : Finset (FinPlace E)),
      length O (T.tiedSelmer J J x i a) ≤
        length O (T.dualSelmer hp hV hN ha A R) + T.placesTerm := by
  classical
  -- Bound the local modules in the Greenberg–Wiles inequality and pass from cocycles to classes.
  have : NeZero a := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) ha⟩
  let lenQuot : ℕ∞ := length O (n → QuotSpan a)
  let S' : Finset (FinPlace E) := unionWithConj T.places (J.erase P₀)
  let d : ℕ := #S' + Core.numInfPlaces E
  let lenLocal (B : ClosurePlace) : ℕ∞ :=
    length O (localCocycles T.ρ (T.localRelations ∪ tieRelations J x i) B (QuotSpan a))
  obtain ⟨A, h_local : ∑ v ∈ S', lenLocal (A v) ≤ d • lenQuot + T.placesTerm⟩ :=
    T.exists_sum_length_localCocycles_tied_le hp ha
  obtain ⟨R, h_formula⟩ := T.exists_length_cocycles_le hp hV hN ha A
  refine ⟨A, R, ?_⟩
  -- Cancel the finite length of `(T / a) ^ (1 + d)`.
  have h_fin : lenQuot + d • lenQuot ≠ ⊤ := by
    rw [← succ_nsmul', nsmul_eq_mul]
    exact WithTop.mul_ne_top (ENat.natCast_ne_top _) length_ne_top
  refine (ENat.add_le_add_iff_left h_fin).1 ?_
  calc lenQuot + d • lenQuot + length O (T.tiedSelmer J J x i a)
      = lenQuot + length O (T.tiedSelmer J J x i a) + d • lenQuot := by abel
    _ ≤ length O ((T.tiedSetting hp hV hN ha A).cocycles ∅) + d • lenQuot :=
        add_le_add_left (T.length_add_length_tiedSelmer_le hp hV hN ha A) _
    _ ≤ length O (T.dualSelmer hp hV hN ha A R) + lenQuot + ∑ v ∈ S', lenLocal (A v) := h_formula
    _ ≤ length O (T.dualSelmer hp hV hN ha A R) + lenQuot + (d • lenQuot + T.placesTerm) :=
        add_le_add_right h_local _
    _ = lenQuot + d • lenQuot + (length O (T.dualSelmer hp hV hN ha A R) + T.placesTerm) := by abel

end New.Selmer.SelmerDatum

end
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.SelmerDatum.exists_length_tiedSelmer_le_oai := @GRHReadable.New.Selmer.SelmerDatum.exists_length_tiedSelmer_le_oai
