-- Prove2me | solution 1 for GRHReadable.New.IsLargeLevel.SplitPlaces.fixes_sub_of_frobeniiDetectRoots
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T00:35:27.176013+00:00
-- url     : https://prove2.me/submissions/f670400e-d0d1-4627-b7f1-7a944afa6ada

import Mathlib
import Definitions.hex_46.hex_88.Def_GRHReadableT089

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.CocycleCounts
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- Let the Frobenii detect the roots of units (`U` fixes every `x` that all `s.φ i` fix with
`m • x` an `N`-unit fixed by `U`), and let `z` be central modulo `U` and fix the `l`-th roots of
unity, `l ∣ m`. If `l • x` is an `N`-unit fixed by `U` and the Frobenii fix `x`, then every `g` that
fixes `l • x` fixes `z x - x`. -/
lemma New.IsLargeLevel.SplitPlaces.fixes_sub_of_frobeniiDetectRoots_oai {K ι : Type} [Field K]
    [EmbeddedNumberField K] {l m N : ℕ} [NeZero l] [NeZero m] {I : Set Gal(Ω/K)}
    {U : OpenNormalSubgroup Gal(Ω/K)} (s : SplitPlaces (G := Gal(Ω/K)) (K := K) m N I U ι)
    (hlm : l ∣ m) (hdetect : s.FrobeniiDetectRoots) {z : Gal(Ω/K)}
    (hz : (cyclotomicCharMod Ω l z).val = (1 : ℕ)) (hcentral : ∀ g : Gal(Ω/K), ⁅z, g⁆ ∈ U)
    (x : DiscreteUnits Ω) (hx : l • x ∈ fixedSUnits N U) (hφ : ∀ i : ι, unitsRep (s.φ i) x = x)
    (g : Gal(Ω/K)) (hg : unitsRep g (l • x) = l • x) :
    unitsRep g (unitsRep z x - 1 • x) = unitsRep z x - 1 • x := by
  -- `U` fixes `x`, so `g` and `z` commute on `x`, and `z` fixes the `l`-torsion element `g x - x`.
  obtain ⟨q, rfl⟩ := hlm
  have hU : ∀ k ∈ U, unitsRep k x = x :=
    hdetect x (by simpa [mul_nsmul] using nsmul_mem hx q) hφ
  have hswap : unitsRep g (unitsRep z x) = unitsRep z (unitsRep g x) := by
    -- Apply `z * g` to the fact that the commutator `⁅z, (g * z)⁻¹⁆ ∈ U` fixes `x`.
    have hcomm : unitsRep ⁅z, (g * z)⁻¹⁆ x = x := hU _ (hcentral (g * z)⁻¹)
    simpa [commutatorElement_def] using congrArg (unitsRep (z * g)) hcomm
  have htors : l • (unitsRep g x - x) = 0 := by rw [smul_sub, ← map_nsmul, hg, sub_self]
  have hz_fix : unitsRep z (unitsRep g x - x) = unitsRep g x - x := by
    simpa using cyclotomicCharMod_eq_iff_unitsRep.mp hz htors
  rw [map_sub] at hz_fix
  linear_combination (norm := (simp; abel)) hswap + hz_fix

end GreenbergWilesBound
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.IsLargeLevel.SplitPlaces.fixes_sub_of_frobeniiDetectRoots_oai := @GRHReadable.New.IsLargeLevel.SplitPlaces.fixes_sub_of_frobeniiDetectRoots_oai
