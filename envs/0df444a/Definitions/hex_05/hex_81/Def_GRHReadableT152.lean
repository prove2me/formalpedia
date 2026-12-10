-- Prove2me | Definitions.hex_05.hex_81.Def_GRHReadableT152
-- name    : GRHReadableT152
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:45:57.222333+00:00
-- url     : https://prove2.me/theorems/05812810-42dd-5513-8c16-c4e763b14f8d
-- title:
--   Definitions bundle GRHReadableT152 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 43 declarations of that development: 5 definitions and 38 theorems. The definitions and types are `GRHReadable.New.Exchange.dualCone`, `GRHReadable.New.Exchange.finTateIntegrand`, `GRHReadable.New.Exchange.lineSum`, `GRHReadable.New.Exchange.planeDatum`, `GRHReadable.New.Exchange.zetaMeasure`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.ClassField.HeckeCharacter.SplitTameCharacters`, `Lib.ClassField.HeckeCharacter.TameModulus`, `Lib.SiegelWeil.Tower.ConstantTerm`, `Lib.SiegelWeil.Tower.FiniteTateIntegral`, `Lib.SiegelWeil.Tower.LargeSideConstantTerm`, `Lib.SiegelWeil.Tower.LineGaussSums`, `Lib.SiegelWeil.Tower.LineTerms`, `Lib.SiegelWeil.Tower.RealConeIntegral`, `Lib.Weil.DualPair.ThetaIntegrals`, `New.Determinant.Exchange.EquivariantDifference`, `New.Determinant.Exchange.LargeTriple`, `New.Determinant.Exchange.RemovingPlanes`, `New.Determinant.Exchange.StableSpacesStandardData`.
--
--   **Imports.** It imports the bundles `GRHReadableT127`, `GRHReadableT129`, `GRHReadableT134`, `GRHReadableT135`, `GRHReadableT136` and `GRHReadableT137` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT164` and `GRHReadableT165`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_ed.hex_62.Def_GRHReadableT127
import Definitions.hex_ff.hex_5b.Def_GRHReadableT129
import Definitions.hex_f2.hex_4c.Def_GRHReadableT134
import Definitions.hex_f7.hex_27.Def_GRHReadableT135
import Definitions.hex_0d.hex_42.Def_GRHReadableT136
import Definitions.hex_8a.hex_5c.Def_GRHReadableT137

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.SplitTameCharacters
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instIsClosedGfCoeSubgroupBesselFin _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Splitting character on U(1), characters tamely ramified at split places, theta integrals

The subject is continuous characters of U(1)(𝔸), the norm-one adeles of a CM field E, with their
weights and tame parts (`New.AutChar.HasWeight`). Write x̄ for complex conjugation, w̄ for the place
conjugate to w, and υ for the splitting character of the Weil data (`New.WeilData`). The file first
computes the base change x ↦ μ(x / x̄) on local units. It then introduces characters tamely ramified
exactly at a set of split places, and defines the theta integral of a datum for an arbitrary pair
of characters.

## Main definitions and results

* `New.AutChar.HasWeight.baseChange_finPart_locIdele`: if μ has tame part ψ, w̄ ≠ w and ψ is trivial
  at w̄, the base change x ↦ μ(x / x̄) is given on local units at w by ψ_w.
* `New.AutChar.HasWeight.baseChange_finPart_locIdele_eq_one`: if w̄ = w and ψ_w is trivial, the
  base change is trivial on E_w^×.
* `New.WeilData.upsilonU1_hasWeight`, `New.WeilData.baseChange_upsilonU1`: on U(1), υ has weight 1
  and trivial tame part, and its base change is υ².
* `New.Exchange.SplitTameChar`: a character of positive weight, tamely ramified exactly on a
  nonempty set S of split places. `New.Exchange.SplitTameChar.semilocalChar` is its character at S.
* `New.Exchange.SplitTameChar.tameLocalChar`: the character at S is tame in the sense of
  `New.TameLocalChar`.
* `New.Exchange.thetaIntegral`: the integral over [U(T)] of the theta kernel of the dual pair
  (U(S), U(T)), for arbitrary characters a and b of U(1)(𝔸).

Notions from other files:
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.divStar`: The map x ↦ x / x̄ from ideles to norm-one adeles.

## Relation to the literature

The results of this file are known; see `Lib.ClassField.Global.CMSplittingCharacters` and
`Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

/-!
## Base change at local units and the splitting character on U(1)

`New.locIdele` places any element of E_w^× at w in the ideles, with 1 at all other places.
-/

/-!
## Characters tamely ramified at split places, local data and theta integrals

The theta integral is defined for an arbitrary pair of characters of U(1)(𝔸). For a character
tamely ramified at split places, its character at the ramified places is shown to be tame.
-/

namespace New.Exchange

open _root_.NumberField _root_.Pi _root_.GRHReadable.New.Space _root_.GRHReadable.New.SemilocalField _root_.IsLocalRing _root_.WithZero _root_.MulChar

variable (E : Type) [Field E] [CMType E] [WeilData E]
  {F n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} [SemilocalField F]
  (A : Set (FinPlace E)) (π : 𝔸f E →+* F) (S : Space E n s) (T : Space E n' s')
  (P : Finset (FinPlace E))

variable {E}

/-! ### Reading the components at a set of places -/

variable {μ : InfinitePlace E → ℤ} {P A π} (𝔠 : SplitTameChar E μ) (a b : AutChar E)
  (f : 𝒮 (S.hom T)) (v : Heisenberg.IsVacuum.Model
    (Fock.realHeisenberg (realSigns E (homSigns s s'))))
  (Ψ : _ → ℂ) (i : P)

omit [WeilData E]

/-! ### Units at the places of P -/

namespace SplitTameChar

/-! ### The character at the ramified places through its residue characters -/

attribute [local simp] _root_.GRHReadable.New.Exchange.residueAt_eq_zero
/-- On a norm-one adele u with integral finite part, ν(u) is the weight factor ∏_v u_v^{μ(v)} times
the character `New.Exchange.SplitTameChar.semilocalChar` at the components of u at S. -/
lemma character_apply_of_integral (u : unitary (𝔸 E)) (hu : (u : 𝔸 E).2 ∈ Ô E) :
    𝔠.character.val u =
      (∏ v : InfinitePlace E, (u : 𝔸 E).1 v ^ μ v) * 𝔠.semilocalChar
        (evalPlaces 𝔠.ramifiedPlaces (u : 𝔸 E).2) := by
  have h_mem : evalPlaces 𝔠.ramifiedPlaces (u : 𝔸 E).2 ∈ O := evalPlaces_mem_O _ hu
  have h_unit : IsUnit (⟨_, h_mem⟩ : O (F := LocProd 𝔠.ramifiedPlaces)) :=
    isUnit_iff_residueAt_ne_zero.mpr fun i ↦ (isUnit_reduceAt_unitary u hu i).ne_zero
  -- Both sides are the weight factor times the product over `S` of `ψ` at the residues of `u`.
  have hψ_off : ∀ w ∉ 𝔠.ramifiedPlaces, 𝔠.tamePart w = 1 := fun w ↦ (𝔠.ne_one_iff w).not_right.mpr
  -- `erw`: `𝔠.semilocalChar` at `evalPlaces 𝔠.ramifiedPlaces u.2` is `localChar … 0` at the value
  -- of the unit `⟨evalPlaces 𝔠.ramifiedPlaces u.2, h_mem⟩` only up to unfolding.
  erw [𝔠.hasWeight.apply_eq u hu, finprod_tame_eq_prod_reduceU1 _ hψ_off,
    ← 𝔠.ramifiedPlaces.prod_attach,
    localChar_apply_of_isUnit 𝔠 0 ⟨evalPlaces 𝔠.ramifiedPlaces (u : 𝔸 E).2, h_mem⟩ h_unit]
  -- The reductions of `u` at each `i` by `reduceU1` and by `residueAt` agree by definition.
  have h_red : ∀ i : 𝔠.ramifiedPlaces,
      ((reduceU1 (i : FinPlace E) ⟨u, hu, nofun⟩ : (ResField i.1)ˣ) : ResField i.1) =
        residueAt i ⟨evalPlaces 𝔠.ramifiedPlaces (u : 𝔸 E).2, h_mem⟩ :=
    fun i ↦ rfl
  simp only [h_red, Finset.univ_eq_attach]

end SplitTameChar

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.HeckeCharacter.TameModulus
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.chiAdelic_toUnits _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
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

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Gf _root_.GRHReadable.Finset _root_.Finset

variable {E : Type} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {P : Finset (FinPlace E)} {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ) {k : Gf E n}

/-- On the determinant of an integral finite point `k`, the character `𝔠.character` of the tame
character `𝔠` of weight `μ`, ramified at the finite set `𝔠.ramifiedPlaces` of split places, is the
local character `𝔠.semilocalChar` at the determinant of the components of `k` at
`𝔠.ramifiedPlaces`. -/
lemma SplitTameChar.character_detFin_eq_of_mem_stdLevel (hk : k ∈ stdLevel E n) :
    𝔠.character.val (detFin s k) = 𝔠.semilocalChar (atPlaces 𝔠.ramifiedPlaces k).val.det := by
  simp [character_apply_of_integral, IsIntMatrix.det_mem (mem_stdLevel.mp hk), RingHom.map_det,
    atPlaces]

end New.Exchange

/-! ## Reduction of K₀ modulo 𝔪 and characters tame for a modulus -/

/-!
## The tame character on unit ideles and the idele of the uniformisers

Two facts on ideles for a tame character 𝔠 (`New.Exchange.SplitTameChar`) ramified at a finite set S
of split places.
-/

namespace New.Exchange

open _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.SemilocalField

variable {E : Type} [Field E] [CMType E] {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ)

/-- For a finite idele `u` that is a unit at every place, `χ(u_S)⁻¹ · ν(u/ū) / χ(ū_S)⁻¹ = 1`.
Here `χ` is `New.Exchange.SplitTameChar.semilocalChar`, `u_S = evalPlaces 𝔠.ramifiedPlaces u`
denotes the components of `u` at `S`, and `invOnUnits χ x` is `(χ x)⁻¹` when `x` is a unit at every
place of `S`. -/
lemma SplitTameChar.invOnUnits_mul_finPart_div_star_eq_one {u : (𝔸f E)ˣ}
    (hu : u ∈ idelesUnitOff ∅) :
    invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces u) * 𝔠.character.baseChange.finPart u /
      invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces (star u)) = 1 := by
  obtain ⟨u_mem, inv_mem⟩ : u.val ∈ Ô E ∧ u⁻¹.val ∈ Ô E := idelesUnitOff_empty.le hu
  -- The base change of `ν` at `u` is `ν` at the integral idele `u / star u`, whose archimedean
  -- components are `1`, so it is a value of `𝔠.semilocalChar`.
  have h_bc : 𝔠.character.baseChange.finPart u =
      (∏ v, (1 * star 1) ^ μ v) * 𝔠.semilocalChar
        (evalPlaces 𝔠.ramifiedPlaces (u * star u⁻¹.val)) :=
    𝔠.character_apply_of_integral (divStar (finIdeleIncl u)) (mul_mem u_mem (star_mem_Ô inv_mem))
  -- `u` and `star u` are units at every place, so both `invOnUnits` factors are values of `χ⁻¹`.
  suffices (𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces u))⁻¹ *
    (𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces u) *
      𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces (star u⁻¹.val))) * 𝔠.semilocalChar
        (evalPlaces 𝔠.ramifiedPlaces (star u.val)) = 1 by
    simpa [h_bc, invOnUnits, isIntegralUnit_iff_v_eq_one, mem_idelesUnitOff.mp hu]
  -- `star u⁻¹ * star u = 1`, and `χ (u_S) ≠ 0` since `u_S` is a unit.
  simp [mul_assoc, ← map_mul, ← star_mul, MulChar.apply_eq_zero_iff, IsUnit.map]

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.LineTerms
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.det_neg _root_.GRHReadable.New.G.onHom_atPlace _root_.GRHReadable.New.G.onHom_atPlace_mem _root_.GRHReadable.New.G.onHom_mem_supportedOn _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.modulusResidue_reduction _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.comp_lCoord _root_.GRHReadable.New.Space.Splitting.symm_iAdelic _root_.GRHReadable.New.Space.Splitting.symm_iCoord _root_.GRHReadable.New.Space.Splitting.symm_kAdelic _root_.GRHReadable.New.Space.Splitting.symm_lCoord _root_.GRHReadable.New.Space.Splitting.symm_symm _root_.GRHReadable.New.Space.conj_petersson _root_.GRHReadable.New.Space.formRep_apply _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.apply_vecAtPoint _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.onHom_snd_inv_mulVec _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coordinates on a line parabolic and Poisson's formula for terms along lines

This file concerns the stabiliser of an isotropic line in a hermitian space `V'`, split by
`D : V'.Splitting V Unit` into a hyperbolic plane and `V`. It gives coordinates on the unipotent
radical and on the Levi factor of this stabiliser.

## Main definitions and results

* `New.Exchange.lineTerm`: two families, indexed by an adele, of operators from `Hom(W', V')` data
  to those of `Hom(W, V)`: a rank-one translation, then both zero terms.
* `New.Exchange.lineTerm_pairWeil_levi`: if the line of `W'` is fixed or `W` and `V` have equal
  rank, they intertwine the Weil representations `New.pairWeil` on Levi elements, up to a scalar and
  a rescaling of the adele.
* `New.Exchange.tsum_lineTerm`: the theta sums over `E` of the two families agree, since they are
  the two mixed models of one hyperbolic plane.
* `New.Exchange.lineTermSplitting`, `New.Exchange.frameAt_lineTermSplitting`: the splittings behind
  the two models, and their frames.

Notions from other files:
* `New.Space`: a hermitian space over `E` with Gram matrix `J` and an adelic frame `x` that
  diagonalises `J` at every place; `𝒮 V` is its data space and `θ V` the theta functional on it.
* `New.Space.Splitting`: for `D : V.Splitting V₀ p`, dual isotropic frames `k`, `l` indexed by `p`
  and an isometric embedding `i` of `V₀` orthogonal to both, which together fill `V`.
* `New.Space.Splitting.zeroTerm`: the map `𝒮 V → 𝒮 V₀` that averages over the adelic span of `k`
  modulo its rational points; `D.slice x` is translation by `l x` followed by it.
* `New.Space.Splitting.levi`: the homomorphism sending `(m, g₀)` to the element that acts by `m` on
  the frame `k`, by `g₀` on `V₀` and by `m*⁻¹` on the frame `l`.
* `New.pairWeil W V a b`: the Weil representation of the two unitary groups on `𝒮 (W.hom V)`,
  twisted by the automorphic characters `a` and `b` of the determinants.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

namespace New.Exchange

/-!
## Coordinates on the radical and Levi factor of a line stabiliser

For a splitting `D : V'.Splitting V Unit` of `V'` into a hyperbolic plane and `V`, coordinates on
the stabiliser of the isotropic line: `New.Exchange.lineRadical` on the unipotent radical and
`New.Exchange.lineLevi` on the Levi factor.
-/

/-!
## Terms along a line in two models and Poisson's formula

Let `A` split `W'` as a hyperbolic plane plus `W`, and `X` split `V'` as a hyperbolic plane plus `V`
(`New.Space.Splitting`: isotropic dual frames `k`, `l` and an isometry `i`; `kAdelic`, `lAdelic`,
`iAdelic` are these in adelic coordinates, `kCoord`, `lCoord`, `iCoord` the forms that give the
three coordinates of a vector).
-/

section TwoLineTerms

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Kronecker _root_.Fintype _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.Function _root_.Function

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)

/-- Equivariance of `lineTerm` under Levi elements. `lineTerm A X β ξ` is the term at the adele `ξ`
from data on `Hom(W', V')` to data on `Hom(W, V)`, in one of two models chosen by `β`. Let the idele
`u` act on the line of `A` in `W'` and `c⁻¹` on that of `X` in `V'`, and assume that `u = 1` or that
`W` and `V` have equal rank. Apply these Levi elements (with `g`, `h` on `W`, `V`) in the
representation twisted by `a * upsilonU1`, with `upsilonU1` the fixed splitting character on
norm-one ideles. The result is the following, with `x = c * u`: replace `ξ` by `ξ x` if `β` holds
and by `ξ (star x)⁻¹` otherwise, apply `(g, h)` in the representation twisted by `a`, and multiply
by `√|u|^(2 card r + 2) / (a.spaceChar (card n) x * √|x|^(card n + 2))`, where the `+ 2` in the last
exponent is present only when `β` is false. Here `a.spaceChar k` is the idele character attached to
`a` in rank `k`, and `|·|` is the idele norm `ideleAbs`. -/
lemma lineTerm_pairWeil_levi {u : (𝔸 E)ˣ} (hu : u = 1 ∨ card r = card n) (a : AutChar E) (β : Bool)
    (ξ : 𝔸 E) (g : G E s) (c : (𝔸 E)ˣ) (h : G E t) (f : 𝒮 (W'.hom V')) :
    let x : (𝔸 E)ˣ := c * u
    lineTerm A X β ξ (pairWeil W' V' (a * upsilonU1) (a * upsilonU1)
        (A.levi (GeneralLinearGroup.scalar Unit u, g), lineLevi X (c, h)) f) =
      (√(ideleAbs u) ^ (2 * card r + 2) /
          ((a.spaceChar (card n)).val x * √(ideleAbs x) ^ (card n + (if β then 0 else 2))) : ℂ) •
        pairWeil W V a a (g, h) (lineTerm A X β (ξ * (if β then ↑x else star ↑x⁻¹)) f) := by
  intro x
  -- The zero terms along the lines of `X` and of `A` under a Levi point, for any partner `T`.
  have h_target {m : Type} [Fintype m] [DecidableEq m] {σ : m → ℤˣ} (T : Space E m σ)
      (b b' : AutChar E) (k : G E σ) (φ : 𝒮 (T.hom V')) :
      (X.homTarget T).zeroTerm (pairWeil T V' b (b' * upsilonU1) (k, lineLevi X (c, h)) φ) =
        (((b.spaceChar (card m)).val c : ℂ)⁻¹ * (√(ideleAbs c) ^ card m : ℂ)⁻¹) •
          pairWeil T V b b' (k, h) ((X.homTarget T).zeroTerm φ) := by
    simpa [lineLevi] using X.homTarget_zeroTerm_pairWeil T b b' _ h _
      (X.actsOnFrame_levi (.scalar _ c⁻¹) h) (iCoord_levi_iAdelic X _ h) k φ
  have h_source {m : Type} [Fintype m] [DecidableEq m] {σ : m → ℤˣ} (T : Space E m σ)
      (b b' : AutChar E) (k : G E σ) (φ : 𝒮 (W'.hom T)) :
      (A.homSource T).zeroTerm (pairWeil W' T (b * upsilonU1) b' (A.levi (.scalar _ u, g), k) φ) =
        (((b'.spaceChar (card m)).val u : ℂ)⁻¹ * √(ideleAbs u) ^ card m) •
          pairWeil W T b b' (g, k) ((A.homSource T).zeroTerm φ) := by
    simpa using A.homSource_zeroTerm_pairWeil T b b' _ g _
      (A.actsOnFrame_levi (.scalar _ u) g) (iCoord_levi_iAdelic A _ g) k φ
  -- The scalars given by the two laws agree with the stated one: if `u = 1` or the ranks are equal,
  -- the powers of the splitting character and of the norm at `u` match, by field arithmetic.
  obtain ⟨h_scalar_k, h_scalar_l⟩ :
      (((a * upsilonU1).spaceChar (card r')).val u : ℂ)⁻¹ * √(ideleAbs u) ^ card r' *
        (((a.spaceChar (card n)).val c : ℂ)⁻¹ * (√(ideleAbs c) ^ card n : ℂ)⁻¹) =
      √(ideleAbs u) ^ (2 * card r + 2) / ((a.spaceChar (card n)).val x * √(ideleAbs x) ^ card n) ∧
      (((a * upsilonU1).spaceChar (card n')).val c : ℂ)⁻¹ * (√(ideleAbs c) ^ card n' : ℂ)⁻¹ *
        (((a.spaceChar (card r)).val u : ℂ)⁻¹ * √(ideleAbs u) ^ card r) =
      √(ideleAbs u) ^ (2 * card r + 2) /
        ((a.spaceChar (card n)).val x * √(ideleAbs x) ^ (card n + 2)) := by
    obtain hu | hu := hu <;> simp [x, hu, A.card_eq, X.card_eq, AutChar.spaceChar, field, pow_add,
      baseChange_upsilonU1, circleChar_inv_apply, pow_mul', mul_pow, ideleAbs_nonneg_and_ne_zero]
  -- In each model move `ϱ` across `pairWeil`, which rescales `ξ`, then apply the two laws.
  cases β <;> simp [x, lineTerm, homSlice, rho_pairWeil, h_target, h_source, Matrix.mul_assoc,
    vecToMatrix_matrixToVec, lineLevi_inv_mul_kAdelic_mul_levi, lineLevi_inv_mul_lAdelic_mul_levi,
    smul_smul, h_scalar_k, h_scalar_l, -matrixToVec_smul]

/-- Each line term is the zero term for `planeSplitting` followed by the mixed term `slice`
(translation by `l`, then the zero term) of `planeModel W V β`, the model `β` of the hyperbolic
plane, at the vector with single coordinate `a`. -/
lemma lineTerm_eq_comp_zeroTerm (β : Bool) (a : 𝔸 E) :
    lineTerm A X β a =
      (planeModel W V β).slice (matrixToVec (scalar Unit a)) ∘L (planeSplitting A X).zeroTerm := by
  -- Both sides are a zero term in stages after the same translation.
  have h_zeroTerm : cond β ((A.homSource V').comp (X.homTarget W)).zeroTerm
      ((X.homTarget W').comp (A.homSource V)).zeroTerm =
      ((planeSplitting A X).comp (planeModel W V β)).zeroTerm := by
    -- The hypotheses of `zeroTerm_congr`: the frames `k` are orthogonal, the embeddings `i` equal.
    cases β <;> apply zeroTerm_congr <;>
      simp [planeModel, planeSplitting, removePlanes, Splitting.symm, Splitting.comp, hom,
        homSource, homTarget, conjTranspose_J, ← W'.J⁻¹.mul_assoc, ← Matrix.mul_assoc _ (i _),
        conjTranspose_nonsing_inv, conjTranspose_fromCols_eq_fromRows_conjTranspose,
        fromCols_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose, gram_kk, gram_ki,
        gram_kl, gram_lk, conjTranspose_kronecker,
        conjTranspose_transpose_eq_transpose_conjTranspose, ← mul_kronecker_mul, ← transpose_mul]
    -- `↓`: the Gram relation must fire before its product is reassociated.
    all_goals simp [Matrix.mul_assoc, ↓gram_ik]
  have h_point : ((planeSplitting A X).iAdelic * (planeModel W V β).lAdelic) *ᵥ
      matrixToVec (diagonal fun _ : Unit ↦ a) =
      a • matrixToVec (cond β (X.kAdelic * A.kCoord) (X.lAdelic * A.lCoord)) := by
    cases β <;> simp [planeSplitting_iAdelic_mul_planeModel_lAdelic, matrixToVec_smul,
      kronecker_mulVec_eq_matrixToVec, ← smul_eq_mul_diagonal, vecToMatrix_matrixToVec]
  ext1 f
  cases β <;> simp [lineTerm, homSlice, slice, ← zeroTerm_rho_iAdelic, ← zeroTerm_comp, h_point,
    ← h_zeroTerm]

/-- Poisson's formula along the line: the values of the theta functional `θ` at the line terms,
summed over the rational points `ξ : E`, have the same sum in the model `β` as in `true`. -/
lemma tsum_lineTerm (β : Bool) (f : 𝒮 (W'.hom V')) :
    ∑' ξ : E, θ (W.hom V) (lineTerm A X true (toAdele ξ) f) =
      ∑' ξ : E, θ (W.hom V) (lineTerm A X β (toAdele ξ) f) := by
  -- Both sums are the theta value of the zero term of `f` for `planeSplitting`.
  have h_sum (b : Bool) : ∑' ξ : E, θ (W.hom V) (lineTerm A X b (toAdele ξ) f) =
      θ (hyperbolicSum (Unit × Unit) (W.hom V)) ((planeSplitting A X).zeroTerm f) := by
    let _ : Unique (Unit × Unit) := Unique.mk' (Unit × Unit)
    let e : (Unit × Unit → E) ≃ E := Equiv.funUnique (Unit × Unit) E
    have h_point (ξ : E) : matrixToVec (scalar Unit (toAdele ξ)) = toAdele ∘ e.symm ξ :=
      funext fun _ ↦ by simp [e, matrixToVec]
    simp only [lineTerm_eq_comp_zeroTerm, h_point, ContinuousLinearMap.comp_apply]
    rw [← ((planeModel W V b).hasSum_theta_slice _).tsum_eq, ← e.symm.tsum_eq]
  rw [h_sum, h_sum]

/-- Each line term is the mixed term `slice` (translation by `l`, then the zero term) of
`lineTermSplitting`, the composite of `planeSplitting` and the model `β`, at the vector with last
coordinate `a` and all others `0`, transformed by the conjugate transpose of the inverse of the
basis `lineTermBasis` (`matrixToVec` reads a matrix as a vector). -/
lemma lineTerm_eq_slice (β : Bool) (a : 𝔸 E) :
    lineTerm A X β a = (lineTermSplitting A X β).slice
      ((lineTermBasis W V)⁻¹.valᴴ *ᵥ (0 ⊕ᵥ matrixToVec (scalar Unit a))) := by
  -- Both sides are one zero term, taken in stages, after the same translation.
  have h_point (v : Unit × Unit → 𝔸 E) :
      ((lineTermSplitting A X β).lAdelic * (lineTermBasis W V)⁻¹.valᴴ) *ᵥ (0 ⊕ᵥ v) =
        ((planeSplitting A X).iAdelic * (planeModel W V β).lAdelic) *ᵥ v := by
    simp [lineTermSplitting, lineTermBasis, Splitting.comp, lAdelic, iAdelic, ← map_inv,
      ratMap_mul_toAdele, fromCols_map, fromBlocks_conjTranspose, fromCols_mul_fromBlocks,
      Matrix.mul_assoc, -coe_units_inv]
  ext1 f
  simp [lineTerm_eq_comp_zeroTerm, slice, ← h_point, lineTermSplitting, ← zeroTerm_rho_iAdelic,
    ← zeroTerm_comp, -coe_units_inv]

end TwoLineTerms

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.DualPair.ThetaIntegrals
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Exchange.submatrix_id_mul _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Terms of theta kernels at rational matrices and basic laws of theta integrals

This file studies the theta kernel `New.pairTheta S T α β f` of a pair of hermitian spaces (S, T)
and the theta integral `New.Exchange.thetaIntegral S T α β f`, which is its integral over `[U(T)]`.
When S is split along an isotropic subspace (`New.Space.Splitting`), the terms of the kernel at
rational matrices are invariant under (x, h) ↦ (γ x, γ h) for rational γ in U(T). Some results
concern data with real part a Fock vector `v`, finite part `y ↦ φ (π y)` at the places `A` (where
`π` reads the components at `A`), and the vacuum elsewhere. For such data the file describes how the
two unitary groups act.

## Main definitions and results

* `New.Space.Splitting.exists_tsum_thetaTerm_le`: the terms are absolutely summable, with moderate
  growth in h.
* `New.Space.Splitting.exists_tsum_thetaTerm_schrodingerOp_le`: under a support condition on Ψ the
  sum of their absolute values is bounded in h.
* `New.Space.Splitting.hasIntegrableTerms_integrated_schrodingerOp`: so this sum is integrable over
  the adelic quotient of U(T) (`New.Space.Splitting.HasIntegrableTerms`).
* `New.Exchange.ReadsAt.pairWeil_localDatum_of_mem_stdLevel`, `New.Exchange.thetaIntegral_pairWeil`:
  how the two unitary groups act.
* `New.Exchange.IsTargetBounded`: a growth bound on the kernel, under which the integral is linear
  in the datum (`New.Exchange.exists_linear_thetaIntegral`) and automorphic
  (`New.Exchange.IsTargetBounded.isAutFunction_thetaIntegral`).
* `New.Exchange.ReadsAt.isTargetBounded`: the bound holds when `F ≠ 0`, `v` has all moments finite
  and `φ` is locally constant of compact support and vanishes off the right invertible matrices.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.pairWeil`: The action ω_{a,b}(g, h) = a(det h) b(det g)⁻¹ ω(x ↦ hxg⁻¹) on 𝒮(Hom(S, T)).
* `New.Space.integrated`, `New.Space.schrodingerOp`: The operators f ↦ v ⊗ f for a Fock vector v and
  f ↦ Ψ ⊗ f for a function Ψ on finite adelic vectors.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

/-!
## Terms of the theta kernel at rational matrices

Let S be split along an isotropic subspace (`New.Space.Splitting`, with frames k, l and complement
i). For a rational matrix x, `New.Space.Splitting.thetaTerm` is the term θ((ω(g, h) f)[x]) of the
theta kernel of the pair (S, T), where the slice f ↦ f[x] is `New.Space.Splitting.homSlice`.
-/

namespace New.Space.Splitting

open _root_.Complex _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.ContinuousLinearMap

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' n₀ p : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₀]
  [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s' : n' → ℤˣ} {s₀ : n₀ → ℤˣ}
  {S : Space E n s} {S₀ : Space E n₀ s₀} (D : S.Splitting S₀ p) (T : Space E n' s')
  (a b : AutChar E) (f : 𝒮 (S.hom T)) (g : G E s) (γ : U T.J) (x : Matrix n' p E) (h : G E s')

/-- For a rational point γ of U(T), the term `New.Space.Splitting.thetaTerm` is unchanged when (x,
h) is replaced by (γ x, γ h). -/
lemma thetaTerm_ratEmbed_mul :
    D.thetaTerm T a b f g ((γ : Matrix n' n' E) * x) (T.ratEmbed γ * h) =
      D.thetaTerm T a b f g x h := by
  -- θ F is the value of F at 0, and the rational point (1, γ) acts by a linear substitution
  have h_rat (c : AutChar E) (F : 𝒮 (S₀.hom T)) :
      θ (S₀.hom T) (pairWeil S₀ T c b (1, T.ratEmbed γ) F) = θ (S₀.hom T) F := by
    rw [theta_apply, theta_apply, pairWeil_of_mem_Gamma S₀ T c b (one_mem _) ⟨γ, rfl⟩, mulVec_zero]
  unfold thetaTerm
  -- ω(g, γh) = ω(1, γ) ω(g, h), and 1 is a Levi element: `homSlice_levi` moves γ⁻¹ onto γx
  rw [← one_mul g, ← Prod.mk_mul_mk, ← rep_apply_apply, ← div_mul_cancel a, ← D.levi.map_one,
    homSlice_levi, ← map_inv, adeleMatrix_ratEmbed, ← ratMap, ratMap_mul_toAdele, map_smul]
  -- the Levi element 1 has determinant 1, so the scalar of `homSlice_levi` is 1
  simp [h_rat]

end New.Space.Splitting

/-!
## The theta integral: group actions, linearity and automorphy

`New.Exchange.IsSchwartzVector v` says that all moments of the Fock vector `v` are finite.
`New.schwartzBruhat U` is the space of locally constant functions with compact support that vanish
outside `U`.
-/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Space _root_.CompactlyCoherentSpace

variable {E : Type} {n n' : Type} {F : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {μ : NumberField.InfinitePlace E → ℤ} (S : Space E n s) (T : Space E n' s')
  -- `v` is the real part of a datum: a vector of the Fock model of `Hom(S, T)` at the real places
  {v : Fock.fockSpace (realSigns E (homSigns s s'))} [SemilocalField F]
  {A : Set (FinPlace E)} {φ : Matrix n' n F → ℂ} {π : 𝔸f E →+* F} {U : Set (Matrix n' n F)}
  (𝔠 : SplitTameChar E μ)

/-! ### A growth bound, and linearity of the theta integral -/

variable {S T} {α β : AutChar E} {f : 𝒮 (S.hom T)} {g : Gf E n} {h : Gf E n'}

/-! ### The action of the two unitary groups -/

/-- Let `π` read the components at `A` and `φ` be locally constant of compact support. The datum
`localDatum S T v φ r` has real part `v`, finite part `y ↦ φ (π y)` at the places of `A` and the
vacuum elsewhere. A pair `(g, h)` of finite elements that stabilise the standard lattices moves
`φ` to `x ↦ φ (π(h⁻¹) * x * π(g))`, up to the scalar `α(det h) · β(det g)⁻¹`. -/
lemma ReadsAt.pairWeil_localDatum_of_mem_stdLevel (r : ReadsAt A π) (hφ : φ ∈ schwartzBruhat U)
    (hg : g ∈ stdLevel E n) (hh : h ∈ stdLevel E n') :
    pairWeil S T α β (g, h) (localDatum S T v φ r) =
      (α.val (detFin s' h) * (β.val (detFin s g))⁻¹).val •
        localDatum S T v (fun x : Matrix n' n F ↦ φ (h⁻¹.val.val.map π * x * g.val.val.map π))
          r := by
  -- An integral pair moves the function `φ` and the vacuum together
  -- (`pairWeil_schrodingerOp_of_mem`), and it acts on the vacuum by the stated scalar
  -- (`pairWeil_eq_smul_of_projOn_eq`); `π` is multiplicative on matrices.
  simp [pairWeil_schrodingerOp_of_mem r.disjoint_star (hΨ := r.isSchwartzBruhat hφ),
    pairWeil_eq_smul_of_projOn_eq ⊤, hg, hh]

/-! ### Automorphy, and data that satisfy the growth bound -/

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.ConstantTerm
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.localChar_det _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Modulus.factor_reductionGL _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_liftMod _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Rows.reductionGL_surjective _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.modKernelBilin_apply _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The constant term of a theta integral, unfolded along isotropic lines

The constant term, along an isotropic line of the source space `W'`, of the theta kernel and of the
theta integral over the unitary group of the target space.

* `New.Exchange.constTermAt`: the term of a rational vector of the target; it is 0 unless the vector
  is isotropic.
* `New.Exchange.hasSum_constTermAt`, `New.Exchange.integral_thetaIntegral_lineRadical`: the constant
  term of the theta kernel is the sum of these, and, if the kernel is bounded on the target group
  (`IsTargetBounded`), that of the theta integral is the integral of this sum over the target group.
* `New.Exchange.radicalSubgroup`, `New.Exchange.radicalHaar`: the radical of the stabiliser of a
  line of the target space and its Haar measure; `New.Exchange.lintegral_radicalHaar_conj_lineLevi`
  gives the module of conjugation by the Levi factor.
* `New.Exchange.exists_unfold_constant_term`: if the term of the zero vector vanishes and the
  integrand is integrable, the sum unfolds along the isotropic lines (one orbit, by Witt's theorem)
  to an integral in Iwasawa coordinates.

Throughout, `A : W'.Splitting W Unit` writes the source space `W'` as a hyperbolic plane plus `W`.
Where the target space is `V'`, it is split in the same way by `X : V'.Splitting V Unit`, and
`splittingLine X` is the isotropic line spanned by the vector `X.k`. The bracket `[U(V)]` denotes
the quotient of the adelic unitary group `G E t` of `V` by its rational points.

Notions from other files:
* `New.Space.Splitting`: A decomposition V = (lE^p ⊕ kE^p) ⊥ iV₀ over E: isotropic frames l, k with
  l*Jk = 1, an isometry i from V₀ orthogonal to both, and rk V = rk V₀ + 2p.
* `New.Space.Splitting.radicalElement`, `New.Exchange.lineRadical`, `New.Exchange.lineLevi`:
  elements of the unipotent radical and of the Levi factor of the stabiliser of the isotropic line.
* `New.Space.Splitting.homSlice`: The term f[x], a datum on Hom(W, V), of a datum f on Hom(W', V)
  at the value x on k; θ(f) is the sum of the θ(f[x]) over rational x, and
  `New.Space.Splitting.thetaTerm` is θ((ω(g, h) f)[x]), with ω the Weil representation
  `New.pairWeil` of the pair.
* `New.pairTheta`, `New.Exchange.thetaIntegral`: the theta kernel θ(ω(g, h) f) and its integral
  over h in [U(V)].
* `New.Exchange.lineTerm`: for an adele ξ, the map `lineTerm A X true ξ` from data on Hom(W', V') to
  data on Hom(W, V) sends f to the zero term (the mean along the line of `X`) of the term
  f[ξ • X.k]; the model `false` does the same with the roles of the two lines exchanged.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Units _root_.MulAction _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Submodule _root_.Pointwise _root_.GRHReadable.Function _root_.Function _root_.Equiv _root_.GRHReadable.New.WeilData

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
  (a b : AutChar E)

section Lines

variable (f : 𝒮 (W'.hom V')) (g : G E s')

/-- The sum of the terms `constTermAt` of the datum `f` moved by `(g, h)`, over the rational
vectors that span `y`. -/
def lineSum (y : Submodule E (r' → E)) (h : G E t') : ℂ :=
  ∑' x : (fun x : r' → E ↦ E ∙ x) ⁻¹' {y},
    constTermAt A (replicateCol Unit x.val) (pairWeil W' V' a b (g, h) f)

/-- Moving a datum `f` by an element of the radical of the stabiliser of the isotropic line of `X`
in the Weil representation `pairWeil` does not change `lineTerm A X true ξ f`, the zero term along
that line of the term of `f` at `ξ • X.kAdelic`. -/
lemma lineTerm_pairWeil_radicalElement (ξ : 𝔸 E) (x : Matrix r Unit (𝔸 E))
    (y : Matrix Unit Unit (𝔸 E)) :
    lineTerm A X true ξ (pairWeil W' V' a b (1, X.radicalElement x y) f) =
      lineTerm A X true ξ f := by
  -- Move `X.radicalElement x y` through `A.homSlice`, where it fixes `X.kAdelic`, and through the
  -- zero term along `X`, where its Levi part is `(1, 1)`.
  have h_char (c : AutChar E) : c / upsilonU1 * upsilonU1 ^ Fintype.card Unit = c := by simp
  have h_source (z : Matrix r' Unit (𝔸 E)) :
      A.homSlice V' z (pairWeil W' V' a b (1, X.radicalElement x y) f) =
        pairWeil W V' (a / upsilonU1) b (1, X.radicalElement x y)
          (A.homSlice V' ((X.radicalElement x y)⁻¹.adeleMatrix * z) f) := by
    have h_levi := A.homSlice_levi V' (a / upsilonU1) b 1 1 (X.radicalElement x y) z f
    rw [h_char, Prod.mk_one_one, map_one] at h_levi
    simp [h_levi]
  obtain ⟨h_frame, h_block⟩ : X.ActsOnFrame (X.radicalElement x y) 1 ∧
      X.iCoord * ((X.radicalElement x y).adeleMatrix * X.iAdelic) = 1 :=
    X.exists_eq_radicalElement_iff.1 ⟨x, y, rfl⟩
  have h_zero (a' : AutChar E) (f' : 𝒮 (W.hom V')) :
      (X.homTarget W).zeroTerm (pairWeil W V' a' b (1, X.radicalElement x y) f') =
        (X.homTarget W).zeroTerm f' := by
    have h_law := X.homTarget_zeroTerm_pairWeil W a' (b / upsilonU1) (X.radicalElement x y) 1 1
      h_frame (h_block.trans G.adeleMatrix_one.symm) 1 f'
    rw [h_char] at h_law
    simp [h_law, Prod.mk_one_one]
  simp [lineTerm, h_source, h_zero, radicalElement_inv, actsOnFrame_radicalElement]

/-- Suppose the term `constTermAt A 0` of the zero vector in the constant term of
`pairWeil W' V' a b (g, h) f` vanishes. Suppose also that the subspace `y` has nonzero `lineSum`,
the sum of the terms `constTermAt A` of this datum over the rational vectors spanning `y`. Then `y`
is spanned by a nonzero isotropic vector, so by Witt's theorem a rational point of the unitary group
`U V'.J` moves it to the isotropic line `splittingLine X` spanned by `X.k`. -/
lemma splittingLine_mem_orbit {h : G E t'}
    (h_zero : constTermAt A 0 (pairWeil W' V' a b (g, h) f) = 0) {y : Submodule E (r' → E)}
    (hy : lineSum A a b f g y h ≠ 0) : splittingLine X ∈ orbit (U V'.J) y := by
  obtain ⟨⟨x, rfl⟩, hx⟩ : ∃ x : (fun x : r' → E ↦ E ∙ x) ⁻¹' {y},
      constTermAt A (replicateCol Unit x.val) (pairWeil W' V' a b (g, h) f) ≠ 0 :=
    not_forall.1 fun h_all ↦ hy (by simp only [lineSum, h_all, tsum_zero])
  have hx_ne : x ≠ 0 := fun hx_zero ↦ hx (by simpa [hx_zero] using h_zero)
  have hx_iso : (replicateCol Unit x)ᴴ * V'.J * replicateCol Unit x = 0 :=
    by_contra fun h_ne ↦ hx (ite_eq_right h_ne)
  obtain ⟨γ, hγ⟩ : ∃ γ : U V'.J, γ.val.val * replicateCol Unit x = X.k :=
    V'.witt (.of_ne_zero hx_ne) ⟨_, X.gram_lk⟩ (by rw [hx_iso, X.gram_kk])
  have h_col : γ • x = X.k.col () := congrArg (fun M ↦ M.col ()) hγ
  exact ⟨γ, by simp [splittingLine, ← h_col, Subgroup.smul_def, Units.smul_def, smul_span]⟩

end Lines

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.RealConeIntegral
attribute [-instance] _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The real cone integral

The archimedean Tate integral of a Fock vector over the cone of real isotropic vectors of
`V' = V ⊕ H`, and its convergence in every moment for positive real exponents.

Throughout, `A` and `X` split a hyperbolic plane off `W'` and `V'`, with complements `W` and `V`.

* `PairFock E s t` is the Fock space of `Hom(W, V)` at the infinite places, the type
  `fockSpace (realSigns E (homSigns s t))` that `coneIntegrand` takes values in.
* `lineTermReal A X β a` maps the Fock space of `Hom(W', V')` to that of `Hom(W, V)`; it is the
  archimedean part of the term at `a` in Poisson's formula on the line, on the side that the Boolean
  `β` names.
* `fockMoment N v = ∫ (1 + ‖y‖) ^ N ‖v y‖ dy` is the `N`-th moment of `v`, and `IsSchwartzVector v`
  says that all moments of `v` are finite.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.Fock _root_.Fintype _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ENNReal _root_.GRHReadable.New.Space
variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
  [IsBaseAdapted A] [IsBaseAdapted X] (μ : InfinitePlace E → ℤ)

omit [WeilData E] in
lemma continuous_ideleAbs_realIdele :
    Continuous fun a : (InfinitePlace E → ℂ)ˣ ↦ ideleAbs (realIdele a) :=
  continuous_ideleAbs.comp ((Continuous.prodMk_left (Y := 𝔸f E) 1).units_map _)

/-- The cone integral formed with the terms on the other side of Poisson's formula on the line. -/
def dualCone (z : ℝ) (v : PairFock E s' t') : PairFock E s t :=
  ∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ, coneIntegrand A X μ false z v p ∂haar.prod haar

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.FiniteTateIntegral
attribute [-instance] _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Products of `L`-values and Tate's integral at the finite places

This file defines the product `L_*` of partial Hecke `L`-values of a split tame character and the
factor `L♯`, a single value `|L^S(z, ν)|` times powers of the `q_w`. It proves the recursions for
`L_*`, in which `L♯ ^ 2` is the factor. It defines the finite factor `New.Exchange.lineFinFactor` of
the datum along the line. For `x > 1` it computes Tate's integral over the finite ideles as a
partial `L`-value. It also proves a lemma that unfolds a sum over `Eˣ` against the integral over the
idele classes, in the variable `a` or `ā⁻¹` of either side of Poisson's formula.

## Main definitions and results

* `New.Exchange.lValueProd_succ`: The recursion `L_*(z + 1) = L♯(z + 1) ^ 2 * L_*(z)` for natural
  `z`.
* `New.Exchange.integral_finTateIntegrand`: For `x > 1` and a Haar measure `ρ`, Tate's integrand
  `finTateIntegrand 𝔠 x` over the finite ideles is integrable. It is the finite factor times the
  base change of `ν = 𝔠.character` times the `x`-th power of the module. Its integral is the partial
  `L`-value `L^S(x, ν)`, for `S = 𝔠.ramifiedPlaces`, times the `ρ`-volume of the unit ideles
  `idelesUnitOff ∅`.

Notions from other files:
* `𝔠 : SplitTameChar E μ` is a character `𝔠.character` of `[U(1)]` of positive weight `μ`, tamely
  ramified exactly on a finite set `𝔠.ramifiedPlaces` of places disjoint from its conjugate;
  `𝔠.semilocalChar` is `t ↦ ν(t / t̄)` on the product `LocProd 𝔠.ramifiedPlaces` of the completions
  at `𝔠.ramifiedPlaces`.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

namespace New.Exchange

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Space _root_.Fintype _root_.Real _root_.Complex _root_.GRHReadable.Set _root_.Set
open _root_.NumberField (InfinitePlace)

section

variable {E : Type} [Field E] [CMType E] {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)

/-! ### Products of `L`-values -/

/-- The recursion `L_*(z + 1) = L♯(z + 1) ^ 2 * L_*(z)` for natural `z`. -/
theorem lValueProd_succ (z : ℕ) :
    lValueProd 𝔠.ramifiedPlaces 𝔠.character (z + 1) = lSharp 𝔠 (z + 1) ^ 2 * lValueProd
      𝔠.ramifiedPlaces 𝔠.character z := by
  let Q : ℝ := ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ)
  have h_norm : ((∏ᶠ w ∈ (𝔠.ramifiedPlaces : Set (FinPlace E)), FinPlace.q w : ℕ) : ℝ) = Q := by
    rw [finprod_mem_coe_finset, Nat.cast_prod, ← Finset.prod_coe_sort]
  have h_power : (Q ^ ((z : ℝ) + 1 - 1 / 2)) ^ 2 = Q ^ (2 * z + 1) := by
    rw [← rpow_mul_natCast (by positivity), ← rpow_natCast]
    grind
  rw [lValueProd, lValueProd, lSharp, finsetProd_rpow _ _ fun w _ ↦ Nat.cast_nonneg _, mul_pow,
    h_power, h_norm, Finset.prod_Icc_succ_top (by simp), Nat.cast_succ]
  ring

/-! ### Tate's integral at the finite places -/

lemma lineFinFactor_zero (p : LocProd 𝔠.ramifiedPlaces) : lineFinFactor 𝔠 p 0 = 0 := by
  simp [lineFinFactor, invOnUnits, IsIntegralUnit]

/-- There is a finite idele `c` of module `∏_{w ∈ S} q_w⁻¹`, `S = 𝔠.ramifiedPlaces`, such that the
finite factor shifted by the uniformisers `ϖ` at `S` is the translate by `c` of the unshifted
one. -/
lemma exists_lineFinFactor_uniformizer_eq : ∃ c : (𝔸f E)ˣ,
    finIdeleAbs c⁻¹ = ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ∧
    ∀ a : 𝔸f E, lineFinFactor 𝔠 ϖ.val a = lineFinFactor 𝔠 1 (a * c) := by
  classical
  -- `c` is `1` at the places outside `S̄`, and `c̄` is the uniformiser at `S`.
  obtain ⟨c, hc_one, hc_star, hc_abs⟩ := exists_idele_star_eq_uniformizer 𝔠
  have hc_eval : evalPlaces 𝔠.ramifiedPlaces c = 1 := funext fun w ↦
    hc_one w (𝔠.star_notMem w w.prop)
  refine ⟨c, hc_abs, fun a ↦ ?_⟩
  -- Off `S̄` the components of `c` are `1`, so `c` does not change the integrality condition.
  have h_int : idem (conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)))ᶜ * (a * c) ∈ Ô E ↔
      idem (conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)))ᶜ * a ∈ Ô E := by
    simp +contextual [idem_mul_mem_Ô, finAdele_mul_apply, hc_one]
  simp only [lineFinFactor, h_int, map_mul, star_mul', hc_eval, hc_star, mul_one]

/-- On the support of the finite factor an adele is integral off `S ∪ S̄` and a unit at `S ∪ S̄`,
where `S = 𝔠.ramifiedPlaces`. -/
lemma valuation_of_lineFinFactor_ne_zero {a : 𝔸f E} (ha : lineFinFactor 𝔠 1 a ≠ 0) :
    (∀ w ∉ conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)), Valued.v (a w) ≤ 1) ∧
      ∀ w ∈ conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)), Valued.v (a w) = 1 := by
  -- The condition of the `if` holds, and numerator and denominator are both nonzero.
  obtain ⟨h_int, h_unit, h_unit_star⟩ : idem (conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)))ᶜ *
    a ∈ Ô E ∧
      IsIntegralUnit (evalPlaces 𝔠.ramifiedPlaces a) ∧ IsIntegralUnit
        (evalPlaces 𝔠.ramifiedPlaces (star a)) := by
    simp only [lineFinFactor, invOnUnits, mul_one] at ha
    grind
  rw [isIntegralUnit_iff_v_eq_one] at h_unit h_unit_star
  refine ⟨idem_mul_mem_Ô.1 h_int, fun w hw ↦ hw.elim (fun hw ↦ h_unit ⟨w, hw⟩) fun hw ↦ ?_⟩
  -- The valuation of `a` at `w` is that of `ā` at the conjugate place, which lies in `S`.
  have h_star : Valued.v ((star a) (star w)) = 1 := h_unit_star ⟨star w, hw⟩
  rwa [v_star_apply, star_star] at h_star

/-- On the finite ideles that are units at all places, the finite factor is the inverse of the
finite part of the base change `x ↦ ν(x / x̄)` of `ν = 𝔠.character`. -/
lemma lineFinFactor_mul_finPart {u : (𝔸f E)ˣ} (hu : u ∈ idelesUnitOff ∅) :
    lineFinFactor 𝔠 1 u * 𝔠.character.baseChange.finPart u = 1 := by
  rw [lineFinFactor, ite_eq_left (idem_mul_mem_Ô.2 fun w _ ↦
    (mem_idelesUnitOff.1 hu w (by simp)).le),
    mul_one, div_mul_eq_mul_div, 𝔠.invOnUnits_mul_finPart_div_star_eq_one hu]

/-- On integral adeles the finite factor depends only on the components at `S ∪ S̄`,
`S = 𝔠.ramifiedPlaces`. -/
lemma lineFinFactor_congr {a a' : 𝔸f E} (ha : a ∈ Ô E) (ha' : a' ∈ Ô E)
    (h_eq : ∀ w ∈ conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)), a' w = a w) :
    lineFinFactor 𝔠 1 a' = lineFinFactor 𝔠 1 a := by
  have h_eval : evalPlaces 𝔠.ramifiedPlaces a' = evalPlaces 𝔠.ramifiedPlaces a := funext fun w ↦
    h_eq w (by simp)
  have h_eval_star : evalPlaces 𝔠.ramifiedPlaces (star a') = evalPlaces 𝔠.ramifiedPlaces (star a) :=
    funext fun w ↦ by simp [evalPlaces, evalAt_apply, finAdele_star_apply, h_eq]
  have h_int {x : 𝔸f E} (hx : x ∈ Ô E) :
      idem (conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)))ᶜ * x ∈ Ô E :=
    idem_mul_mem_Ô.2 fun w _ ↦ mem_Ô.1 hx w
  rw [lineFinFactor, lineFinFactor, ite_eq_left (h_int ha), ite_eq_left (h_int ha'), h_eval,
    h_eval_star]

/-- The integrand of Tate's integral over the finite ideles: the finite factor times the base change
of `𝔠.character` times the `x`-th power of the module. -/
def finTateIntegrand (x : ℝ) (a : (𝔸f E)ˣ) : ℂ :=
  lineFinFactor 𝔠 1 a * 𝔠.character.baseChange.finPart a * (finIdeleAbs a ^ x : ℝ)

/-- For `x > 1` and a Haar measure `ρ`, Tate's integrand `finTateIntegrand 𝔠 x` over the finite
ideles is integrable. It is the finite factor times the base change of `ν = 𝔠.character` times the
`x`-th power of the module. Its integral is the partial `L`-value `L^S(x, ν)`, for
`S = 𝔠.ramifiedPlaces`, times the `ρ`-volume of the unit ideles `idelesUnitOff ∅`. -/
lemma integral_finTateIntegrand (ρ : Measure (𝔸f E)ˣ) [IsHaarMeasure ρ] {x : ℝ} (hx : 1 < x) :
    Integrable (finTateIntegrand 𝔠 x) ρ ∧
      ∫ a : (𝔸f E)ˣ, finTateIntegrand 𝔠 x a ∂ρ = 𝔠.character.L 𝔠.ramifiedPlaces x * ρ.real
        (idelesUnitOff (K := E) ∅) := by
  -- The finite factor satisfies the three conditions on the test function of Tate's integral.
  obtain ⟨-, h_tate⟩ := 𝔠.hasWeight.isHeckeOfType.tate_integral (conjClosure 𝔠.ramifiedPlaces)
    (fun a ↦ lineFinFactor 𝔠 1 a) univ ρ isOpen_univ (mem_univ 1)
    (h_supp := fun a ↦ valuation_of_lineFinFactor_ne_zero 𝔠)
    (h_units := fun u hu ↦ by simp [lineFinFactor_mul_finPart 𝔠 hu])
    (h_local := fun a a' ↦ lineFinFactor_congr 𝔠)
  unfold finTateIntegrand AutChar.L
  simpa only [inter_univ] using h_tate x hx

/-! ### Unfolding over the idele classes -/

lemma realIdele_mul_finIdeleIncl_ideleParts (a : (𝔸 E)ˣ) :
    realIdele (ideleParts E a).1 * finIdeleIncl (ideleParts E a).2 = a :=
  Units.ext (Prod.fst_mul_snd _)

variable (E) in
/-- The principal ideles can be listed by a bijection `J` from `Eˣ` so that the Poisson variable
(`a` or `ā⁻¹`) at the idele `J ξ` is the principal idele of `ξ`. -/
lemma exists_equiv_principalAdeleUnits (β : Bool) : ∃ J : Eˣ ≃ principalAdeleUnits E,
    ∀ ξ : Eˣ, poissonVariable E β (J ξ) = principalAdeleUnit ξ := by
  let J : Eˣ ≃ principalAdeleUnits E :=
    .ofInjective principalAdeleUnit (Units.map_injective (toAdele (E := E)).injective)
  cases β
  · -- List by `ξ ↦ ξ̄⁻¹`; conjugation commutes with the embedding of `E` in the adeles.
    refine ⟨(Equiv.inv Eˣ * starMulAut.toEquiv).trans J, fun ξ ↦ ?_⟩
    have h_star : star (principalAdeleUnit (star ξ)⁻¹) = (principalAdeleUnit ξ)⁻¹ :=
      Units.ext (eq_star_of_eq_star (star_toAdele _).symm).symm
    change poissonVariable E false (principalAdeleUnit (star ξ)⁻¹) = principalAdeleUnit ξ
    rw [poissonVariable_false, h_star, inv_inv]
  · exact ⟨J, fun ξ ↦ rfl⟩

/-- Unfolding a sum over `Eˣ` against the integral over the idele classes (computed by the
measure `quotMeasure` on the ideles), with parameters in two further measure spaces `Y₁` and `Y₂`.
Suppose that Haar measure on the ideles, read in the variable `poissonVariable E β a` (`a` or `ā⁻¹`)
and split by `ideleParts` into the archimedean and the finite part, is the product of Haar measure
and `ρ`. If the term at `ξ` of `Θ` is a product `Z * ζ` of integrable functions of the two parts of
`ξ * poissonVariable E β a * c`, then `Θ` is integrable and its integral is the product of the
integrals of `Z` and `ζ`. -/
lemma integral_ideleClass_tsum {β : Bool} {ρ : Measure (𝔸f E)ˣ} [SFinite ρ]
    (hρ : MeasurePreserving ((poissonVariable E β).trans (ideleParts E)) haar (haar.prod ρ))
    {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₁ : Measure Y₁} {m₂ : Measure Y₂}
    [SFinite m₁] [SFinite m₂] {Z : Y₁ × Y₂ × (InfinitePlace E → ℂ)ˣ → ℂ} {ζ : (𝔸f E)ˣ → ℂ}
    (hZ : Integrable Z (m₁.prod (m₂.prod haar))) (hζ : Integrable ζ ρ) (c : (𝔸 E)ˣ)
    {Θ : ((𝔸 E)ˣ × Y₁) × Y₂ → ℂ}
    (hΘ : ∀ (a : (𝔸 E)ˣ) (y₁ : Y₁) (y₂ : Y₂), Θ ((a, y₁), y₂) = ∑' ξ : Eˣ,
      Z (y₁, y₂, (ideleParts E (principalAdeleUnit ξ * poissonVariable E β a * c)).1) *
        ζ (ideleParts E (principalAdeleUnit ξ * poissonVariable E β a * c)).2) :
    Integrable Θ ((((principalAdeleUnits E).quotMeasure haar).prod m₁).prod m₂) ∧
      ∫ p : ((𝔸 E)ˣ × Y₁) × Y₂, Θ p ∂(((principalAdeleUnits E).quotMeasure haar).prod m₁).prod m₂ =
        (∫ p : Y₁ × Y₂ × (InfinitePlace E → ℂ)ˣ, Z p ∂m₁.prod (m₂.prod haar)) *
          ∫ a : (𝔸f E)ˣ, ζ a ∂ρ := by
  let j : (𝔸 E)ˣ ≃ₜ* (𝔸 E)ˣ := poissonVariable E β
  set m := (((principalAdeleUnits E).quotMeasure haar).prod m₁).prod m₂
  -- The idele classes times the principal ideles give the ideles; translate, then split.
  let φ (q : (𝔸 E)ˣ × principalAdeleUnits E) : (InfinitePlace E → ℂ)ˣ × (𝔸f E)ˣ :=
    ideleParts E (j (q.2 • q.1 * j.symm c))
  let T : (((𝔸 E)ˣ × Y₁) × Y₂) × principalAdeleUnits E →
      (Y₁ × Y₂ × (InfinitePlace E → ℂ)ˣ) × (𝔸f E)ˣ :=
    fun (((a, y₁), y₂), ξ) ↦ ((y₁, y₂, (φ (a, ξ)).1), (φ (a, ξ)).2)
  have hφ : MeasurePreserving φ (((principalAdeleUnits E).quotMeasure haar).prod count)
      (haar.prod ρ) := hρ.comp (measurePreserving_orbitMeasure.mul_right _ (j.symm c))
  have hT : MeasurePreserving T (m.prod count) ((m₁.prod (m₂.prod haar)).prod ρ) :=
    measurePreserving_prod_parameters hφ m₁ m₂
  obtain ⟨J, hJ⟩ := exists_equiv_principalAdeleUnits E β
  have h_sum : Θ = fun p ↦ ∫ ξ, Z (T (p, ξ)).1 * ζ (T (p, ξ)).2 ∂count := by
    funext ⟨⟨a, y₁⟩, y₂⟩
    rw [hΘ, integral_count_eq_tsum, ← J.tsum_eq]
    simp [T, φ, Subgroup.smul_def, hJ, j]
  obtain ⟨h_int, h_value⟩ : Integrable (fun q ↦ Z (T q).1 * ζ (T q).2) (m.prod count) ∧
      ∫ p, ∫ ξ, Z (T (p, ξ)).1 * ζ (T (p, ξ)).2 ∂count ∂m =
        ∫ z, Z z.1 * ζ z.2 ∂(m₁.prod (m₂.prod haar)).prod ρ := hT.fubini (hZ.mul_prod hζ)
  rw [h_sum, ← integral_prod_mul]
  exact ⟨h_int.integral_prod_left, h_value⟩

end

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.LineGaussSums
attribute [-instance] _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.schwartzBruhat end GRHReadable.New.schwartzBruhat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Standard partners, shear invariance, Gauss sums along lines and coefficients of lifts

Let `s` be an integral `b × n` matrix over a semilocal field (`New.SemilocalField`) with compact
open subring `O`, and let `χ` be a character; where `χ` is tame (`TameLocalChar`), `invOnUnits χ` is
locally constant and `χ` has absolute value one on units of `O`. The file constructs the standard
pair of partners attached to `s`. Finally it describes the Fourier coefficients `H.centreCoeff T`
along a splitting `H` of a hermitian space `X` of an equivariant lift `𝒟`
(`New.Exchange.IsEquivariantLift`) on a space `M` of local data.

## Main definitions and results

* `New.stdColDatum`: `y ↦ χ⁻¹ (det (s y))` for integral `y` with `det (s y)` a unit of `O`, else
  zero.
* `New.stdRowDatum`: `x ↦ χ⁻¹ (det (s; x))` if `s` stacked on `x` lies in `GL_n(O)`, else zero.
* `New.areMatched_stdRowDatum_stdColDatum`: these two are partners (`New.AreMatched`): they are
  carried by the blocks of rows of `k⁻¹` and of columns of `k`, for `k ∈ GL_n(O)`, and their values
  there differ by the factor `χ (det k)`.
* `New.Exchange.map_shear_stdColDatum_eq`: if a linear form is invariant, on a space `M` of
  Schwartz–Bruhat functions, under the shears `y ↦ y + u z s y`, then it takes the same value on the
  standard datum `New.stdColDatum χ s` and on its composite with `y ↦ y + u r y`, when both lie in
  `M`, `s` is integral, `s u = 0` and `r u = 0`.
* `New.Exchange.exists_lineTerm_localDatum`: the operator `New.Exchange.lineTerm`, the term along a
  line split off each of two hermitian spaces, sends a standard datum for the large pair of spaces
  to a scalar times a standard datum for the small pair. The scalar at the adele `x` depends on
  `a = x κ⁻¹`, where κ is a fixed idele. It is zero unless `a` is integral outside `S ∪ S̄` and both
  `a` and `ϖ ā` are units of `O` at the set `S` of places where `χ` is read. Then it is
  `l β * γ * χ⁻¹(a) * χ(ϖ ā)`, where `l β` is a nonzero constant for each of the two terms `β` and
  `|γ|²` is the inverse of the order of the residue ring.
* `New.Exchange.IsEquivariantLift.exists_linear_centreCoeff`: the coefficient at a point is a linear
  functional of the datum. A shear of the datum by `z` along the centre of the radical multiplies it
  by the additive character at `S` of `tr (T_S z)`, where `T_S` is the component at `S` of the
  product of `T` with the inverse of the idele `invDifferentIdele E`.

Notions from other files:
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent invertible ϖ in O, and `New.IsValuationPair O`.
* `New.schwartzBruhat`: The space of locally constant, compactly supported complex functions that
  vanish outside a given set.
* `New.invOnUnits`: `χ⁻¹` on the units of `O`, zero elsewhere.
* `New.Space.Splitting.centreCoeff`: `H.centreCoeff T D g` is the mean of
  `ψ (tr (T M)) * D (H.radicalCentre M * g)` over adelic matrices `M` modulo rational ones;
  `H.radicalCentre M` has matrix `1 + H.kAdelic * (M - Mᴴ) * H.lCoord`.
* `New.Exchange.SplitTameChar`: A character ν of the idele classes of norm one with positive weight
  at every infinite place, whose tame part is non-trivial exactly on a non-empty finite set S of
  places disjoint from its conjugate.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` and
`Lib.SiegelWeil.SingularForms.UnimodularCoefficients` for sources.
-/

noncomputable section

/-! ## The standard pair of partners attached to an integral matrix -/

namespace New

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.schwartzBruhat

variable {F : Type _} [SemilocalField F] {a b n : Type} [Fintype b] [DecidableEq b]
  [Fintype n] [DecidableEq n] (e : b ⊕ a ≃ n) (χ : MulChar F ℂ) (s : Matrix b n F)

/-! ### The standard functions -/

variable {χ : MulChar F ℂ} {s : Matrix b n F} {Ψ : Matrix n b F → ℂ}

/-! ### Supports, and the identity of partners -/

/-- For integral `s`, the row datum `stdRowDatum e χ s` and the column datum `stdColDatum χ s` are
partners for `χ` over `O`. The row datum sends `x` to `χ⁻¹ (det (s; x))` (rows ordered by `e`) if
`(s; x)` lies in `GL_n(O)`, and to `0` otherwise. The column datum sends an integral `y` with
`det (s y)` a unit to `χ⁻¹ (det (s y))`, and every other `y` to `0`. Being partners means: they
vanish off the last rows `a` of `k⁻¹`, resp. the first columns `b` of `k`, for `k ∈ GL_n(O)`, and
the first at `invLastRows e k` is `χ (det k)` times the second at `firstCols e k`. -/
lemma areMatched_stdRowDatum_stdColDatum [Fintype a] (hs : IsIntMatrix O s) :
    AreMatched O e χ (stdRowDatum e χ s) (stdColDatum χ s) := by
  classical
  refine ⟨fun x (hx : stdColDatum χ 1 ((s.fromRows x).submatrix e.symm id) ≠ 0) ↦ ?_,
    fun y hy ↦ ?_, fun k hk ↦ ?_⟩
  · -- The matrix with rows `s` and `x` is some `g` in `intGL n O`; take `k = g⁻¹`.
    obtain ⟨g, hg, g_eq : g.val = 1 * (s.fromRows x).submatrix e.symm id⟩ :=
      isPrimitiveMatrix_iff.1 (isIntMatrix_of_stdColDatum_ne_zero .one hx).2
    exact ⟨g⁻¹, inv_mem hg, by ext; simp [g_eq]⟩
  · -- A primitive matrix is a block of columns of an element of `GL_n(O)`.
    exact (isValuationPair.exists_firstCols_iff e).2
      (isPrimitiveMatrix_of_stdColDatum_ne_zero hs y hy)
  · -- Let `A` have rows `s` and `invLastRows e k`. It is integral, and
    -- `A.det * k.det = (s * firstCols e k).det` with `k.det` a unit of `O`.
    let A : Matrix n n F := (s.fromRows (invLastRows e k)).submatrix e.symm id
    obtain ⟨k_int, -⟩ := mem_intGL.1 hk
    have A_int : IsIntMatrix O A := by simp_all [A, IsIntMatrix, reindex_equiv e, mem_intGL]
    have y_int : IsIntMatrix O (firstCols e k) := fun i j ↦ k_int i _
    have k_det : IsIntegralUnit k.val.det :=
      (isPrimitiveMatrix_iff_int_and_unit_det.1 ((isPrimitiveMatrix_iff_mem_intGL k).2 hk)).2
    calc stdRowDatum e χ s (invLastRows e k)
      _ = invOnUnits χ A.det := by simp [stdRowDatum, stdColDatum, A, A_int]
      _ = χ k.val.det * invOnUnits χ (A.det * k.val.det) := invOnUnits_eq_mul_of_unit k_det
      _ = χ k.val.det * stdColDatum χ s (firstCols e k) := by
        rw [det_fromRows_invLastRows, stdColDatum, ite_eq_left y_int]

variable (χ) [hχ : TameLocalChar χ]

/-! ### The tame case: local constancy and compact support -/

omit [Fintype b] [DecidableEq b] in
/-- For tame χ, the datum `stdRowDatum e χ s`, that is `x ↦ χ⁻¹ (det (s; x))`, is locally constant
with compact support in the matrices that have a right inverse. -/
lemma stdRowDatum_mem [DecidableEq a] :
    stdRowDatum e χ s ∈ schwartzBruhat fun x : Matrix a n F ↦ HasLeftInv xᵀ := by
  -- `stdRowDatum e χ s` is `stdColDatum χ 1` composed with the map that stacks `x` under `s`;
  -- this map is continuous, and taking the rows `a` is a left inverse of it.
  let rows (M : Matrix n n F) : Matrix a n F := M.submatrix (e ∘ .inr) id
  -- Rows of an invertible matrix have a right inverse.
  have rows_full : Set.MapsTo rows HasLeftInv fun x ↦ HasLeftInv xᵀ := fun M ⟨L, hL⟩ ↦
    hasLeftInv_invLastRows_transpose e (.mkOfMulEqOne L M hL)
  have stack_cont : Continuous fun x : Matrix a n F ↦ (s.fromRows x).submatrix e.symm id := by
    refine (continuous_matrix fun i j ↦ ?_).matrix_submatrix _ _
    cases i <;> simp only [fromRows_apply_inl, fromRows_apply_inr] <;> fun_prop
  exact comp (stdColDatum_mem_schwartzBruhat χ .one) rows
    (fun x ↦ by ext; simp [rows]) rows_full stack_cont

end New

/-! ## Shear invariance of linear forms on the standard datum -/

/-! ## Terms along a line as Gauss sums -/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Fintype

variable {E n n' r r' b : Type} {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} [Field E]
  [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r]
  [DecidableEq r] [Fintype r'] [DecidableEq r'] {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} [Fintype b] [DecidableEq b] (A : W'.Splitting W Unit)
  (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n)

section Local

variable {F : Type} [SemilocalField F] {χ : MulChar F ℂ}

/-- If `G` is primitive (integral with an integral left inverse) and `P`, `R` are integral matrices
inverse to each other, then the standard datum `χ⁻¹ (det ·)` at `G * T * R` is the constant
`χ⁻¹ (det (R * G))` times its value at `T`. -/
lemma stdColDatum_one_mul_mul {m : Type} [Fintype m] [DecidableEq m] {G P : Matrix n' m F}
    {R : Matrix m n' F}
    (hG : IsPrimitiveMatrix O G) (hP : IsIntMatrix O P) (hR : IsIntMatrix O R) (hPR : P * R = 1)
    (hRP : R * P = 1) (T : Matrix m m F) :
    stdColDatum χ 1 (G * T * R) = invOnUnits χ (R * G).det * stdColDatum χ 1 T := by
  classical
  obtain ⟨G_int, G', G'_int, hG' : G' * G = 1⟩ := hG
  have h_det : (G * T * R).det = (R * G).det * T.det := by
    rw [← det_comm' hRP hPR, ← Matrix.mul_assoc, det_mul]
  have h_int : IsIntMatrix O (G * T * R) ↔ IsIntMatrix O T := by
    refine ⟨fun hT ↦ ?_, fun hT ↦ (G_int.mul hT).mul hR⟩
    simpa [← G'.mul_assoc, hG', hRP, mul_assoc, Matrix.mul_assoc] using G'_int.mul (hT.mul hP)
  -- `invOnUnits χ` is multiplicative on `O`.
  simp only [stdColDatum, h_int, Matrix.one_mul, h_det]
  grind [invOnUnits_mul, IsIntMatrix.det_mem, IsIntMatrix.mul]

open scoped _root_.Classical in
omit [DecidableEq r] [Fintype b] [DecidableEq b] in
/-- The standard datum at `triangularForm σ β c p y z`, times `ε`, is a product over the coordinates
of `z` times the standard datum `stdRowDatum σ χ p y`. Each coordinate contributes the indicator
function of `O`; the last one has the further factor `ε * χ⁻¹(c) * χ⁻¹(z i)` on units. -/
lemma mul_stdColDatum_triangularForm (ε : ℂ) (β : Bool) (c : F) (p : Matrix b n F)
    (y : Matrix r n F) (z : LineIndex n r → F) :
    let f : LineIndex n r → F → ℂ :=
      1 ⊕ᵥ fun (_ : Unit × Unit) (x : F) ↦ ε * invOnUnits χ c * invOnUnits χ x
    ε * stdColDatum χ 1 (triangularForm σ β c p y z) =
      (∏ i : LineIndex n r, if z i ∈ O then f i (z i) else 0) * stdRowDatum σ χ p y := by
  intro f
  let M : Matrix n n F := (p.fromRows y).submatrix σ.symm id
  have h_int : IsIntMatrix O (triangularForm σ β c p y z) ↔
      IsIntMatrix O M ∧ c ∈ O ∧ ∀ i, z i ∈ O := by
    cases β <;> simp [triangularForm, M, IsIntMatrix, reindex_equiv σ, Unique.forall_iff,
      vecToMatrix] <;> grind
  have h_det : (triangularForm σ β c p y z).det = c * z (.inr 0) * M.det := by
    cases β <;> simp [triangularForm, M, det_fromBlocks_zero₂₁] <;> ring
  have h_prod : (∏ i, if z i ∈ O then f i (z i) else 0) =
      if ∀ i, z i ∈ O then ε * invOnUnits χ c * invOnUnits χ (z (.inr 0)) else 0 := by
    simp [f, prod_ite_zero, prod_prod_type]
  -- It remains that `invOnUnits χ` is multiplicative on `O` and vanishes off `O`.
  simp only [h_prod, stdRowDatum, stdColDatum, Matrix.one_mul, h_int, h_det]
  grind [invOnUnits_mul, mul_mem, invOnUnits, IsIntMatrix.det_mem]

end Local

/-- In the frame of `lineTermSplitting A X β` (the matrix `frameAt` of its basis, with coordinates
indexed by `LineIndex n r` and by `r × n`), at the point with line coordinate `a` and other
coordinates `z` and `y`, the standard datum of `p * I'` equals `stdColDatum χ 1` (`χ⁻¹ det` if
integral with unit determinant, else `0`) at the product of `G` (built by `σ'`, `σ` from the frame
of `X`), the block triangular matrix `triangularForm` and the inverse frame `R` of `A`. -/
lemma stdRowDatum_frameAt_lineTermSplitting (X : V'.Splitting V Unit) [IsBaseAdapted A]
    [IsBaseAdapted X] {F : Type} [SemilocalField F] {S : Set (FinPlace E)} {π : 𝔸f E →+* F}
    {χ : MulChar F ℂ} (rd : ReadsAt S π) (a : 𝔸 E) (p : Matrix b n F) (β : Bool)
    (y : Matrix r n F) (z : LineIndex n r → F) :
    let w (i : LineIndex n r) : 𝔸 E := a * i.isRight.toNat
    let R : Matrix (Unit ⊕ n ⊕ Unit) n' F :=
      fromRows (adaptedFrame rd A).dualK (fromRows (adaptedFrame rd A).dualI
        (adaptedFrame rd A).dualL)
    let G : Matrix n' (Unit ⊕ n ⊕ Unit) F :=
      frameMatrix σ' σ (adaptedFrame rd X).K (adaptedFrame rd X).L (adaptedFrame rd X).I
    let πf (c : 𝔸 E) : F := π c.2
    stdRowDatum σ' χ (p * (adaptedFrame rd A).dualI)
        (vecToMatrix (((lineTermSplitting A X β).frameAt 1 (lineTermBasis W V)).map πf *ᵥ
          (πf ∘ w ⊕ᵥ z ⊕ᵥ matrixToVec y))) =
      stdColDatum χ 1 (G * triangularForm σ β (π a.2) p y z * R) := by
  intro w R G πf
  -- It suffices to compare the two matrices. Insert the Kronecker form of the frame of the line
  -- term (`↓`: before its factors are rewritten) and multiply out the blocks.
  refine congrArg (stdColDatum χ 1) ?_
  simp +zetaDelta [↓frameAt_lineTermSplitting, frameMatrix, triangularForm, stdForm,
    adaptedFrame, mulVec, dotProduct, iCoord, sum_prod_type, vecToMatrix, matrixToVec, mul_assoc,
    Matrix.mul_apply, Matrix.mul_assoc, Finset.sum_add_distrib, submatrix_id_mul,
    fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, fromCols_mul_fromRows, Matrix.add_mul]
  -- It remains to rearrange the products and sums in each entry.
  cases β <;> congr with ⟨⟩ <;>
    simp [Finset.mul_sum, diagonal, mul_add, mul_assoc, Matrix.mul_apply, Finset.sum_add_distrib]
  all_goals grind

open scoped _root_.Classical in
/-- Let `A` and `X` be adapted splittings of a hyperbolic plane off `W'` and `V'`, leaving `W` and
`V`. `lineTerm A X β x` maps data on `Hom(W', V')` to data on `Hom(W, V)`, and `β` picks one of two
models. A datum `localDatum W' V' v Φ rd` has real part `v` (in the Fock space `PairFock`). At a set
`S` of places it is `Φ`, read through `π` into the semilocal field `F` (subring `O`, element `ϖ`),
and elsewhere it is the vacuum. `stdRowDatum σ χ p y` is `χ⁻¹ det` of the rows of `p` and `y`
ordered by `σ` if that matrix is in `GL(O)`, else `0`. There are nonzero constants `l β` such that
for every tame `χ` there is a number `γ` with (a) `|γ|²` the inverse of the order of the residue
ring and (b) the following. The term at `x = scaleIdele E * a` (a fixed idele times `a`) maps the
datum with real part `v` and, at `S`, `stdRowDatum σ' χ (p * I')` (`I'` reads the coordinates of `W`
in the frame of `A`) to a scalar times the datum with real part `lineTermReal A X β a.1 v` and, at
`S`, `stdRowDatum σ χ p`. Here `a.1` and `a.2` are the infinite and finite parts of `a`. The scalar
is `l β * γ * χ⁻¹(a) * χ(ϖ ā)`, read at `S`, if `a.2` is integral at every finite place outside `S`
and its conjugate and both `a` and `ϖ ā` are units of `O` at `S`; otherwise it is `0`. -/
lemma exists_lineTerm_localDatum (X : V'.Splitting V Unit) [IsBaseAdapted A] [IsBaseAdapted X] :
    ∃ l : Bool → ℂˣ, ∀ {F : Type} [SemilocalField F] {S : Set (FinPlace E)} {π : 𝔸f E →+* F}
      {χ : MulChar F ℂ} (rd : ReadsAt S π) (hχ : TameLocalChar χ), ∃ γ : ℂ,
      -- (a)
      ‖γ‖ ^ 2 = (Nat.card hχ.ResidueRing : ℝ)⁻¹ ∧
      -- (b)
      ∀ (p : Matrix b n F) (β : Bool) (v : PairFock E s' t') (x : 𝔸 E),
        let a : 𝔸 E := x * (scaleIdele E)⁻¹.val
        lineTerm A X β x (localDatum W' V' v (stdRowDatum σ' χ (p * (adaptedFrame rd A).dualI)) rd)
          =
          (l β * γ * if idem S.conjClosureᶜ * a.2 ∈ Ô E ∧ IsIntegralUnit (π a.2) ∧
              IsIntegralUnit (π (star a.2) * ϖ.val) then
            (χ (π a.2))⁻¹ * χ (π (star a.2) * ϖ.val) else 0) •
            localDatum W V (lineTermReal A X β a.1 v) (stdRowDatum σ χ p) rd := by
  -- `lineTerm A X β` is the mixed term of a splitting with an explicit adapted frame, so
  -- `slice_localDatum` computes it once the datum is factored along that frame. One factor
  -- integrates to a Gauss sum, the others to `1`.
  refine ⟨fun β ↦ vacuumFactor (isAdapted_lineTermSplitting A X β), fun {F} _ {S π χ} rd hχ ↦ ?_⟩
  obtain ⟨γ, hγ, h_gauss⟩ : ∃ γ : ℂ, ‖γ‖ ^ 2 = (Nat.card hχ.ResidueRing : ℝ)⁻¹ ∧ ∀ c : F,
      ∫ x in (O : Subring F), invOnUnits χ x * rd.ψ (c * x) = γ / invOnUnits χ (ϖ.val * c) := by
    simpa only [div_invOnUnits] using exists_local_gauss_sum hχ rd.hasIntegralConductor_psi
  -- `P` and `R` are the integral frame of `A` and its inverse, `G` is built from the frame of `X`.
  let Q : IntegralFrame F n' n Unit := adaptedFrame rd A
  let P : Matrix n' (Unit ⊕ n ⊕ Unit) F := fromCols Q.K (fromCols Q.I Q.L)
  let R : Matrix (Unit ⊕ n ⊕ Unit) n' F := fromRows Q.dualK (fromRows Q.dualI Q.dualL)
  obtain ⟨P_int, R_int, hPR : P * R = 1, hRP : R * P = 1⟩ := Q.isIntMatrix_and_mul_eq_one
  let G : Matrix n' (Unit ⊕ n ⊕ Unit) F :=
    frameMatrix σ' σ (adaptedFrame rd X).K (adaptedFrame rd X).L (adaptedFrame rd X).I
  have G_prim : IsPrimitiveMatrix O G := isPrimitiveMatrix_frameMatrix σ' σ _
  -- `R * G` is primitive, so `ε = χ⁻¹ (det (R * G))` has absolute value one.
  obtain ⟨-, det_unit : IsIntegralUnit (R * G).det⟩ := isPrimitiveMatrix_iff_int_and_unit_det.1
    ((IsPrimitiveMatrix.mul_iff ⟨R_int, P, P_int, hPR⟩).2 G_prim)
  let ε : ℂ := invOnUnits χ (R * G).det
  refine ⟨ε * γ, by simp [ε, invOnUnits, det_unit, hχ.norm_eq_one, hγ], ?_⟩
  intro p β v x a
  -- The point of translation is `scaleIdele E • w`, with `w` zero except in the last coordinate.
  let w (i : LineIndex n r) : 𝔸 E := a * i.isRight.toNat
  have h_point : (0 ⊕ᵥ matrixToVec (scalar Unit x) : LineIndex n r → 𝔸 E) = scaleIdele E • w := by
    simp [funext_iff, w, a, Units.smul_def, mul_comm x, matrixToVec, mul_assoc]
  let πf (c : 𝔸 E) : F := π c.2
  -- The factors of the datum: `1` in all coordinates but the last.
  let f : LineIndex n r → F → ℂ :=
    1 ⊕ᵥ fun (_ : Unit × Unit) (c : F) ↦ ε * invOnUnits χ (π a.2) * invOnUnits χ c
  have h_factor (y : Matrix r n F) (z : LineIndex n r → F) :
      stdRowDatum σ' χ (p * Q.dualI) (vecToMatrix (((lineTermSplitting A X β).frameAt 1
          (lineTermBasis W V)).map πf *ᵥ (πf ∘ w ⊕ᵥ z ⊕ᵥ matrixToVec y))) =
        (∏ i, if z i ∈ O then f i (z i) else 0) * stdRowDatum σ χ p y := by
    rw [stdRowDatum_frameAt_lineTermSplitting,
      stdColDatum_one_mul_mul G_prim P_int R_int hPR hRP, mul_stdColDatum_triangularForm]
  -- `slice_localDatum` leaves one integral for each `f i`; the last one is given by `h_gauss`.
  have h_integrals : ∏ i, ∫ t in (O : Subring F), rd.ψ (π (star (w i).2) * t) * f i t =
      ε * γ * (invOnUnits χ (π a.2) / invOnUnits χ (π (star a.2) * ϖ.val)) := by
    simp [w, f, integral_const_mul, volume_O, Measure.real, h_gauss, mul_comm (rd.ψ _), mul_assoc,
      mul_comm ϖ.val, mul_div_left_comm]
  rw [ite_isIntegralUnit_eq_ite_invOnUnits_div, lineTermReal, lineTerm_eq_slice, h_point,
    slice_localDatum rd (isAdapted_lineTermSplitting A X β) (stdRowDatum_mem _ _) w v f h_factor,
    h_integrals]
  simp [w, mul_assoc]

end New.Exchange

/-!
## Fourier coefficients of an equivariant lift as functionals of the datum

Here `S = 𝔠.ramifiedPlaces`, and `componentsAt 𝔠` takes the components of an adele at `S`.

* `New.Exchange.IsEquivariantLift.apply_shear`: translation by an element supported on `S ∪ S̄` that
  is a shear at `S` corresponds to a shear of the datum.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.LargeSideConstantTerm
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Removing a plane: the constant term on the side of the large space

Let `W' = W ⊕ H` and `V' = V ⊕ H` be hermitian spaces over the CM field `E`, with `H` a hyperbolic
plane and `W` of even rank. On standard data, the constant term of the theta integral of `(W', V')`
along the new isotropic line of `W'` unfolds to Tate's integral `𝒵(e + 1)`, `e = rk V - rk W / 2`,
for the base change of the character.

Neither side of Poisson's formula on the line has a term at `0`, so `𝒵` is analytic on the real
line. For `x ≥ 1` its value is, up to an explicit factor, `L(x)` times the theta integral of
`(W, V)` at a cone integral (`New.Exchange.exists_zetaIntegral`). This gives the constant term for
`e ≥ 0` (`New.Exchange.exists_planeConstantTerm_eq_thetaLarge_cone`) and, through the other side of
Poisson's formula, for `e < 0` (`New.Exchange.exists_planeConstantTerm_eq_thetaLarge_dualCone`).

## Main definitions and results

* `New.Exchange.exists_planeConstantTerm_eq_thetaLarge_cone`: for `z = rk V - rk W / 2 ≥ 0`, with
  `rk W = card n` even, a Schwartz vector `v'` and integral `y`, the constant term along `A` of the
  theta integral of `(W', V')` is `γ` times the theta integral of `(W, V)` on
  `cone A X μ (z + 1) v'` and `stdRowDatum σ 𝔠.semilocalChar y`.
* `New.Exchange.exists_planeConstantTerm_eq_thetaLarge_dualCone`: the same for
  `rk V - rk W / 2 = -z - 1 < 0`, at `u = 1`, with `dualCone A X μ (z + 1) v'` in place of the cone.

Notions from other files:
* `𝔠 : SplitTameChar E μ` is a character `𝔠.character` of `[U(1)]` of positive weight `μ`, tamely
  ramified exactly on a finite set `𝔠.ramifiedPlaces` of places disjoint from its conjugate;
  `𝔠.semilocalChar` is `t ↦ ν(t / t̄)`, for `ν = 𝔠.character`, on the product
  `LocProd 𝔠.ramifiedPlaces` of the completions at `𝔠.ramifiedPlaces`.
* `A : W'.Splitting W Unit` is a decomposition `W' = W ⊕ H`; it is `IsBaseAdapted` if its frames are
  orthonormal at the infinite places and integral at the finite places.
* `localDatum W V v Φ 𝔠.readsAt` is the datum on `Hom(W, V)` with real part `v`, the function `Φ` at
  the places of `𝔠.ramifiedPlaces` and the vacuum elsewhere; `thetaLarge W V 𝔠 v Φ` is its theta
  integral over `[U(V)]`.
* `stdRowDatum σ χ y` sends `x` to `χ⁻¹` of the determinant of the matrix with the rows of `y` and
  `x` if that matrix is integral with integral inverse, and to `0` otherwise.
* `New.Exchange.lSharp` (from `Lib.SiegelWeil.Tower.FiniteTateIntegral`) is
  `L♯(z) = |L^S(z, ν)| ∏_{w ∈ S} q_w ^ (z - 1/2)` for `ν = 𝔠.character`, `S = 𝔠.ramifiedPlaces`.

## Relation to the literature

Known result: the tower property for the constant term of a theta lift along an isotropic line. In
the literature the lifted form is cuspidal, whereas here it is a character, the data are ramified,
and the isotropic orbit survives as a Tate integral. The constant term is therefore the smaller lift
times a factor whose size is given by a Hecke L-value. Source: S. Rallis, On the Howe duality
conjecture, Compositio Math. 51 (1984), Thm I.1.1; for the unitary case, C. Wu, Irreducibility of
theta lifting for unitary groups, J. Number Theory 133 (2013), Prop. 3.1.
-/

noncomputable section

namespace New.Exchange

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.Space _root_.Fintype _root_.Real _root_.Complex _root_.GRHReadable.Set _root_.Set

open _root_.NumberField (InfinitePlace)

/-! ### The standard data of a pair with one more plane -/

section

variable {E : Type} [Field E] [CMType E] {μ : InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ}
  [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r'] {s : n → ℤˣ} {s' : n' → ℤˣ}
variable {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'} {V : Space E r t}
  {V' : Space E r' t'} {b : Type} {ν : AutChar E}
  (A : W'.Splitting W Unit) (X : V'.Splitting V Unit) [IsBaseAdapted A]

/-- Let `f` be the datum of the pair `(W, V)` with real part `v` and, at the ramified places of the
split tame character `𝔠`, the standard function `stdRowDatum σ 𝔠.semilocalChar z` of a matrix `z`
with entries in the ring `O` of local integers. Then `f` is fixed by the integral finite points `k`
of `U(V)` in the Weil representation twisted by `rankTwist 𝔠.character⁻¹ n` and any character
`c`. -/
theorem pairWeil_stdRowDatum_eq_self [Fintype b] [DecidableEq b]
    {c : AutChar E} {v : PairFock E s t}
    {z : Matrix b n (LocProd 𝔠.ramifiedPlaces)} {k : Gf E r} {f : 𝒮 (W.hom V)} (σ : b ⊕ r ≃ n)
    (hz : IsIntMatrix O z) (hk : k ∈ stdLevel E r)
    (hf : localDatum W V v (stdRowDatum σ 𝔠.semilocalChar z) 𝔠.readsAt = f) :
    pairWeil W V (rankTwist 𝔠.character⁻¹ n) c (1, (k : G E t)) f = f := by
  -- The point `k` translates the standard function by `atPlaces _ k⁻¹` and multiplies it by a
  -- character value. The translation multiplies the function by the inverse of that value.
  subst hf
  obtain ⟨hk_int, hk_inv⟩ := mem_intGL.1 hk
  have h_translate (x : Matrix r n (LocProd 𝔠.ramifiedPlaces)) :
      𝔠.semilocalChar (atPlaces 𝔠.ramifiedPlaces k⁻¹).val.det * stdRowDatum σ 𝔠.semilocalChar z
        ((atPlaces 𝔠.ramifiedPlaces k⁻¹).val * x) =
        stdRowDatum σ 𝔠.semilocalChar z x :=
    (areMatched_stdRowDatum_stdColDatum σ hz).left_mul <| mem_intGL.2
      ⟨fun i j ↦ evalPlaces_mem_O _ (hk_inv i j), fun i j ↦ evalPlaces_mem_O _ (hk_int i j)⟩
  have h_char : ((rankTwist 𝔠.character⁻¹ n).val (detFin t k) * (c.val (detFin s 1))⁻¹).val =
      𝔠.semilocalChar (atPlaces 𝔠.ramifiedPlaces k⁻¹).val.det := by
    rw [← 𝔠.character_detFin_eq_of_mem_stdLevel (s := t) (inv_mem hk)]
    simp [detFin, ← map_inv, rankTwist, circleChar_inv_apply,
      upsilonU1_detFin_eq_one_of_mem_stdLevel hk, Prod.mk_one_one]
  refine (𝔠.readsAt.pairWeil_localDatum_of_mem_stdLevel (stdRowDatum_mem σ 𝔠.semilocalChar)
    (one_mem _)
    hk).trans ?_
  rw [h_char, smul_localDatum]
  congr with x
  simpa [atPlaces, Gf.subtype_eq_val, Gf.coe_inv, ← map_inv] using h_translate x

variable (𝔠) in
/-- The datum of the pair `(W', V')` with `v` at the real places and, at the places
`𝔠.ramifiedPlaces`, the standard datum of `y` composed with the projection to `W`. -/
abbrev planeDatum (σ' : b ⊕ r' ≃ n') (v : PairFock E s' t')
    (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) :
    𝒮 (W'.hom V') :=
  localDatum W' V' v (stdRowDatum σ' 𝔠.semilocalChar (y * (adaptedFrame 𝔠.readsAt A).dualI))
    𝔠.readsAt

/-! ### Tate's integral on the line -/

attribute [local instance] GRHReadable.New.Exchange.instLocallyCompactSpaceSubtypeGMemSubgroupMaxCompact
variable [IsBaseAdapted X]

/-- The measure of the unfolded integral: idele classes, `[U(V)]` and the maximal compact subgroup
of `U(V')`. -/
abbrev zetaMeasure (V : Space E r t) (t' : r' → ℤˣ) :
    Measure (((𝔸 E)ˣ × G E t) × maxCompact E t') :=
  (((principalAdeleUnits E).quotMeasure haar).prod V.quotMeasure).prod haar

/-! ### The cone kernel and the unfolded integral -/

/-! ### Analytic continuation and the constant term -/

end

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.EquivariantDifference
attribute [-instance] _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instTraceOne𝔸f _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange.SplitTameChar end GRHReadable.New.Exchange.SplitTameChar
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The difference in the exchange identity as an equivariant lift

This file is a step towards the identity between theta integrals over `U(V)` and `U(V')`, where
`rk W = rk V + rk V'`. The identity is taken for matched functions `Φ`, `Ψ` at the ramified places
of the tame character `𝔠`. This file defines the small side `New.Exchange.thetaSmall`. It proves
how `thetaLarge` and `thetaSmall` change under translation at the ramified places, and that both
are invariant under the integral points of `U(W)` that are trivial there. From this it shows that
the difference of the two sides is an equivariant lift.

## Main definitions and results

* `New.Exchange.thetaSmall`: the theta integral for `V'` of the datum `Ψ`.
* `New.Exchange.exists_isEquivariantLift_eq_thetaLarge_sub_smul`: the difference
  `thetaLarge Φ - c • thetaSmall Ψ` is a linear map of `Ψ` alone, on a `GL_n`-stable space, and is
  equivariant (`New.Exchange.IsEquivariantLift`).

Notions from other files:
* `thetaIntegral S T α β f`: the integral over `[U(T)]` of the theta kernel of the datum `f`.
* `thetaLarge W V 𝔠 v Φ`: the theta integral over `[U(V)]` of the datum `v ⊗ Φ`.
* `localChar P ξ k`: the character `t ↦ ξ t * |t| ^ (k / 2)` of the completions at `P`.
* `sameSectionPairs χ σ`: pairs `(Φ, Ψ)` of Schwartz–Bruhat functions on `a × n` and `n × b`
  matrices, `σ : b ⊕ a ≃ n`, whose values of `localSection χ` at the blocks of `k` differ by
  `χ (det k)`.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work.
-/

namespace New.Exchange

open _root_.GRHReadable.RingHom _root_.RingHom _root_.GRHReadable.Matrix _root_.Matrix _root_.Pi _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.SemilocalField _root_.Fintype _root_.GRHReadable.New.Exchange.SplitTameChar _root_.Matrix.GeneralLinearGroup

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n a b : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ} {μ : NumberField.InfinitePlace E → ℤ} (W : Space E n s)
  (V : Space E a t) (V' : Space E b t') (𝔠 : SplitTameChar E μ)

/-- Let `π` be a ring map from the finite adeles of the CM field `E` to `F` that reads the
components at a set `A` of places (`ReadsAt`): `A` is disjoint from its conjugate, `π` has a
continuous additive section onto the `A`-part, and `π x` is integral exactly if `x` is so at `A`.
Let `φ` be Schwartz–Bruhat, vanishing outside some set `U`, and let `g ∈ U(W)`, `h ∈ U(V)` be finite
points supported on `A` and its conjugate. In the Weil representation (`pairWeil`), `(g, h)` moves
the datum of `φ` to that of `x ↦ φ (π h⁻¹ * x * π g)`. Here the datum (`localDatum`) is the vector
`v` of the Fock space `PairFock` at the infinite places, `φ` at `A` and the vacuum elsewhere. The
new datum is multiplied by `χ_W (det h) / χ_V (det g) * |det g| ^ (rk V / 2) / |det h| ^ (rk
W / 2)`. The determinants are taken on `A` (`detOn`) and `|·|` is `ideleAbs`.
`χ_W = α.spaceChar (rk W)` and `χ_V = β.spaceChar (rk V)`. -/
lemma ReadsAt.pairWeil_localDatum_of_mem_supportedOn {F : Type} [SemilocalField F]
    {A : Set (FinPlace E)} {π : 𝔸f E →+* F} (hπ : ReadsAt A π) (α β : AutChar E)
    (v : PairFock E s t) {U : Set (Matrix a n F)} {φ : Matrix a n F → ℂ}
    (hφ : φ ∈ schwartzBruhat U) {g : Gf E n} {h : Gf E a} (hg : g ∈ Gf.supportedOn n A)
    (hh : h ∈ Gf.supportedOn a A) :
    pairWeil W V α β ((1, g), 1, h) (localDatum W V v φ hπ) =
      ((α.spaceChar (card n)).val (detOn A h.val) / (β.spaceChar (card a)).val (detOn A g.val) *
          √(ideleAbs (detOn A g.val)) ^ card a / √(ideleAbs (detOn A h.val)) ^ card n : ℂ) •
        localDatum W V v
        (fun x : Matrix a n F ↦ φ (h⁻¹.val.val.map π * x * g.val.val.map π)) hπ := by
  rw [pairWeil_integrated_fin, pairWeil_schrodingerOp_of_mem_supportedOn hπ.disjoint_star
    (hΨ := hπ.isSchwartzBruhat hφ) hg hh]
  simp

/-- For `v'` with all moments finite, `thetaSmall` is linear on Schwartz–Bruhat functions. -/
lemma exists_linear_thetaSmall {v' : PairFock E s t'} (hv' : IsSchwartzVector v') :
    ∃ T : (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E s → ℂ,
      ∀ Ψ ∈ schwartzBruhat HasLeftInv, T Ψ = thetaSmall W V' 𝔠 v' Ψ := by
  -- `Λ` is linear and is the theta integral on data of polynomial growth
  obtain ⟨Λ, hΛ⟩ := exists_linear_thetaIntegral W V' (rankTwist 𝔠.character n) (upsilonU1 ^ card b)
  let D : (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] 𝒮 (W.hom V') :=
    IsLinearMap.mk' (fun Ψ ↦ localDatum W V' v' (fun y ↦ Ψ yᵀ) 𝔠.readsAt.star)
      ⟨by simp [localDatum, ← add_def], by simp [localDatum, ← Pi.smul_def, -smul_eq_mul]⟩
  refine ⟨Λ ∘ₗ D, fun Ψ hΨ ↦ ?_⟩
  have h_bdd : IsTargetBounded W V' (localDatum W V' v' (fun y ↦ Ψ yᵀ) 𝔠.readsAt.star) :=
    𝔠.readsAt.star.isTargetBounded hv' hΨ.transpose_mem_schwartzBruhat
  rw [thetaSmall, ← hΛ h_bdd, LinearMap.comp_apply, IsLinearMap.mk'_apply]

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.StableSpacesStandardData
attribute [-instance] _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.IsIntMatrix end GRHReadable.New.IsIntMatrix
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.schwartzBruhat end GRHReadable.New.schwartzBruhat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Criteria for a function with a matched function to lie in a stable space; vanishing of lifts

Let χ be tame (`New.TameLocalChar`), and let P be a GL_n(F)-stable space of Schwartz–Bruhat
functions on n × b matrices. Let Ψ be a locally constant function that has a matched function
(`New.AreMatched`). The file gives two criteria for Ψ ∈ P in terms of the standard data
`New.stdColDatum χ s`, the function y ↦ χ⁻¹(det s y) for integral y with det s y a unit of O, and 0
otherwise.

## Main definitions and results

* `New.Exchange.match_mem_of_stdColDatum`: if P contains a standard datum multiplied by an ℕ-valued
  function that is non-zero at a suitable point, then Ψ ∈ P; the proof averages over GL_n(O).
* `New.Exchange.IntegralFrame.match_mem_of_isPrimitiveMatrix_vanishing`: if a space M contains the
  shears of a standard datum and P contains what certain functionals kill in M, then Ψ ∈ P; a Gauss
  sum of the shears lies in P, and `New.Exchange.match_mem_of_stdColDatum` applies to it.
* `New.Exchange.IsEquivariantLift.shearInvariant_stdColDatum`: the partial means
  (`New.Space.Splitting.partialMean`) of the coefficients of the image of the standard datum of the
  frame are invariant under the local shears along one more isotropic line.
* `New.Exchange.IsSelfDualTestPair`, `New.Space.Splitting.VanishesAtSelfDual`: the pairs of an index
  and a Levi component at which vanishing at self-dual lattices is tested, and that vanishing.
* `New.Exchange.IsEquivariantLift.apply_eq_zero_of_areMatched`: `𝒟` vanishes on every locally
  constant datum with a matched function, once the image of the standard datum of the frame vanishes
  at self-dual lattices.

Notions from other files:
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent invertible ϖ in O, and `New.IsValuationPair O`.
* `New.schwartzBruhat`: The space of locally constant, compactly supported complex functions that
  vanish outside a given set.
* `New.HasIntegralConductor`: The additive character ψ is continuous and has conductor O: ψ is
  trivial on tO exactly when t lies in O.
* `New.Exchange.IntegralFrame.stdDatum`: For a function G, the function equal to G(x·(K I)) at
  integral x and 0 elsewhere, with K and I two of the column blocks K, I, L of the frame.
* `New.Space.Splitting.partialMean`: the mean of a Fourier coefficient over the shifts of one more
  isotropic vector; `New.Space.Splitting.ShearInvariant` is its invariance under local shears.
-/

/-! ## Stable spaces containing a standard datum -/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.SemilocalField _root_.GRHReadable.New.schwartzBruhat _root_.GRHReadable.New.IsIntMatrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function

variable {F a b m n : Type} [V : SemilocalField F] [Fintype a] [Fintype b] [DecidableEq b]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {χ : MulChar F ℂ}
  {P : Submodule ℂ (Matrix n b F → ℂ)} {Φ : Matrix a n F → ℂ} {Ψ : Matrix n b F → ℂ}
  [hχ : TameLocalChar χ] {e : b ⊕ a ≃ n} {U : Set (Matrix n b F)}

/-- Let χ be tame (χ⁻¹ on the units of O is a primitive character of the finite ring O/ϖO), let Φ be
a matched function of Ψ for χ over O (`AreMatched`: Φ at the rows a of k⁻¹ is χ(det k) times Ψ at
the columns b of k, for k in GL_n(O), the n indices being split as b ⊕ a by e, and both vanish
elsewhere), and let p = r · `stdColDatum χ s` with r an ℕ-valued function and s an integral matrix;
the standard datum `stdColDatum χ s` is χ⁻¹(det s y) at integral y with det s y a unit of O, and 0
elsewhere. Let x be integral with s x = 1, let Ψ be invariant under translation by ϖ ^ c times
integral matrices, and let d = ϖ ^ (-c) (1 - x (s - ϖ ^ c s)). Then Ψ(k⁻¹ x) p(d k y) =
|p(d k y)| Ψ(y) for k in GL_n(O). -/
lemma match_mul_stdColDatum_translate (hΦΨ : AreMatched V.O e χ Φ Ψ) {p : Matrix n b F → ℂ}
    {x : Matrix n b F} {s : Matrix b n F} (hx : IsIntMatrix O x) (hs : IsIntMatrix O s)
    (hsx : s * x = 1) {r : Matrix n b F → ℕ}
    (hp_eq : ∀ y : Matrix n b F, p y = r y • stdColDatum χ s y) {c : ℕ}
    (hc : ∀ t : Matrix n b F, IsIntMatrix O t → ∀ y : Matrix n b F, Ψ (V.ϖ ^ c • t + y) = Ψ y)
    {d : GL n F} (hd : d.val = (V.ϖ ^ c)⁻¹ • (1 - x * (s - V.ϖ ^ c • s)))
    (k : intGL n V.O) (y : Matrix n b F) :
    Ψ ((↑k⁻¹ : GL n F).val * x) * p ((d * k : GL n F).val * y) =
      ‖p ((d * k : GL n F).val * y)‖ * Ψ y := by
  classical
  set z : Matrix n b F := (d * k : GL n F).val * y with hz
  set k' : Matrix n n F := (↑k⁻¹ : GL n F).val with hk'
  by_cases h_zero : stdColDatum χ s z = 0
  · simp [hp_eq, h_zero]
  obtain ⟨hz_int : IsIntMatrix O z, h_prim : IsPrimitiveMatrix O (s * z)⟩ :=
    isIntMatrix_of_stdColDatum_ne_zero hs h_zero
  obtain ⟨g, hg : g ∈ intGL b O, hg_eq : g.val = s * z⟩ := isPrimitiveMatrix_iff.1 h_prim
  have h_unit : IsIntegralUnit g.val.det :=
    (isPrimitiveMatrix_iff_int_and_unit_det.1 ((isPrimitiveMatrix_iff_mem_intGL g).2 hg)).2
  -- `y` is congruent to `k⁻¹ * x * g` mod `ϖ ^ c`, where `g = s * z`, so `Ψ` agrees on the two.
  have h_congr : V.ϖ ^ c • (k' * (z - x * g.val)) + k' * x * g.val = y := by
    simp [hd, hz, hk', hg_eq, hsx, smul_sub, ← Matrix.mul_assoc, sub_sub, Matrix.mul_sub,
      Matrix.sub_mul]
  have h_int : IsIntMatrix O (k' * (z - x * g.val)) :=
    k⁻¹.prop.isIntMatrix.mul (hz_int.sub (hx.mul hg.isIntMatrix))
  have hΨy : Ψ (k' * x) = Ψ y * χ g.val.det := by
    rw [← h_congr, hc _ h_int, hΦΨ.right_mul _ hg]
  have h_value : p z = r z * (χ g.val.det)⁻¹ := by
    rw [hp_eq, stdColDatum, ite_eq_left hz_int, ← hg_eq, invOnUnits, ite_eq_left h_unit,
      nsmul_eq_mul]
  have h_norm : ‖χ g.val.det‖ = 1 := hχ.norm_eq_one h_unit
  have h_ne : χ g.val.det ≠ 0 := by simp [← norm_ne_zero_iff, h_norm]
  rw [hΨy, h_value]
  simp [h_norm, field]

/-- Let χ be tame and let P be a GL_n(F)-stable space of functions on n × b matrices that are
locally constant, compactly supported and zero outside a set U. Suppose that P contains
p = r · `stdColDatum χ s`, where `stdColDatum χ s` is the standard datum of the integral matrix s
(χ⁻¹(det s y) at integral y with det s y a unit of O, 0 elsewhere), and r is an ℕ-valued function
with r(x) ≠ 0 at an integral x with s x = 1. Then P contains every locally constant Ψ that has a
matched function Φ for χ over O (with the n indices split as b ⊕ a by e, Φ at the rows a of k⁻¹ is
χ(det k) times Ψ at the columns b of k, for k in GL_n(O), and both vanish elsewhere). -/
lemma match_mem_of_stdColDatum
    (hP_stable : ∀ g : GL n F, ∀ f ∈ P, (fun y : Matrix n b F ↦ f (g.val * y)) ∈ P)
    (hP_le : P ≤ schwartzBruhat U) (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched V.O e χ Φ Ψ)
    {p : Matrix n b F → ℂ} {x : Matrix n b F} {s : Matrix b n F} (hp : p ∈ P)
    (hx : IsIntMatrix O x) (hs : IsIntMatrix O s) (hsx : s * x = 1) (r : Matrix n b F → ℕ)
    (hp_eq : ∀ y : Matrix n b F, p y = r y • stdColDatum χ s y) (hr : r x ≠ 0) : Ψ ∈ P := by
  classical
  -- Average the translates `p (d * k * ·)` over `k` in `intGL n O` with weights `Ψ (k⁻¹ * x)`. Here
  -- `d` fixes `x` and expands the kernel of `s` by `ϖ ^ (-c)`, where `Ψ` is invariant mod `ϖ ^ c`.
  -- The average lies in `P` and is a positive multiple of `Ψ`.
  obtain ⟨c, hc⟩ := exists_pow_smul_add_eq hΨ hΦΨ
  obtain ⟨d, hd⟩ : ∃ d : GL n F, d.val = (V.ϖ ^ c)⁻¹ • (1 - x * (s - V.ϖ ^ c • s)) :=
    ⟨(V.ϖ ^ c)⁻¹ • GeneralLinearGroup.mk'' (1 - x * (s - V.ϖ ^ c • s))
      (by simp [↓det_one_sub_mul_comm x, hsx, Matrix.sub_mul]), rfl⟩
  have : CompactSpace (intGL n V.O) := isCompact_iff_compactSpace.1 (isCompact_intGL isCompact_O)
  have h_translates :
      IsLocallyConstant fun (k : intGL n V.O) (y : Matrix n b F) ↦ p ((d * k : GL n F).val * y) :=
    isLocallyConstant_curry (hP_le hp) (fun (k : intGL n V.O) y ↦ d.val * (k : GL n F).val * y)
      (fun k y ↦ (k : GL n F).inv * d.inv * y) (fun k y ↦ by simp [Matrix.mul_assoc])
  -- The integral `I y` of `‖p (d * k * y)‖` over `k` is constant where `Ψ y ≠ 0`: these `y` are in
  -- the orbit of `x`.
  let I (y : Matrix n b F) : ℝ := ∫ k : intGL n V.O, ‖p ((d * k : GL n F).val * y)‖ ∂.haar
  have h_orbit (y : Matrix n b F) (hy : Ψ y ≠ 0) : I y = I x := by
    obtain ⟨l, hl, rfl⟩ := hΦΨ.supp_right y hy
    -- `x` is integral with an integral left inverse, so it is a column block of some `j` too.
    obtain ⟨j, hj, rfl⟩ := (isValuationPair.exists_firstCols_iff e).2 ⟨hx, s, hs, hsx⟩
    -- Substitute `k * (j / l)` for `k`: the Haar measure is right invariant.
    let q : intGL n V.O := ⟨j / l, div_mem hj hl⟩
    calc I (firstCols e l)
        = ∫ k : intGL n V.O, ‖p ((d * ↑(k * q) : GL n F).val * firstCols e l)‖ ∂.haar :=
          (integral_mul_right_eq_self _ _).symm
      _ = I (firstCols e j) := by simp [I, q, mul_firstCols, Matrix.mul_assoc]
  have h_one : p ((d * (1 : intGL n V.O) : GL n F).val * x) ≠ 0 := by
    -- the value is `r x`, as `d * x = x` and `s * x = 1`
    simp [hd, hp_eq, hsx, hx, hr, invOnUnits, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      stdColDatum]
  have h_pos : 0 < I x :=
    (h_translates.comp fun f ↦ ‖f x‖).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (.of_compactSpace _) (fun _ ↦ norm_nonneg _) (norm_ne_zero_iff.2 h_one)
  -- The weighted translate is a nonnegative multiple of `Ψ`, point by point.
  have key_eq (k : intGL n V.O) (y : Matrix n b F) :
      Ψ ((↑k⁻¹ : GL n F).val * x) * p ((d * k : GL n F).val * y) =
        ‖p ((d * k : GL n F).val * y)‖ * Ψ y :=
    match_mul_stdColDatum_translate hΦΨ hx hs hsx hp_eq hc hd k y
  have h_mem (k : intGL n V.O) : (fun y ↦ ‖p ((d * k : GL n F).val * y)‖ * Ψ y) ∈ P := by
    simpa only [← key_eq, Pi.smul_def, smul_eq_mul] using P.smul_mem _ (hP_stable (d * k) p hp)
  -- The average over `k` equals `I x • Ψ` and lies in `P`.
  have h_eq : (fun y ↦ ∫ k : intGL n V.O, (‖p ((d * k : GL n F).val * y)‖ * Ψ y : ℂ) ∂.haar) =
      I x • Ψ := by
    funext y
    rw [integral_mul_const, integral_complex_ofReal]
    obtain hy | hy := eq_or_ne (Ψ y) 0
    · simp [hy]
    · rw [Pi.smul_apply, ← h_orbit y hy, Complex.real_smul]
  rw [← P.smul_mem_iff h_pos.ne', ← h_eq]
  exact integral_mem_of_isLocallyConstant .haar
    (h_translates.comp fun f y ↦ (‖f y‖ * Ψ y : ℂ)) h_mem

omit [TameLocalChar χ] in
/-- An integral frame A is an integral n × n basis cut into column blocks K, I, L (K and L are
n × b), with integral inverse cut into row blocks K', I', L'; thus K' K = L' L = 1 and
K' L = L' K = 0. The shear y ↦ y + L z K' y by an integral z fixes the standard datum of K', which
is χ⁻¹(det K' y) at integral y with det K' y a unit of O, and 0 elsewhere. -/
lemma IntegralFrame.stdColDatum_shear_of_isIntMatrix (A : IntegralFrame F n m b)
    {z : Matrix b b F} (hz : IsIntMatrix O z) :
    (fun y : Matrix n b F ↦ stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))) =
      stdColDatum χ A.dualK := by
  classical
  have h_blocks := A.blockRelations
  funext y
  -- `dualK` does not see the shear, as `dualK * L = 0`, and the added term is integral when
  -- `dualK * y` is.
  have hK'y : A.dualK * (y + A.L * z * (A.dualK * y)) = A.dualK * y := by
    simp [Matrix.mul_add, ← Matrix.mul_assoc, h_blocks.dualK_mul_L]
  have h_add (v : Matrix n b F) (hv : IsIntMatrix O v) : IsIntMatrix O (A.L * z * (A.dualK * v)) :=
    (h_blocks.isIntMatrix_L.mul hz).mul (h_blocks.isIntMatrix_dualK.mul hv)
  have h_int : IsIntMatrix O (y + A.L * z * (A.dualK * y)) ↔ IsIntMatrix O y :=
    ⟨fun hy ↦ by simpa [hK'y] using hy.sub (h_add _ hy), fun hy ↦ hy.add (h_add y hy)⟩
  simp only [stdColDatum, hK'y]
  exact if_congr h_int rfl rfl

/-- Let χ be tame: there are a reduction π of O onto a finite ring with kernel ϖO and a primitive
character η of that ring with η ∘ π equal to χ⁻¹ on units and 0 on the rest of O. Let A be an
integral frame (an integral basis with column blocks K, I, L, whose integral inverse has row blocks
K', I', L'), so that L' L = 1 and K' L = 0. The standard datum `stdColDatum χ s` of a matrix s is
χ⁻¹(det s y) at integral y with det s y a unit of O, and 0 elsewhere. For r over O and x integral,
the standard datum of L' at L r K' x - ϖ x is η(det π(r)) times the standard datum of K' at x. -/
lemma IntegralFrame.stdColDatum_mul_sub_smul (A : IntegralFrame F n m b) (r : Matrix b b V.O)
    {x : Matrix n b F} (hx : IsIntMatrix O x) :
    stdColDatum χ A.dualL (A.L * (r.map Subtype.val * (A.dualK * x)) - V.ϖ.1 • x) =
      hχ.resChar (r.map hχ.reduction).det * stdColDatum χ A.dualK x := by
  have h_blocks := A.blockRelations
  set y : Matrix n b F := A.L * (r.map Subtype.val * (A.dualK * x)) - V.ϖ.1 • x with hy
  have hy_int : IsIntMatrix O y :=
    (h_blocks.isIntMatrix_L.mul
      (.mul (fun i j ↦ (r i j).2) (h_blocks.isIntMatrix_dualK.mul hx))).sub (hx.smul ϖ_mem)
  -- With `k`, `u` the lifts of `A.dualK * x`, `A.dualL * x` to `O`, `A.dualL * y` is
  -- `r * k - ϖ • u`.
  obtain ⟨k, hk⟩ : ∃ k : Matrix b b V.O, k.map Subtype.val = A.dualK * x :=
    ⟨of fun i j ↦ ⟨(A.dualK * x) i j, h_blocks.isIntMatrix_dualK.mul hx i j⟩, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Matrix b b V.O, u.map Subtype.val = A.dualL * x :=
    ⟨of fun i j ↦ ⟨(A.dualL * x) i j, h_blocks.isIntMatrix_dualL.mul hx i j⟩, rfl⟩
  let N : Matrix b b V.O := r * k - (⟨V.ϖ.1, ϖ_mem⟩ : V.O) • u
  have hN : A.dualL * y = N.map Subtype.val := by
    simp [N, hy, ← Matrix.mul_assoc, h_blocks.dualL_mul_L, ← hk, ← hu, ← Matrix.ext_iff, mul_apply,
      Matrix.mul_sub]
  have hϖ : hχ.reduction ⟨V.ϖ.1, ϖ_mem⟩ = 0 :=
    (hχ.reduction_surjective_and_eq_zero_iff.right _).2 (by simp)
  have hN_red : N.map hχ.reduction = r.map hχ.reduction * k.map hχ.reduction := by
    simp [N, Matrix.map_sub, Matrix.map_smul', hϖ]
  calc stdColDatum χ A.dualL y = hχ.resChar (N.map hχ.reduction).det := by
        simp [hy_int, hN, invOnUnits_det_eq_resChar_det, stdColDatum]
    _ = hχ.resChar (r.map hχ.reduction).det * stdColDatum χ A.dualK x := by
        simp [hx, ← hk, invOnUnits_det_eq_resChar_det, hN_red, stdColDatum]

end New.Exchange

/-!
## Vanishing of an equivariant lift on the data with a matched function

`New.Exchange.IsEquivariantLift` says that `𝒟` maps local data at the places `𝔠.ramifiedPlaces`
equivariantly to automorphic functions. `New.Space.Splitting.centreCoeff` is the Fourier coefficient
along the centre of the unipotent radical of the parabolic subgroup attached to a splitting
`New.Space.Splitting`. The standard datum of the frame of a splitting `D` is `New.stdColDatum` of
the dual block `dualL` of `adaptedFrame 𝔠.readsAt D`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.LargeTriple
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Parabolic theta terms, equal ranks, and the exchange identity for the large triple

The theta kernel of the dual pair (U(X), U(V)) is unfolded along a splitting of X over W₁ with an
isotropic frame. It becomes a sum of terms `New.Space.Splitting.thetaTerm` indexed by rational
matrices. Take a standard datum v ⊗ Φ, with v real and Φ an explicit function at the finite places
A. Its terms are computed at points n(c, z) m(q, g) of the parabolic subgroup. They are expressed
through the theta functional `New.Exchange.thetaOnRealData` of the smaller pair (W₁, V). For
V = V' ⊕ W₁ this functional factors as a product. Let `𝔠` be a tamely ramified character,
`V = V' ⊕ W₁`, and `X` equal to `W₁` plus a hyperbolic space. Then the identity between the theta
integrals `New.Exchange.thetaLarge` and `New.Exchange.thetaSmall` for standard data follows from an
identity of periods over `[U W₁]`, under conditions on the rank of `W₁`, the signs and the data,
when `W₁` splits off a hyperbolic plane.

## Main definitions and results

* `New.Exchange.thetaTerm_eq_and_centreCoeff_eq_zero`: the terms are integrable
  (`hasIntegrableTerms_localDatum_of_eq_stdDatum`), each is an explicit factor times a value of
  `New.Exchange.thetaOnRealData` (`thetaTerm_localDatum_of_eq_stdDatum`), and the Fourier
  coefficient of the theta integral at `j • T` (`j` the purely imaginary element of the Weil data)
  vanishes if some signs represent the Gram matrices of all points with non-zero real slice but do
  not represent the matrix T (`centreCoeff_thetaIntegral_localDatum_eq_zero`).
* `New.Exchange.thetaOnRealData_boxProd_eq_mul`: on a product of real data, the functional of the
  datum built from a vector for (W₁, V') and a vector for (W₁, W₁) is the one for (W₁, V') times the
  theta kernel `New.pairTheta` of the pair (W₁, W₁).
* `New.Exchange.thetaLarge_eq_apply_one_of_even_rank`: if `W₁` has even rank and splits off a
  hyperbolic plane, the theta integral of `(W₁, W₁)` on the datum `χ⁻¹ ∘ det` is constant.
* `New.Exchange.RowColExchangeIdentity`: the two theta integrals are proportional on the standard
  data `New.stdRowDatum` and `New.stdColDatum`, with a condition on the size of the factor.
* `New.Exchange.IsPeriodIdentity`: the identity of periods over `[U W₁]` between real slices.
* `New.Exchange.exists_thetaLarge_eq_smul_of_isPeriodIdentity`,
  `New.Exchange.rowColExchangeIdentity_of_periods`: the identity for `V = V' ⊕ W₁`, where `X` is
  `W₁` plus a hyperbolic space, follows from an identity of periods over `[U W₁]`, for one character
  and for all characters, when `W₁` splits off a hyperbolic plane.

Notions from other files:
* `New.Space.integrated`: the bounded bilinear map (v, f) ↦ v ⊗ f = ∫ v(y) ϱ(y)f dy, for v in the
  Fock space, f in 𝒮(V), y over real vectors in Fock coordinates.
* `New.Exchange.IntegralFrame.stdDatum`: for a frame with blocks K, I, L and a function G, the
  function y ↦ G(y (K|I)) on integral y, and 0 elsewhere.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work.
-/

/-!
## Terms of a standard datum at a point of the parabolic subgroup

`New.Exchange.namedVector` is the vector given by a function at the places A, read through π
(`New.Exchange.ReadsAt`), and the vacuum elsewhere. `New.Exchange.realSlice` is the slice of a real
datum for (X, V) at a point of Hom(isotropic frame, V), a real datum for (W₁, V).
-/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.Fintype _root_.Prod _root_.GRHReadable.New.SemilocalField

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b m : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m] {s : n → ℤˣ}
  {t : a → ℤˣ} {r : m → ℤˣ} {X : Space E m r} (W₁ : Space E n s) (D : X.Splitting W₁ b)
  (V : Space E a t)

/-!
## A product formula for the theta functional on real data
-/

/-- Take the pair (W₁, V' ⊕ W₁), the datum built from a vector f for (W₁, V') and a vector F for
(W₁, W₁), the translation (c; 0), the point (g, u ⊕ l) and a product φ ⊗ v of real data. Here
`New.Exchange.thetaOnRealData` sends a real datum to θ(ϱ(translation) ω(point) (real datum ⊗ finite
vector)), with θ the theta distribution, ϱ the Heisenberg translation and ω the Weil representation
with the two given characters. With characters α, αβ it is a product of two factors. The first is
`New.Exchange.thetaOnRealData` for (W₁, V') with characters α, β at f, c, (g, u), φ. The second is
the theta kernel `New.pairTheta` of (W₁, W₁) with characters α, α at (g, l), for the datum v ⊗ F. -/
lemma thetaOnRealData_boxProd_eq_mul {E n b : Type} {s : n → ℤˣ} {t' : b → ℤˣ}
    [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
    {W₁ : Space E n s} (V' : Space E b t') (α β : AutChar E) (f : 𝒮 (W₁.hom V')) (F : 𝒮 (W₁.hom W₁))
    (c : Matrix b n (𝔸 E)) (g : G E s) (u : G E t') (φ : PairFock E s t') (v : PairFock E s s)
    (l : G E s) :
    thetaOnRealData W₁ (V'.sum W₁) α (α * β) (boxProd (homSigns_sum_target signs_comp_refl) f F)
        (fromRows c 0) (g, G.sum (u, l))
        (Fock.realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) φ v) =
      thetaOnRealData W₁ V' α β f c (g, u) φ *
        pairTheta W₁ W₁ α α (integrated (W₁.hom W₁) v F) (g, l) := by
  -- The datum is a product along `V'.sum W₁`, and `pairWeil`, the Heisenberg operator `ϱ` and `θ`
  -- act factor by factor; on the second factor the translation is by `0`.
  let box : 𝒮 (W₁.hom V') → 𝒮 (W₁.hom W₁) → 𝒮 (W₁.hom (V'.sum W₁)) :=
    (boxProd (homSigns_sum_target signs_comp_refl) · ·)
  have h_weil (f₁ : 𝒮 (W₁.hom V')) (f₂ : 𝒮 (W₁.hom W₁)) :
      pairWeil W₁ (V'.sum W₁) α (β * α) (g, G.sum (u, l)) (box f₁ f₂) =
        box (pairWeil W₁ V' α β (g, u) f₁) (pairWeil W₁ W₁ α α (g, l) f₂) :=
    pairWeil_boxProd_target (hs := rfl) (h_block := by simp) ..
  have h_heis (f₁ : 𝒮 (W₁.hom V')) (f₂ : 𝒮 (W₁.hom W₁)) :
      ϱ (W₁.hom (V'.sum W₁)) (matrixToVec (fromRows c 0)) (box f₁ f₂) =
        box (ϱ (W₁.hom V') (matrixToVec c) f₁) f₂ :=
    (rho_boxProd ..).trans (congrArg (box _) (Heisenberg.Rep.rho_zero_apply ..))
  simp only [thetaOnRealData, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [← boxProd_integrated, mul_comm α β, h_weil, h_heis, pairTheta]
  exact theta_boxProd_target (hs := rfl) (h_block := rfl) ..

end New.Exchange

/-!
## Equal ranks, and the exchange identity for the large triple from an identity of periods

`[U W]` is the quotient of the adelic unitary group of `W` by its rational points. Integrals over it
are taken against the measure `W.quotMeasure`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.RemovingPlanes
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.G end GRHReadable.New.G
namespace GRHReadable.New.Space end GRHReadable.New.Space
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Change of point and sign, and descent of the exchange identity by removing hyperbolic planes

This file records how forms and theta integrals behave under passage to opposite signs and under
change of point. It also descends the exchange identity `New.Exchange.RowColExchangeIdentity`
between theta integrals from a pair of large spaces to the pair with hyperbolic planes removed. For
any number of planes there is a space with an adapted splitting over a given space `W`.

## Main definitions and results

* `New.Exchange.isForm_neg_iff_and_integral_neg`: passing to the opposite signs (`G.neg`, the
  identity on matrices) preserves forms of a given type and integrals over the quotient, if it
  matches the rational points of the two spaces.
* `New.Exchange.exists_thetaLarge_thetaSmall_eq_circle_mul`: triples of spaces with the same signs
  have the same integrals `thetaLarge` and `thetaSmall`, up to one translation and numbers of
  modulus one.
* `New.Exchange.RowColExchangeIdentity.cone`: the identity descends along one plane of adapted
  splittings, to the cone integral of the real vector, if `rk W` is even and `rk V ≥ rk W / 2`;
  `New.Exchange.RowColExchangeIdentity.dualCone` is the case `rk V < rk W / 2`, on the other side of
  Poisson's formula.
* `New.Exchange.exists_rowColExchangeIdentity_removing_planes`: the identity descends along the
  planes of an adapted splitting, if `rk W` is even and `V'` has as many more negative signs than
  `V` as planes.

Notions from other files:
* `New.Exchange.RowColExchangeIdentity W V U μ σ x y ℓ`: the real vectors `x`, `y` are Schwartz
  vectors (all their weighted norms are finite), and for every tame character `𝔠` of weight `μ` the
  theta integrals `thetaLarge` over `[U(V)]` and `thetaSmall` over `[U(U)]` are proportional on
  standard data, with a factor `c` such that `D |c| ^ 2` is
  `lValueProdInt 𝔠 (rk V - rk W / 2) * ℓ 𝔠` for a constant `D` that does not depend on `𝔠`. The
  bijection `σ : b ⊕ r ≃ n` of the index sets of `U`, `V`, `W` orders the rows of the standard data.
* `New.Space.Splitting`: a decomposition V = (lE^p ⊕ kE^p) ⊥ iV₀ over E: isotropic frames l, k with
  l*Jk = 1, an isometry i from V₀ orthogonal to both, and rk V = rk V₀ + 2p.
* `New.Exchange.realSlice A U x`: the slice at `x` of a real vector for `(W', U)` in the mixed model
  of the splitting `A` of `W'` over `W`, a real vector for `(W, U)`; at `x = 0` it is the zero term.
* `New.stdColDatum χ z`: the standard datum `y ↦ χ⁻¹(det (z y))`, supported on the integral `y` for
  which this determinant is a unit.

## Relation to the literature

See `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

namespace New.Exchange

/-! ## Forms and theta integrals under change of point and sign -/

section ChangeOfSpace

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.Space _root_.GRHReadable.New.G

variable {E : Type} [Field E] [CMType E] {n a : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] {s : n → ℤˣ} {t : a → ℤˣ}

variable [WeilData E]

/-- Let the points of `W` and `W₁` differ by a rational matrix `c` on the left and by `k` in the
adelic unitary group on the right, and let `V`, `V₁` have the same signs. Let the semilocal field
`F` be read off from the finite adeles at the places `A` by `π` (`ReadsAt`). For any characters `α`,
`β`, consider the datum with real part `v`, the function `Φ` of the components in `F`, and the
vacuum at the other places. Its theta integral for `(W, V)` at `g` is `u` times that for `(W₁, V₁)`
at `k * g`, where `u` has modulus one and does not depend on `v`, `Φ`, `g`. -/
lemma exists_circle_thetaIntegral_localDatum_eq_mul (W W₁ : Space E n s) (V V₁ : Space E a t)
    (c : GL n E) (k : G E s) (hk : W.x = (c.map toAdele)⁻¹ * W₁.x * k.toUnitary) (α β : AutChar E)
    {F : Type} [SemilocalField F] {A : Set (FinPlace E)} {π : 𝔸f E →+* F} (hπ : ReadsAt A π) :
    ∃ u : Circle, ∀ (v : PairFock E s t) (Φ : Matrix a n F → ℂ) (g : G E s),
      thetaIntegral W V α β (localDatum W V v Φ hπ) g =
        u * thetaIntegral W₁ V₁ α β (localDatum W₁ V₁ v Φ hπ) (k * g) := by
  -- Landherr's theorem gives `c'`, `k'` that move `V₁` to `V`. Left translation by `(k, k')`
  -- carries the theta kernel of `(W, V)` to that of `(W₁, V₁)`, up to the value
  -- `β (det k) / α (det k')` of the characters.
  obtain ⟨c', k', hc', hk', emb_conj⟩ :
      ∃ (c' : GL a E) (k' : G E t) (hc' : c'.valᴴ * V₁.J * c'.val = V.J),
        V.x = (c'.map toAdele)⁻¹ * V₁.x * k'.toUnitary ∧
        ∀ γ : U V.J, V₁.ratEmbed (U.conj c' hc' γ) = k' * V.ratEmbed γ * k'⁻¹ :=
    V₁.exists_x_eq_and_ratEmbed_conj_eq V
  -- A space enters `θ` only through its rational vectors.
  have θ_eq (f : 𝒮 ((W₁.move k).hom (V₁.move k'))) :
      (W.hom V).θ f = ((W₁.move k).hom (V₁.move k')).θ f := by
    simpa using theta_eq_theta_omega (g := 1)
      (fun y hy ↦ by simpa using mem_ratVectors_hom_move hk hk' hy) f
  let u : Circle := β.val k.det / α.val k'.det
  refine ⟨u, fun v Φ g ↦ ?_⟩
  let kernel₁ (h : G E t) : ℂ := pairTheta W₁ V₁ α β (localDatum W₁ V₁ v Φ hπ) (k * g, h)
  -- The datum and the Weil representation depend on the spaces only through their signs.
  have h_datum : localDatum W V v Φ hπ = localDatum W₁ V₁ v Φ hπ := by
    delta localDatum schrodingerOp
    rfl
  have kernel_eq (h : G E t) :
      pairTheta W V α β (localDatum W V v Φ hπ) (g, h) = u * kernel₁ (k' * h) :=
    calc pairTheta W V α β (localDatum W V v Φ hπ) (g, h)
      _ = pairTheta (W₁.move k) (V₁.move k') α β (localDatum W₁ V₁ v Φ hπ) (g, h) := by
        rw [h_datum]
        exact θ_eq (pairWeil W V α β (g, h) (localDatum W₁ V₁ v Φ hπ))
      _ = u * kernel₁ (k' * h) := by rw [pairTheta_move, Circle.coe_div, div_eq_mul_inv]
  -- Translation by `k'` identifies the quotients by `V.Γ` and by `V₁.Γ = k' V.Γ k'⁻¹`.
  have Γ_conj (γ : G E t) : γ ∈ V.Γ ↔ MulAut.conj k' γ ∈ V₁.Γ := by
    simp [Γ, reindex_equiv (U.conj _ hc'), emb_conj]
  have kernel₁_inv (γ : V₁.Γ) (h : G E t) : kernel₁ (γ • h) = kernel₁ h :=
    (pairThetaKer W₁ V₁ α β).swap.theta_rat_mul γ γ.property h
  have same_distrib : ProbabilityTheory.IdentDistrib (fun h : G E t ↦ kernel₁ (k' * h)) kernel₁
      V.quotMeasure V₁.quotMeasure :=
    identDistrib_orbitMeasure_comp (measurePreserving_count ((MulAut.conj k').subtypeEquiv Γ_conj))
      (measurePreserving_mul_left _ k') (by simp [Subgroup.smul_def, mul_assoc]) kernel₁_inv
  calc thetaIntegral W V α β (localDatum W V v Φ hπ) g
    _ = ∫ h, u * kernel₁ (k' * h) ∂V.quotMeasure := congrArg _ (funext kernel_eq)
    _ = u * thetaIntegral W₁ V₁ α β (localDatum W₁ V₁ v Φ hπ) (k * g) := by
      rw [integral_const_mul, same_distrib.integral_eq]
      rfl

/-- Let the points of `W` and `W₁` differ by a rational matrix `c` on the left and `k` in the adelic
unitary group on the right, and let `V`, `V₁` have the same signs. Let `𝔠` be a character of
`[U(1)]` of weight `μ` at the infinite places, tamely ramified at a finite set `𝔠.ramifiedPlaces`
of split places. For a vector `v` of the Fock space and a function `Φ` of matrices over the product
`LocProd` of the completions at these places, `thetaLarge W V 𝔠 v Φ` is the theta integral over
`[U(V)]` of the datum that is `v` at the infinite places, `Φ` at the ramified places and the vacuum
elsewhere. Its value at `g` is `u` times the value for `(W₁, V₁)` at `k * g`, where `u` has modulus
one and does not depend on `v`, `Φ`, `g`. -/
lemma exists_thetaLarge_eq_mul_thetaLarge (W W₁ : Space E n s) (V V₁ : Space E a t)
    (c : GL n E) (k : G E s) (hk : W.x = (c.map toAdele)⁻¹ * W₁.x * k.toUnitary)
    {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) :
    ∃ u : Circle, ∀ (v : PairFock E s t) (Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (g : G E s),
      thetaLarge W V 𝔠 v Φ g = u * thetaLarge W₁ V₁ 𝔠 v Φ (k * g) :=
  exists_circle_thetaIntegral_localDatum_eq_mul W W₁ V V₁ c k hk (rankTwist 𝔠.character⁻¹ n)
    (rankTwist 𝔠.character⁻¹ n) 𝔠.readsAt

end ChangeOfSpace

/-!
## Descent of the exchange identity along hyperbolic planes

The identity passes from `(W ⊕ H, V ⊕ H, U)` to `(W, V, U)` by taking constant terms along the new
isotropic line. On the side of `U` only the zero vector contributes
(`integral_thetaSmall_lineRadical_eq_mul_thetaSmall`); on the side of `V ⊕ H` the constant term is a
cone integral. Throughout, `New.Exchange.realSlice A U 0` gives the zero term along `A` of real
data.
-/

end New.Exchange
end GRHReadable
end


