-- Prove2me | Definitions.hex_7a.hex_66.Def_GRHReadableT084
-- name    : GRHReadableT084
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:26:58.047569+00:00
-- url     : https://prove2.me/theorems/7a6619b6-5b8c-577a-9105-98088dbc3a09
-- title:
--   Definitions bundle GRHReadableT084 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 106 declarations of that development: 16 definitions, 1 inductive type or structure, 1 instance and 88 theorems. The definitions and types are `GRHReadable.New.GaloisRep.PadicPlaceEmbedding.comap`, `GRHReadable.New.IsMatched`, `GRHReadable.New.Variety.HasSignType`, `GRHReadable.New.Variety.IsCuspidalType`, `GRHReadable.New.Variety.IsEllipticSimilitude`, `GRHReadable.New.Variety.IsLieRoot`, `GRHReadable.New.Variety.Model.cosetSum`, `GRHReadable.New.Variety.affineToLines`, `GRHReadable.New.Variety.eigenReflection`, `GRHReadable.New.Variety.fixedToEigen`, `GRHReadable.New.Variety.invAutInFrame`, `GRHReadable.New.Variety.lieRoots`, `GRHReadable.New.Variety.localTerm`, `GRHReadable.New.Variety.markedReflection`, `GRHReadable.New.Variety.numberedRoots`, `GRHReadable.New.Variety.offClosedFibre`, `GRHReadable.New.kerCompNorm`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Landherr`, `Lib.Adelic.TraceFormula.ChangingSigns`, `Lib.ClassField.Global.CMSplittingCharacters`, `Lib.ClassField.GreenbergWiles.SelmerLevels`, `Lib.Cohomology.ProperBaseChange.Theorem`, `Lib.GaloisRep.BaseChange.CommutingHeckeFamilies`, `Lib.GaloisRep.Main.LocalConditions`, `Lib.LocalGL.Iwahori.QuadraticRelation`, `Lib.PadicComparison.Duality.GoodPairs`, `Lib.PadicComparison.Duality.LineIntegration`, `Lib.PadicHodge.Crystalline.HodgeTateJumps`, `Lib.PadicHodge.Crystalline.Regularity`, `Lib.PadicHodge.Kisin.PeriodMatrixBasis`, `Lib.PadicHodge.RadiusLemma`, `Lib.Shimura.HeckeTower.HeckeData`, `Lib.Shimura.TraceFormula.DefiniteTrace`, `Lib.Shimura.Transfer.MarkedPairs`, `Lib.Weil.Unramified.HeckeGL`, `Lib.Weil.Unramified.SplitHecke`.
--
--   **Imports.** It imports the bundles `GRHReadableT061`, `GRHReadableT062`, `GRHReadableT063`, `GRHReadableT064`, `GRHReadableT067`, `GRHReadableT068` and `GRHReadableT074` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT098`, `GRHReadableT099`, `GRHReadableT100`, `GRHReadableT101`, `GRHReadableT102`, `GRHReadableT103`, `GRHReadableT104`, `GRHReadableT105` and `GRHReadableT106`; the proofs of `GRHReadable.New.exists_sorted_isIwahoriEigen_of_diagGL_smul` and `GRHReadable.New.exists_sorted_of_detChar`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_b1.hex_73.Def_GRHReadableT061
import Definitions.hex_44.hex_21.Def_GRHReadableT062
import Definitions.hex_21.hex_fe.Def_GRHReadableT063
import Definitions.hex_a3.hex_b9.Def_GRHReadableT064
import Definitions.hex_f9.hex_6b.Def_GRHReadableT067
import Definitions.hex_20.hex_53.Def_GRHReadableT068
import Definitions.hex_4a.hex_9b.Def_GRHReadableT074

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.CMSplittingCharacters
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# CM fields: complex conjugation, invariant ideles and splitting characters

This file treats a CM field `L` over its maximal real subfield `L⁺`. The chosen complex conjugation
`c = New.cmConj` of `Ω` acts on the Galois group `Gal(Ω/E)` of a CM field `E` by `g ↦ c g c`, and on
the places of `Ω`.

## Main definitions and results

* `New.Cohomology.upsilon_eq_quadraticIdeleChar`: on the ideles fixed by conjugation (the ideles of
  `L⁺`), a splitting character is the quadratic character `η` of `L/L⁺`
  (`New.Cohomology.quadraticIdeleChar`), which is `1` on the ideles `a z z̄` with `a = ā`
  (`New.Cohomology.IsRealTimesNorm`) and `-1` on the others.
* `New.nonempty_splittingChar`: a splitting character exists when `E` contains a primitive 5040-th
  root of unity and every root of unity of `E` is `δ / δ̄` for a unit `δ` of `𝓞 E` with
  `∏ w, Φ w δ = 1`.
* `New.artinMap_star`, `New.IsPlaceOver.conjPlace_star`, `New.IsFrob.conjPlace_conjGal`,
  `New.conjGal_mem_inertiaGroup_iff`: conjugation is compatible with the Artin map, places,
  Frobenius elements and inertia.
* `New.IsFromU1.apply_idOrConjInv`, `New.IsFromU1.eq_one_of_mem_decompGroup`,
  `New.IsFromU1.eq_one_of_mem_inertiaAbove`: a character `χ` with `χ (Art x) = η (x / x̄)`
  (`New.IsFromU1 S I χ`) is invariant under `g ↦ (c g c)⁻¹`, trivial on decomposition groups above
  `S` and unramified outside `I` and its conjugates.

Notions from other files:
* `New.SplittingChar L`: a unitary Hecke character `υ` of `L` with `υ x̄ = (υ x)⁻¹` that is
  `∏ τ, x_τ / |x_τ|` on the ideles whose finite part is a unit; `υ.atUniformizer w` is its value at
  the chosen uniformiser at the finite place `w`.
* `New.Ω`: an algebraic closure of `ℚ`; the fields `E` with a Galois group `Gal(Ω/E)` carry an
  embedding in it (`New.EmbeddedNumberField`).
* `New.IsFromU1 S I χ`: `χ` is locally constant and `χ (Art x) = η (x / x̄)` for a character `η` of
  the finite ideles that is trivial on `Eˣ` and on the ideles that are units off `S ∪ S̄` and `≡ 1`
  at the places of `I` off `S ∪ S̄`.

## Relation to the literature

Known result: Type A₀ Hecke characters and extension of a CM field's quadratic character. The
results on `New.IsFromU1` concern characters of the norm-one torus of a CM field that are tamely
ramified off `S ∪ S̄`. A splitting character extends the quadratic character and is everywhere
unramified of weight one; such an extension exists under the hypotheses of
`New.nonempty_splittingChar`, but not for every CM field. Source: A. Weil, On a certain type of
characters of the idèle-class group of an algebraic number-field, Tokyo–Nikko symposium 1955 (1956);
exposition A. Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, §4.

See also `Lib.ClassField.Global.AlbertBrauerHasseNoether` and `Lib.ClassField.Places.LocalFields`.
-/

/-!
## Invariant ideles and splitting characters at inert places

Here `L⁺ = maximalRealSubfield L`, `star` (written `z ↦ z̄`) is complex conjugation on `L`, its
finite adeles `𝔸f L` and its places, `New.CMType` chooses an embedding `Φ w` for each infinite
place `w`, `New.principalIdele` is the diagonal map to the finite ideles, `adeleNorm K L` is the
norm of finite adeles from `L` to `K`, and `finAdeleIncl K L` is base change of finite adeles from
`K` to `L`. For a character `χ` of `Gal(Ω/L⁺)`, `abelianLift χ (artinMap _ b)` is its value at
the Artin symbol of the finite idele `b`, and `IsProGalois (ker χ) L Ω` says that `χ` cuts out
`L`: its kernel is `Gal(Ω/L)`. Finally `0 < c` for `c : ℂ` means that `c` is a positive real
number.
-/

/-!
## Existence of a splitting character

`New.nonempty_splittingChar` constructs a splitting character `New.SplittingChar E` of a CM field
`E` that contains a primitive 5040-th root of unity (`New.HasPrimitiveRoot5040`) and in which every
root of unity is `δ / δ̄` for a unit `δ` of `𝓞 E` with `∏ w, Φ w δ = 1`.

The adeles `New.𝔸 E` have one factor `ℂ` for each infinite place, in which `E` is embedded by the
chosen embedding `Φ w` of `New.CMType`.
-/

/-! ## Complex conjugation on the Galois group, places and Artin map; characters from U(1) -/

namespace New

variable {ℓ : ℕ} [ThePrime ℓ]
  {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {A : ClosurePlace} {v : FinPlace E} (b : Bool) (g : Gal(Ω/E))

/-! ### Conjugation on the Galois group and on places -/

/-- The global Artin map of a CM field `E` is compatible with complex conjugation: if the Artin
symbol of the finite idele `x` is the class of `g ∈ Gal(Ω/E)`, then that of the conjugate idele `x̄`
is the class of `conjGal g = c g c`, where `c` is the chosen complex conjugation of `Ω`. -/
lemma artinMap_star {x : (𝔸f E)ˣ} (h : artinMap Gal(Ω/E) x = g) :
    artinMap Gal(Ω/E) (star x) = conjGal g := by
  -- Norm compatibility (`artinMap_map_adeleNorm`) for `E` as an extension of itself through complex
  -- conjugation.
  let h_starAlgebra : Algebra E E := (starRingEnd E).toAlgebra
  have h_art : artinMap Gal(Ω/E) (star (star x)) = g := by rwa [star_star]
  -- `star (star x)` is the image of `star x` and the degree is one, so its norm is `star x`
  have h_incl : ((star (star x) : (𝔸f E)ˣ) : 𝔸f E) = finAdeleIncl E E ((star x : (𝔸f E)ˣ) : 𝔸f E) :=
    rfl
  have h_norm : (star (star x)).map (adeleNorm E E) = star x := by
    rw [Units.ext_iff, Units.coe_map, h_incl, adeleNorm_finAdeleIncl,
      Module.finrank_of_bijective_algebraMap starMulAut.bijective, pow_one]
  rw [← h_norm]
  exact artinMap_map_adeleNorm h_art _ cmConj_algebraMap (cmConj_conjGal_smul g)

variable {g}

/-- Let E be a CM field. If the valuation subring A of Ω lies over the finite place v of E, then
the conjugate place of A under the chosen complex conjugation lies over the conjugate prime
v̄. -/
lemma IsPlaceOver.conjPlace_star (h : IsPlaceOver A v) : IsPlaceOver (conjPlace A) (star v) := by
  intro x
  have h_conj : cmConj.toRingHom (algebraMap E Ω (x : E)) = algebraMap E Ω (star (x : E)) :=
    cmConj_algebraMap (x : E)
  rw [conjPlace, comap_apply_lt_one_iff, h_conj, mem_star_place]
  exact h (star x)

/-! ### Characters that come from U(1) -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.Landherr
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sums of two squares, Landherr's theorem and the Hasse principle for unitary cocycles

Let `E` be a CM field with `New.HasPrimitiveRoot5040 E`, and let `F` be its maximal real subfield.
The file starts with a result on sums of two squares in quadratic algebras over `F`. It then proves
Landherr's theorem: a hermitian space that has an orthonormal frame at the finite places is
determined up to rational isometry by its signs at the infinite places. Finally it proves the Hasse
principle for cocycles of a cyclic Galois group of prime order in the definite unitary group, which
is used for base change. There `E' / E` is a Galois extension of CM fields of prime degree, and
`σ ≠ 1` generates its group.

## Main definitions and results

* `New.exists_sq_add_sq_quadraticAlgebra`: for `E` with a CM type, a totally positive `p` in `F` is
  a sum of two squares in `F[X] / (X² - (q p - B²))` for every `B` in `F`. This holds when `p` has
  valuation `1` outside a set `S` of finite places of `E`, and `q` has valuation `1` at the places
  of `S` and at their complex conjugates.
* `New.Core.exists_form_eq_one`: a hermitian matrix representing `1` over the adeles does so over
  `E`.
* `New.Core.exists_rat_frame_of_adelic`: the same for a diagonal matrix of signs, by induction on
  the columns.
* `New.Space.landherr`, `New.Space.exists_x_eq_and_ratEmbed_conj_eq`: two spaces with the same signs
  differ by a rational change of basis and by moving the point.
* `New.U.hasse_principle_coboundary`: a cocycle that splits over the finite adeles splits
  rationally; the proof combines Hilbert 90 for `GL n` with Landherr's theorem `New.Space.landherr`.

Notions from other files:
* `New.CMType`: makes the field `E` a CM number field with a chosen complex embedding `Φ w` of `E`
  for each infinite place `w`.
* `New.𝔸`: the product of one copy of `ℂ` for each infinite place of `E` and the finite adeles
  `𝔸f E`; this is the adele ring of `E` when `E` is totally complex.
* `New.Space`: a hermitian space with a point. It is a matrix `J` over `E` and `x : GL n (𝔸 E)`
  with `xᴴ J x` equal to `New.stdForm E s`, which is `diag(s)` at the infinite places and `1` at
  the finite places.

## Relation to the literature

Known result: Landherr's Hasse principle for hermitian forms. The Hasse principle is proved only
for adelically unimodular spaces of equal signature over a CM field containing the roots of unity of
order 5040. It uses Hasse's norm theorem and strong approximation for the adeles instead of
Hasse-Minkowski. Source: W.
Landherr, Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper, Abh. Math.
Sem. Hamburg 11 (1936) 245-248; M. Kneser, Lectures on Galois cohomology of classical groups, TIFR
47 (1969), §5.5.
-/

/-!
## A totally positive number as a sum of two squares

Here `QuadraticAlgebra F μ 0` is `F[X] / (X² - μ)`.
-/

/-!
## Landherr's theorem

Vectors are one-column matrices `Matrix n Unit _`.
-/

/-!
## Galois descent and the Hasse principle for unitary cocycles

`New.twistedNorm τ p δ` is the twisted norm `δ · τ δ ⋯ τ^(p-1) δ`; `New.U.mapEnd` and `New.galoisGf`
are the entrywise actions of `σ` on rational and finite adelic unitary matrices.
-/

section UnitaryHassePrinciple

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.UniqueFactorizationMonoid _root_.ComplexOrder _root_.NumberField.ComplexEmbedding _root_.Module _root_.Matrix.Module _root_.GRHReadable.Function _root_.Function _root_.IsGalois

namespace New

variable {E E' n : Type} [Field E] [NumberField E] [Field E'] [NumberField E']
  [Algebra E E'] [IsGalois E E'] [Fintype n] [DecidableEq n] {σ : Gal(E'/E)}

/-- For E'/E a Galois extension of number fields of prime degree and σ ≠ 1 in its Galois group,
every element of E' fixed by σ lies in E. -/
lemma mem_range_algebraMap_of_fixed_of_prime (hσ : σ ≠ 1) [Fact (finrank E E').Prime] ⦃x : E'⦄
    (hx : σ x = x) :
    x ∈ (algebraMap E E').range := by
  -- The group has prime order, so every element is a power of `σ`.
  rw [RingHom.mem_range, ← Set.mem_range, mem_range_algebraMap_iff_fixed,
    (bijective_pow_of_ne_one_of_prime_finrank hσ).surjective.forall]
  simp [iterate_fixed hx]

/-- For E'/E a Galois extension of number fields of prime degree and σ ≠ 1 in its Galois group,
every finite adele of E' fixed by σ comes from a finite adele of E. Here `adeleMap σ` is the action
of σ on the finite adeles `𝔸f E'` and `finAdeleIncl E E'` includes the finite adeles of E in
these. -/
lemma mem_range_finAdeleIncl_of_adeleMap_eq (hσ : σ ≠ 1) [Fact (finrank E E').Prime] ⦃x : 𝔸f E'⦄
    (hx : adeleMap σ x = x) : x ∈ (finAdeleIncl E E').range := by
  rw [mem_range_finAdeleIncl_iff, (bijective_pow_of_ne_one_of_prime_finrank hσ).surjective.forall]
  simp [← adeleMap_gal_pow, iterate_fixed hx]

end New

end UnitaryHassePrinciple
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.HeckeGL
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke operators of GL_n at a finite place and local criteria for principal level

Let w be a finite place with uniformiser ϖ, let K = `New.localIntGL` = GL_n(O_w), and let k_w be the
residue field. `New.basicDoubleCoset` n w j is the set of g with g and ϖ g⁻¹ integral and det g of
order j. T_j = `New.heckeGL` is the action of its indicator function with vol K = 1. On K-fixed
vectors, T_j is computed as a sum over subspaces of k_w^n, and T_i and T_j are related when
n = i + j.

## Main definitions and results

* `New.basicCosetRep`, `New.basicDoubleCoset_eq`: a representative for each subspace;
  `New.basicDoubleCoset` is one double coset.
* `New.heckeGL_eq_sum`: on K-fixed vectors, T_j is a sum over the subspaces of dimension j.
* `New.heckeGL_dual`: for n = i + j, T_j is ϖ times the operator of the inverse coset of T_i.
* `New.sub_one_mem_span_iff_atPlace`: for an integral point, a congruence modulo `a` is tested at
  the primes dividing `a`.
* `New.inf_supportedOn_le_principalLevel`: integral points supported on primes that, with their
  conjugates, do not divide `a` have principal level `a`.
* `New.block_embFin`: the block matrix `diag (γ, 1)`, relabelled along `ε`, commutes with the
  embedding into finite adeles.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K.
* `New.heckeFun`: For a function f on G, the operator ∑ f(g)π(g), summed over chosen representatives
  g of G/K (zero if infinitely many terms are nonzero): the action of f for vol K = 1.
* `New.U.block`: The block diagonal embedding U(1_m) × U(1_l) → U(1_n) of unitary groups of identity
  matrices, along a bijection of the disjoint union of m and l with n.

## Relation to the literature

Known result: the decomposition of the double coset of diag(ϖ 1_j, 1) in GL_n(E_w) into single
cosets, indexed by the subspaces of dimension j of k_w^n.

See also `Lib.Adelic.Unitary.CongruenceLevels`.
-/

noncomputable section

/-!
## Basic double cosets of GL_n at a place, indexed by subspaces

For g in `New.basicDoubleCoset` n w j, the coset K g is determined by the kernel of g mod w
(`New.residueKer`), a subspace of k_w^n of dimension j. Every such subspace occurs.

Valuations are multiplicative: `v x ≤ 1` means integral and `v ϖ = exp (-1)`.
-/

section HeckeGL

open _root_.GRHReadable.Matrix _root_.Matrix _root_.IsLocalRing _root_.Module _root_.Matrix.Module _root_.Valued _root_.DoubleCoset _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.WithZero _root_.Projectivization

namespace New

variable {n : Type*} {A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  {w : FinPlace E} [CommRing A] [AddCommGroup W] [Module A W]
  {π : Representation A (GL n (LocField w)) W} {j : ℕ} {g : GL n (LocField w)} {i : ℕ}
  {g' : GL n (LocField w)} {m : Type*} {ϖ : (LocField w)ˣ} {z : Matrix m n (LocField w)}
  (U : Submodule (ResField w) (n → ResField w))

attribute [local simp] WithZero.exp_neg

/-- The congruence subgroups `New.localCongruence` n w m are open in GL_n(E_w). -/
lemma isOpen_localCongruence {m : ℕ} : (localCongruence n w m).IsOpen := by
  refine isOpen_congruenceGL (isOpen_integer _) ?_
  -- The level is the closed ball of radius `v (ϖ ^ (m + 1))`, which is open.
  have h_ball : ((v (R := LocField w)).leSubmodule (exp (-(m.succ : ℤ))) : Set (LocField w)) =
      {x | v.restrict x ≤ v.restrict ((uniformizer w ^ m.succ : (LocField w)ˣ) : LocField w)} := by
    ext x
    rw [Set.mem_ofPred_eq, v.restrict_le_iff]
    simp [v_uniformizer]
  rw [h_ball]
  exact isOpen_closedBall _ ((uniformizer w ^ m.succ).isUnit.map v.restrict).ne_zero

/-! ### Reduction of matrices and the kernel of the reduction -/

/-! ### The double cosets and their parametrisation by subspaces -/

/-! ### The Hecke operators on vectors fixed by GL_n(O_w) -/

end New

end HeckeGL

/-! ## Local criteria for principal level and block embeddings -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.HeckeTower.HeckeData
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.AddMonoidHom end GRHReadable.AddMonoidHom
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke elements in group rings, marked triples, local terms and neat levels

Hecke operators for a group `G` with a subgroup `K` are realised inside the group ring `k[G]`, so
they act on every representation of `G` without convolution. With this, the file sets up the data
for counting fixed points of Hecke correspondences for a CM field `E` over K₀ = ℚ(√-d₀). A rigidity
result for frames then shows that the objects counted have no automorphisms at deep level: levels
inside a large place are neat.

## Main definitions and results

* `New.Variety.fixedToEigen`: the elements that send `K`-fixed vectors to eigenvectors of a
  subgroup, in every representation.
* `New.Variety.MarkedTriple`, `New.Variety.countTerm`: triples (coset, rational matrix, mark) and
  the term that an orbit of triples contributes; `New.Variety.IsRegularHecke`: only separable
  matrices contribute.
* `New.Variety.IsSafe`, `New.Variety.invHeckeIsogeny`, `New.Variety.heckeSum`: the safe split places
  and the Hecke elements that appear in the congruence relation.
* `New.Variety.localTerm`: the local term of a fixed point, a polynomial whose coefficients are
  built from the roots of the characteristic polynomial.
* `New.Variety.IsSignedFrameFor.similitude_and_root_norm`: an automorphism scales the form, and its
  eigenvalues have equal moduli.
* `New.Variety.IsSignedFrameFor.eq_one_of_congr_large_norm`: if such an automorphism is congruent to
  `1` modulo an ideal of large norm, it is `1`.
* `New.Variety.eventually_isNeat`: hence levels inside a large place are neat.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K; for χ = 1, the K-fixed vectors.
* `New.ofSplitPlace`: For a split place w, the homomorphism sending g in GL_n(E_w) to the unitary
  finite adelic matrix with component g at w and 1 off w, w̄.
* `New.Variety.GU`: The unitary similitudes: the frames of the scalar forms `c • 1`, `c > 0`
  rational. `New.Variety.GUPlus`: those whose inverse has integral entries.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1;
  `New.stdLevel` is its subgroup of integral points, `New.stdSpace E n` the definite space with form
  `1`.
* `New.basicCosetRep U`: for a subspace U of k_wⁿ of dimension r (k_w the residue field at w), a
  chosen g in GL_n(E_w) with g and ϖg⁻¹ integral, det g of valuation r, and U the kernel of the
  reduction of g.
* `New.levelOf w H`: the elements of `New.stdLevel` whose reductions modulo the places `w i` lie in
  `H`; `New.classAut Γ K g`: the stabiliser Γ ∩ gKg⁻¹ of the coset gK.

## Relation to the literature

Known; see `Lib.Shimura.HeckeTower.Model`, `Lib.Shimura.IntegralModel.TowerExistence` and
`Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## The Hecke algebra inside the group ring, acting on fixed vectors

* `New.Variety.cosetFn`: the map `k[G] → k[G / K]`, `[g] ↦ [gK]`.
-/

section GroupRingOperators

open _root_.MonoidAlgebra _root_.Submodule _root_.MonoidAlgebra.Submodule _root_.QuotientGroup _root_.Representation

namespace New.Variety

variable {G : Type*} (k : Type*) [Group G] [CommRing k] (K : Subgroup G)

variable {k} {a b : k[G]} {W : Type*} [AddCommGroup W] [Module k W]

attribute [local simp] _root_.GRHReadable.New.Variety.cosetFn
/-- The submodule of elements `a` of k[G] with the following property: for every representation π of
G, `a` sends the K-fixed vectors to vectors on which the subgroup J of H acts through π∘ι by the
character χ. By default J = ι⁻¹(K) and χ is trivial. -/
def fixedToEigen {H : Type*} [Group H] (ι : H →* G) (J : Subgroup H := K.comap ι)
    (χ : J →* k := 1) :
    Submodule k k[G] where
  carrier :=
    {a : k[G] |
      ∀ ⦃W : Type⦄ [AddCommGroup.{0} W] [Module k W] ⦃π : Representation k G W⦄ ⦃v : W⦄,
        v ∈ levelSpace π K →
        π.asAlgebraHom a v ∈ levelSpace (π.comp ι) J χ}
  add_mem' := by simp_all
  zero_mem' := by simp_all
  smul_mem' := by simp_all [smul_smul, mul_comm]

variable {K} {D D' D'' : Set G}

/-- For ψ from G/K to a k-module W, the linear map sending a = ∑ a_g [g] in k[G] to ∑ a_g ψ(gK). -/
def Model.cosetSum (ψ : G ⧸ K → W) (a : k[G]) : W := (cosetFn K a).linearCombination k ψ

/-- The basis vector of the trivial coset in k[G / K] is fixed by K. -/
lemma single_one_mem_levelSpace :
    MonoidAlgebra.single (QuotientGroup.mk 1 : G ⧸ K) (1 : k) ∈
      levelSpace (ofMulAction k G (G ⧸ K)) K := by
  intro κ
  -- `κ • (1 K) = κ K = 1 K` as `κ ∈ K`
  simp [← mk_mul_of_mem 1 κ.property]

/-- If `a` is supported on `D`, its image in `k[G / K]` is supported on the cosets of elements of
`D`. -/
lemma spanOn.exists_mem_of_cosetFn_ne_zero (ha : a ∈ spanOn k D) {q : G ⧸ K} :
    cosetFn K a q ≠ 0 → ∃ d ∈ D, (d : G ⧸ K) = q := by
  -- The elements whose function vanishes at `q` form a submodule, which contains `of k G d`
  -- whenever the coset of `d` is not `q`.
  contrapose!
  intro hq
  induction ha using span_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    simp [hq d hd]
  | zero => simp
  | add x y hx_mem hy_mem hx hy => simp_all
  | smul r x hx_mem hx => simp_all

/-- If `a` is supported on `D`, `b` on `D'`, and `D * D' ⊆ D''`, then `a * b` is supported on
`D''`. -/
lemma spanOn.mul (ha : a ∈ spanOn k D) (hb : b ∈ spanOn k D')
    (h_mul : ∀ g ∈ D, ∀ g' ∈ D', g * g' ∈ D'') :
    a * b ∈ spanOn k D'' := by
  have h_prod : a * b ∈ spanOn k D * spanOn k D' := mul_mem_mul ha hb
  rw [spanOn, spanOn, span_mul_span] at h_prod
  -- `[g] [g'] = [g g']`, and `g g' ∈ D''`
  refine span_mono (Set.mul_subset_iff.mpr ?_) h_prod
  rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩
  exact ⟨g * g', h_mul g hg g' hg', map_mul (of k G) g g'⟩

end New.Variety

end GroupRingOperators

/-!
## Marked triples, safe places and Hecke elements in the fixed point count

`Φ v` is the embedding chosen by the CM type at the infinite place `v`, and `v₀` is the one place at
which the hermitian forms may be indefinite. `New.Variety.IsSignedFrame x J` says that the adelic
matrix `x` is a frame for a rational form β that is positive definite off `v₀`, with β J positive
definite at `v₀`. `New.Variety.toFinGL` embeds rational matrices in adelic ones.
-/

section HeckeData

open _root_.NumberField _root_.Cardinal _root_.Polynomial _root_.Module _root_.Matrix.GeneralLinearGroup _root_.Prod _root_.MulAction

variable (E : Type) [Field.{0} E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype.{0} n] [DecidableEq n] {d d₀ : ℕ} [Fact (d % 4 = 3)]

namespace New.Variety

variable {E : Type}
  [Field.{0} E]
  [CMBase E]
  {n : Type}
  [Fintype.{0} n]
  [DecidableEq n]
  (t : E →+* ℂ)
  {ν : ℕ}
  (α : Fin ν → 𝓞 E)
  (P : E[X])
  (μ : ℂ)
  (k : Type*)
  [CommRing k]
  (𝔑 : 𝓞 E)

omit [DecidableEq n] in
/-- A finite type embeds in ℂ. -/
lemma nonempty_embedding_complex : Nonempty (n ↪ ℂ) :=
  (Cardinal.le_def n ℂ).mp (mk_le_aleph0.trans (aleph0_le_mk ℂ))

/-- A chosen injection `n ↪ ℂ` that lists the roots of `t(P)` when these, counted with
multiplicity, are `|n|` distinct numbers (`roots_map_eq_map_numberedRoots`). Otherwise it is an
arbitrary injection. -/
def numberedRoots (t : E →+* ℂ) (P : E[X]) : n ↪ ℂ :=
  have : Nonempty (n ↪ ℂ) := nonempty_embedding_complex
  Classical.epsilon fun r : n ↪ ℂ ↦ (P.map t).roots = Finset.univ.val.map r

omit [CMBase E] [DecidableEq n] in
/-- If some injection `n ↪ ℂ` lists the roots of `t(P)`, then `numberedRoots t P` does. -/
lemma roots_map_eq_map_numberedRoots {t : E →+* ℂ} {P : E[X]}
    (h_exists : ∃ r : n ↪ ℂ, (P.map t).roots = Finset.univ.val.map r) :
    (P.map t).roots = Finset.univ.val.map (numberedRoots t P : n ↪ ℂ) :=
  Classical.epsilon_spec h_exists

open scoped _root_.Classical in
/-- The matrix that describes the signature at `v₀`, written as a polynomial in `Φ v₀ (y)`. The
proposition `ε` chooses the case. In the marked case (`ε` holds) it is `markedReflection y i`. In
the definite case (`ε` fails) it is the identity. See `eigenReflection_eq_ite`. -/
def eigenReflection (ε : Prop) (y : GL n E) (i : n) : Matrix n n ℂ :=
  aeval (y.val.map (Φ v₀))
    (if ε then
      Lagrange.interpolate Finset.univ (numberedRoots (Φ v₀) y.val.charpoly)
        fun j : n ↦ if j = i then 1 else -1
    else 1)

/-- The marked case of `eigenReflection`: the matrix `Q(Φ v₀ (y))`, where `Q` is the Lagrange
polynomial with value `1` at the `i`-th listed root of the characteristic polynomial of `y` and
`-1` at the others (`markedReflection_eq_aeval`). If the roots are distinct, it is `1` on the
`i`-th eigenline and `-1` on the other eigenlines. -/
abbrev markedReflection (y : GL n E) (i : n) : Matrix n n ℂ :=
  eigenReflection True y i

section

variable {E : Type} [Field.{0} E] [NumberField E] (K : Subgroup (GL n (𝔸f E))) (y : GL n E)

/-- For y in GL_n(E) and x in GL_n of the finite adeles of E, the element x⁻¹y⁻¹x of that adelic
group, with y embedded diagonally. -/
abbrev invAutInFrame (x : GL n (𝔸f E)) : GL n (𝔸f E) := x⁻¹ * toFinGL y⁻¹ * x

end

/-! ### Split places and the Hecke elements of the congruence relation -/

/-- Cuspidality of χ: for every idempotent matrix ε ≠ 0, 1, χ is non-trivial on the elements of
J lying in the unipotent group 1 + εM_n(1 − ε). -/
def IsCuspidalType {F : Type*} [Field F] (J : Subgroup (GL n F)) (χ : J →* ℂ) : Prop :=
  ∀ ε : Matrix n n F, IsIdempotentElem ε → ε ≠ 0 → ε ≠ 1 →
    ∃ (j : J) (Y : Matrix n n F), 1 + ε * Y * (1 - ε) = ((j : GL n F) : Matrix n n F) ∧ χ j ≠ 1

variable (n)

variable {n 𝔑}

open scoped _root_.Classical in
/-- For μ : ℂ, the eigenline of the root r at the embedding t : E →+* ℂ lies in the Lie algebra: if
t = Φ v₀, then r = μ; if t is the other embedding above v₀, then r ≠ μ̄; if t lies above a place
v ≠ v₀, then t = Φ v. -/
def IsLieRoot (r : ℂ) : Prop :=
  if InfinitePlace.mk t = v₀ then
    if t = Φ v₀ then r = μ else r ≠ star μ
  else
    t = Φ (InfinitePlace.mk t)

/-! ### The local term -/

open scoped _root_.Classical in
/-- For an embedding `σ : E →+* ℂ`, the roots `r` of σ(P), as polynomials: `r X` if the eigenline of
`r` lies in the Lie algebra, the constant `r` otherwise. It is `r X` exactly in these cases:
* σ = Φ v₀: only `r = μ`;
* σ the other embedding above `v₀`: all `r` other than the conjugate of `μ`;
* σ above a place `v ≠ v₀`: all `r` if σ = Φ v, none otherwise. -/
def lieRoots (σ : E →+* ℂ) : Multiset ℂ[X] :=
  (P.map σ).roots.map fun r : ℂ ↦ (if IsLieRoot σ μ r then X else 1) * C r

/-- For P : E[X] and α : Fin ν → 𝓞 E, with μ the `j`-th listed root of the image of P under Φ v₀:
the polynomial L(μX), with L the Lagrange basis polynomial that is 1 at μ and 0 at the other listed
roots, times ∏ (1 − σ(α i) η), over all i, all embeddings σ and all η in `New.Variety.lieRoots` at
σ. -/
def localTerm (j : n) : ℂ[X] :=
  let r : n ↪ ℂ := numberedRoots (Φ v₀) P
  (Lagrange.basis Finset.univ r j).comp (X * C (r j)) *
    ∏ i : Fin ν, ∏ σ : E →+* ℂ, ((lieRoots P (r j) σ).map fun x : ℂ[X] ↦ 1 - C (σ (α i)) * x).prod

end New.Variety

end HeckeData

/-!
## Rigidity of frames, neat levels and free action

Rigidity of frames, used to show that the objects counted have no automorphisms at deep level. A
matrix `x` over the finite adeles of the CM field `E` is a frame for the form `β`
(`New.Variety.IsFrameFor`) if `xᴴ β x` is the scalar matrix of a unit of `Ô ℚ`.
`New.Variety.IsSignedFrameFor x ℓ β` adds that `β` is positive definite at the infinite places other
than the base place `v₀`, and `β * ℓ` is so at `v₀`. `New.Variety.ratConj y ℓ` is `ℓ` conjugated by
the image of `y` under `Φ v₀`.
-/

section NeatLevel

open _root_.NumberField _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.Multiset _root_.GRHReadable.Ideal _root_.Ideal _root_.NumberField.Ideal _root_.ComplexOrder _root_.GRHReadable.AddMonoidHom _root_.AddMonoidHom _root_.Rat _root_.RingHom _root_.Module _root_.Matrix.Module _root_.Algebra _root_.Ideal.Algebra

namespace New.Variety

section

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype.{0} n] [DecidableEq n] {x : GL n (𝔸f E)} {β : Matrix n n E} {𝔑 : 𝓞 E}

/-- If `xᴴ x` is the scalar matrix of a finite idele `a` of `ℚ`, then the idele norm
`finIdeleAbs a` is a rational number `c`, and `x` is a frame for the positive scalar form `c • 1`.
-/
lemma exists_isScalarFrame_of_gram_eq (a : (𝔸f ℚ)ˣ)
    (h_gram : xᴴ * x.val = finAdeleIncl ℚ E a • 1) :
    ∃ c : ℚ, (c : ℝ) = finIdeleAbs a ∧ IsScalarFrame x c := by
  -- As `ℚ` has class number one, `a = s * u` with `s` rational and `u` a unit at every place; then
  -- `finIdeleAbs a = |s|⁻¹` by the product formula, and `|s|⁻¹ * a = ± u` is a unit of `Ô ℚ`.
  have h_split : a ∈ principalIdele.range ⊔ idelesUnitOff ∅ := by
    simpa [classNumber_eq] using pow_classNumber_mem_principal_sup a
  -- `a = principalIdele s * u` with `s ∈ ℚˣ` and `u` a unit at every place
  obtain ⟨_, ⟨s, rfl⟩, u, hu, rfl⟩ := Subgroup.mem_sup.1 h_split
  -- `u` as a unit of `Ô ℚ`
  let ν : (Ô ℚ)ˣ := (Ô ℚ).unitsEquivUnitsType ⟨u, idelesUnitOff_empty.le hu⟩
  have h_unit : finIdeleAbs u = 1 := by
    simp [finIdeleAbs, ideleAbs_eq_prod_of_v_eq_one, mem_idelesUnitOff.1 hu]
  have h_abs : finIdeleAbs (principalIdele s * u) = (|(s : ℚ)|⁻¹ : ℚ) := by
    rw [map_mul, h_unit, mul_one, finIdeleAbs_principalIdele]
    push_cast
    -- The goal's instance `Algebra ℚ ℚ` agrees with `Algebra.id ℚ` only after unfolding.
    exact congrArg (fun q : ℚ ↦ |(q : ℝ)|⁻¹)
      (show Algebra.norm ℚ (s : ℚ) = s by simp [Algebra.norm_self])
  refine ⟨|(s : ℚ)|⁻¹, h_abs.symm, inv_pos.2 (abs_pos.2 s.ne_zero), ?_⟩
  -- With `c = |s|⁻¹`, `xᴴ (c • 1) x = c • s • u`, which is `u` or `-u` by the sign of `s`.
  rcases abs_choice (s : ℚ) with hs | hs
  · exact ⟨ν, by simp [h_gram, hs, ν, principalIdele, mul_smul, map_smul']⟩
  · exact ⟨-ν, by simp [h_gram, hs, ν, principalIdele, Matrix.map_neg, mul_smul, map_smul']⟩

/-- A matrix `x` with `xᴴ x` the scalar matrix of a finite idele of `ℚ` is a similitude. -/
lemma mem_GU_of_gram_eq (a : (𝔸f ℚ)ˣ) (h_gram : xᴴ * x.val = finAdeleIncl ℚ E a • 1) :
    x ∈ GU E n :=
  let ⟨c, _, h_frame⟩ := exists_isScalarFrame_of_gram_eq a h_gram
  ⟨c, h_frame⟩

/-- If `xᴴ x` is the scalar matrix of a finite idele `a` of `ℚ` and the rational `c` is the idele
norm `finIdeleAbs a`, then `x` is a frame for the positive scalar form `c • 1`. -/
lemma isScalarFrame_of_gram_eq (a : (𝔸f ℚ)ˣ) (h_gram : xᴴ * x.val = finAdeleIncl ℚ E a • 1)
    {c : ℚ} (hc : (c : ℝ) = finIdeleAbs a) :
    IsScalarFrame x c := by
  obtain ⟨c', hc', h_frame⟩ := exists_isScalarFrame_of_gram_eq a h_gram
  rwa [show c = c' by exact_mod_cast hc.trans hc'.symm]

/-! ### Frames and their multipliers -/

/-- If `x` is a frame for the form `β`, the image of `β` under every complex embedding is
hermitian. -/
lemma IsFrameFor.isHermitian_map {f : E →+* ℂ} : IsFrameFor β x → (β.map f).IsHermitian := by
  rintro ⟨ε, hx⟩
  -- Over the adeles `β = ε • x⁻¹ᴴ * x⁻¹`, and conjugation fixes the rational adele `ε`.
  have hε_star : star (finAdeleIncl ℚ E ε) = finAdeleIncl ℚ E ε := by
    simp [star_eq_adeleMap, Subsingleton.elim ((starRingEnd E).comp _) (algebraMap ℚ E)]
  refine IsHermitian.map ?_ _ (map_star_complex f)
  apply Matrix.map_injective (algebraMap E (𝔸f E)).injective
  simp [conjTranspose_map _ fun a ↦ (star_algebraMap_finAdele a).symm, ← gram_inv_of_gram_eq hx,
    hε_star]

end

variable {E : Type} [Field.{0} E] [Ψ : CMBase E] {n : Type} [Fintype.{0} n] [DecidableEq n]
  {x : GL n (𝔸f E)} {ℓ : Matrix n n ℂ} {y : GL n E} {β : Matrix n n E} {x' : GL n (𝔸f E)}
  {ℓ' : Matrix n n ℂ} {β' : Matrix n n E} {𝔑 : 𝓞 E} [Nonempty n] {c : ℚ} {ι : Type*} [Fintype ι]

omit [Nonempty n] in
/-- A point `g` of the finite adelic unitary group `Gf E n` (so `gᴴ g = 1`) is a signed frame for
the identity form, with `ℓ = 1` at the base place. -/
lemma isSignedFrameFor_one (g : Gf E n) : IsSignedFrameFor g.val 1 1 :=
  ⟨⟨1, by simpa [U] using g.property⟩, by simp [PosDef.one]⟩

/-- If `x` is a similitude whose inverse has integral entries (`x ∈ GUPlus E n`) and `x` is a frame
for the scalar form `c • 1`, then the rational number `c` is an integer. -/
lemma IsFrameFor.exists_intCast_eq (hx : x ∈ GUPlus E n) (h : IsFrameFor ((c : E) • 1) x) :
    ∃ z : ℤ, z = c := by
  obtain ⟨ε, hframe⟩ := h
  obtain ⟨-, h_inv_int⟩ : x ∈ GU E n ∧ ∀ i j : n, x⁻¹ i j ∈ Ô E := hx
  -- `c • 1 = ε • x⁻¹ᴴ * x⁻¹` has integral diagonal entries, because `x⁻¹` and `ε` are integral.
  have h_diag_mem (i : n) : ((c : E) • (1 : Matrix n n E)).map (algebraMap E (𝔸f E)) i i ∈ Ô E := by
    rw [← gram_inv_of_gram_eq hframe]
    refine sum_mem ?_
    -- `coe_units_inv` is left out: it would turn `x⁻¹` into the matrix inverse, unlike `h_inv_int`.
    simp [mul_mem, adeleMap_mem_Ô, star_mem_Ô (h_inv_int _ _), h_inv_int, -coe_units_inv]
  -- A rational number that is integral at every place of `E` is an integer.
  simpa [isIntegral_ratCast_iff_port, IsIntegrallyClosed.isIntegral_iff] using h_diag_mem
    (Classical.arbitrary n)

/-! ### Uniqueness of the form, and automorphisms -/

omit [Nonempty n] in
/-- If every complex eigenvalue `r` of `y` at the infinite place `v` has `r * star r = 1`, then the
image of the trace of `y - 1` under `Φ v` has modulus at most `2 * card n`. -/
lemma norm_trace_sub_one_le_of_mul_star_eq_one (v : InfinitePlace E)
    (h_root : ∀ r ∈ (y.val.charpoly.map (Φ v)).roots, r * star r = 1) :
    ‖Φ v (y.val - 1).trace‖ ≤ 2 * card n := by
  have h_unit (r : ℂ) (hr : r ∈ (y.val.charpoly.map (Φ v)).roots) : ‖r‖ ≤ 1 := by
    simpa [← sq] using (congrArg norm (h_root r hr)).le
  have h_sum : Φ v (y.val - 1).trace = (y.val.charpoly.map (Φ v)).roots.sum - card n := by
    simp [map_trace, trace_eq_sum_roots_charpoly, charpoly_map]
  grw [h_sum, norm_sub_le, norm_multiset_sum_le, sum_map_le_sum_map _ 1 h_unit]
  simp [IsAlgClosed.card_roots_eq_natDegree, two_mul]

/-! ### Neat levels and freeness -/

end New.Variety

end NeatLevel

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.ChangingSigns
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHermitianInvolutionSignMatrix _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Fock.posProj_mul_self _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.aeval_radical_charpoly _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Types of frames with a similitude, and the permutation of orbits that changes signs

Let E be a CM field with CM type Φ and y ∈ GL_n(E). If the characteristic polynomial of y is
separable, its roots under an embedding into ℂ are numbered by `New.Variety.numberedRoots`.
`New.Variety.MarkedTriple` K Z is the set of triples (xK, y, μ), x ∈ GL_n(𝔸_f), y ∈ GL_n(E) and
μ ∈ Z; z ∈ GL_n(E) acts on it by (xK, y, μ) ↦ (zxK, zyz⁻¹, μ).

* `New.Variety.IsEllipticSimilitude`: y has irreducible characteristic polynomial and is a
  similitude of a form β with multiplier ν, all of whose eigenvalues r satisfy r r̄ = ν.
* `New.Variety.HasSignType`: y is an elliptic similitude of a form β whose Gram matrix in the finite
  frame x satisfies a given condition, with signs ε on the eigenvectors of y at each infinite place.
* `New.Variety.exists_hasSignType_mul_iff`: for signs η of product 1, moving the frame by a suitable
  finite adelic matrix U changes the signs by η, and these moves permute the orbits of marked
  triples.

Notions from other files:
* `Φ w`: the embedding of E into ℂ that the CM type chooses at the infinite place w.
* `𝔸f E`: the ring of finite adeles of E.

## Relation to the literature

Known; see `Lib.Adelic.TraceFormula.TraceComparison` for sources.
-/

open _root_.Equiv _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.ComplexOrder _root_.Algebra _root_.NumberField.InfinitePlace _root_.MulAction _root_.AdjoinRoot _root_.GRHReadable.Finset _root_.Finset _root_.Equiv.Finset _root_.RingHom _root_.Algebra.RingHom _root_.Lagrange _root_.IsAlgClosed _root_.GRHReadable.Function _root_.Function

namespace New.Variety

variable {E n Z : Type} [Field E] [Fintype n] [DecidableEq n] {y : GL n E}

/-- For y in GL_n(E) with separable characteristic polynomial P and an embedding t of E into ℂ,
the numbering `New.Variety.numberedRoots` lists the complex roots of t(P), each once. -/
lemma roots_eq_map_numberedRoots (h_sep : y.val.charpoly.Separable) (t : E →+* ℂ) :
    (y.val.charpoly.map t).roots = (univ : Finset n).val.map (numberedRoots t y.val.charpoly) := by
  -- A separable polynomial of degree `card n` has `card n` distinct complex roots, so they can be
  -- numbered by `n`, and `roots_map_eq_map_numberedRoots` applies.
  obtain ⟨r, hr⟩ : ∃ r : n ↪ ℂ,
      univ.map r = ⟨(y.val.charpoly.map t).roots, nodup_roots h_sep.map⟩ :=
    Embedding.exists_of_card_eq_finset (by simp [card_roots_eq_natDegree])
  exact roots_map_eq_map_numberedRoots ⟨r, (congrArg Finset.val hr).symm⟩

/-- If the characteristic polynomial of y is separable, then each numbered root of its image under t
is a root of the characteristic polynomial of the image of y under t. -/
lemma isRoot_numberedRoots (h_sep : y.val.charpoly.Separable) (t : E →+* ℂ) (i : n) :
    (y.map t).val.charpoly.IsRoot (numberedRoots t y.val.charpoly i) :=
  isRoot_of_mem_roots (by simp [roots_eq_map_numberedRoots h_sep, charpoly_map])

variable [CMType E]

lemma eval_interpolate_univ_node (r : n ↪ ℂ) (f : n → ℂ) (i : n) :
    (interpolate univ r f).eval (r i) = f i :=
  eval_interpolate_at_node _ r.injective.injOn (mem_univ i)

/-- The element y is an elliptic similitude of β with multiplier ν: its characteristic polynomial is
irreducible, ν ≠ 0, yᴴβy = νβ, and under each embedding of the CM type every complex root r of the
characteristic polynomial satisfies r r̄ = ν. -/
structure IsEllipticSimilitude (ν : ℚ) (y : GL n E) (β : Matrix n n E) : Prop where
  /-- The characteristic polynomial of y is irreducible. -/
  irreducible_charpoly : Irreducible y.val.charpoly
  /-- The multiplier is not zero. -/
  ne_zero : ν ≠ 0
  /-- The element y multiplies the form β by ν. -/
  conjTranspose_mul_mul : y.valᴴ * β * y.val = (ν : E) • β
  /-- Under each embedding of the CM type, every complex root r satisfies r r̄ = ν. -/
  root_mul_star_Φ (w : InfinitePlace E) (r : ℂ) (hr : r ∈ (y.val.charpoly.map (Φ w)).roots) :
    r * star r = ν

/-- The pair (y, x) has type ε for the multiplier ν and the condition F if there is a matrix β over
E such that (a) y is an elliptic similitude of β with multiplier ν
(`New.Variety.IsEllipticSimilitude`); (b) F holds for the Gram matrix xᴴβx over the finite adeles;
(c) at each infinite place w, βp_w(y) is positive definite, p_w the polynomial interpolating the
signs ε_w at the roots numbered by `New.Variety.numberedRoots`. -/
def HasSignType (ε : InfinitePlace E → n → ℤˣ) (ν : ℚ) (y : GL n E) (F : Set (Matrix n n (𝔸f E)))
    (x : GL n (𝔸f E)) : Prop :=
  ∃ β : Matrix n n E,
    IsEllipticSimilitude ν y β ∧
    x.valᴴ * β.map (↑) * x.val ∈ F ∧
    ∀ w : InfinitePlace E,
      (β.map (Φ w) * (interpolate univ (numberedRoots (Φ w) y.val.charpoly)
        fun i : n ↦ (ε w i : ℂ)).aeval (y.val.map (Φ w))).PosDef

/-- Let `y` be an elliptic similitude of `β` with multiplier `ν`: its characteristic polynomial is
irreducible, `ν ≠ 0`, `yᴴβy = νβ`, and under each embedding of the CM type every root `r` satisfies
`r r̄ = ν`. Let `w` be an infinite place and `σ` a permutation of the index set. Write `g` and `B`
for the images of `y` and `β` under the embedding of the CM type at `w`. Write `x_i` for the root
numbered `σ(i)` by `New.Variety.numberedRoots`. There are an invertible `k` and numbers `d_i` with
three properties. (a) `kᴴBk = diag(d)`. (b) For every polynomial `q`, `B·q(g)` is positive definite
iff all `d_i q(x_i) > 0`. (c) For signs `t` with all `d_i t_i > 0`, some invertible `k` has
`kᴴBk = diag(t)` and `k⁻¹gk = diag(x)`. -/
lemma exists_eigenbasis_diag_form {ν : ℚ} {β : Matrix n n E} (h : IsEllipticSimilitude ν y β)
    (w : InfinitePlace E) (σ : Perm n) :
    let x (i : n) := numberedRoots (Φ w) y.val.charpoly (σ i)
    let g := y.val.map (Φ w)
    let B := β.map (Φ w)
    ∃ (k : GL n ℂ) (d : n → ℂ),
      k.valᴴ * B * k = diagonal d ∧
      (∀ q : ℂ[X], (B * aeval g q).PosDef ↔ ∀ i : n, 0 < d i * q.eval (x i)) ∧
      ∀ t : n → ℤˣ, (∀ i : n, 0 < d i * t i) → ∃ k : GL n ℂ,
        k.valᴴ * B * k = signMatrix t ∧ k⁻¹.val * g * k = diagonal x := by
  intro x g B
  obtain ⟨k, hk⟩ : ∃ k : GL n ℂ, k.val * diagonal x = g * k :=
    isConj_diagonal_of_isRoot_charpoly (x := σ.toEmbedding.trans _) fun i ↦
      isRoot_numberedRoots h.irreducible_charpoly.separable _ (σ i)
  have hx (i : n) : x i * star (x i) = ν := h.root_mul_star_Φ w (x i)
    (by simp [x, roots_eq_map_numberedRoots h.irreducible_charpoly.separable])
  have hx_inj : x.Injective := (numberedRoots (Φ w) y.val.charpoly).injective.comp σ.injective
  -- In the eigenbasis `k` the similitude relation reads `x̄ i * G i j * x j = ν * G i j` for the
  -- Gram matrix `G`. As `x̄ i * x i = ν` and the roots are distinct, `G` is diagonal.
  let G : Matrix n n ℂ := k.valᴴ * B * k
  have h_gram : (diagonal x)ᴴ * G * diagonal x = (ν : ℂ) • G := by
    have h_map : gᴴ * B * g = (ν : ℂ) • B := by
      simp [g, B, ← map_conjTranspose_mul_mul, h.conjTranspose_mul_mul, map_smul']
    rw [← gram_mul, hk, gram_mul, h_map, Matrix.mul_smul, Matrix.smul_mul]
  have h_offDiag (i j : n) (hij : i ≠ j) : G i j = 0 := by
    have h_entry : star (x i) * G i j * x j = ν * G i j := by
      simpa [diagonal_conjTranspose] using congrFun₂ h_gram i j
    have h_zero : ν * (x j - x i) * G i j = 0 := by
      linear_combination x i * h_entry - G i j * x j * hx i
    simpa [h.ne_zero, sub_eq_zero, hx_inj.ne hij.symm] using h_zero
  obtain ⟨d, hd⟩ : ∃ d : n → ℂ, k.valᴴ * B * k = diagonal d :=
    ⟨G.diag, (IsDiag.diagonal_diag h_offDiag).symm⟩
  refine ⟨k, d, hd, fun q ↦ ?_, fun t ht ↦ ?_⟩
  · -- conjugating by `k` turns `B q(g)` into `diagonal d * q(diagonal x)`
    have h_conjugate : k.valᴴ * (B * aeval g q) * k = diagonal fun i ↦ d i * q.eval (x i) := by
      rw [← mul_assoc, mul_assoc, ← aeval_semiconj hk q, ← mul_assoc, hd]
      have h_diagonal : aeval (diagonal x) q = diagonal (aeval x q) :=
        aeval_algHom_apply (diagonalAlgHom ℂ) x q
      simp [h_diagonal]
    rw [← k.isUnit.posDef_star_left_conjugate_iff, star_eq_conjTranspose, h_conjugate,
      posDef_diagonal_iff]
  · -- rescale the eigenvectors by `t / c`, where `d t = c̄ c`
    have h_sq (i : n) : ∃ c : ℂ, d i * t i = star c * c :=
      CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (ht i).le
    choose c hc using h_sq
    have hc_ne (i : n) : c i ≠ 0 := fun h_zero ↦ by simpa [hc, h_zero] using ht i
    let s : GL n ℂ := diagGL fun i ↦ .mk0 (t i / c i) (by simp [hc_ne])
    refine ⟨k * s, gram_mul_of_gram_eq hd ?_, ?_⟩
    · -- entrywise `t / c̄ * (d * t / c) = t / c̄ * (c̄ * c / c) = t`
      simp [s, signMatrix, ← mul_div_assoc, hc, mul_assoc]
      intro i
      field [hc_ne]
    · simp [s, ← mul_assoc g, ← hk, ← map_inv, mul_assoc]
      intro i
      field [hc_ne]

/-- Let y be an elliptic similitude of β with multiplier ν and let c be a polynomial with
y c(y) = ν. Then c(y) is the adjoint of y for β, that is, β c(y) = yᴴ β. -/
lemma mul_aeval_eq_conjTranspose_mul {ν : ℚ} {β : Matrix n n E}
    (h : IsEllipticSimilitude ν y β) {c : E[X]}
    (h_mul : y.val * aeval y.val c = (ν : E) • (1 : Matrix n n E)) :
    β * aeval y.val c = y.valᴴ * β := by
  refine smul_right_injective (Matrix n n E) (Rat.cast_ne_zero.2 h.ne_zero : (ν : E) ≠ 0) ?_
  calc (ν : E) • (β * aeval y.val c) = y.valᴴ * β * (y.val * aeval y.val c) := by
        rw [← smul_mul, ← h.conjTranspose_mul_mul, mul_assoc]
    _ = (ν : E) • (y.valᴴ * β) := by simp [h_mul]

/-- Let y be an elliptic similitude of β with multiplier ν, w an infinite place, and r_i the
numbered roots of its characteristic polynomial at w. If η_i δ(r_i) > 0 for a polynomial δ and
signs η_i, then β has signs ε at w iff β δ(y) has signs εη there. That is, at w the matrix β p(y)
is positive definite iff β δ(y) q(y) is, where p interpolates ε and q interpolates εη at the
roots. -/
lemma posDef_mul_interpolate_iff {ν : ℚ} {β : Matrix n n E} (h : IsEllipticSimilitude ν y β)
    (w : InfinitePlace E) {δ : E[X]} {η : n → ℤˣ}
    (h_sign : ∀ i : n,
      0 < (η i : ℂ) * (δ.map (Φ w)).eval (numberedRoots (Φ w) y.val.charpoly i))
    (ε : n → ℤˣ) :
    let r : n ↪ ℂ := numberedRoots (Φ w) y.val.charpoly
    let g : Matrix n n ℂ := y.val.map (Φ w)
    (β.map (Φ w) * (interpolate univ r fun i : n ↦ (ε i : ℂ)).aeval g).PosDef ↔
      ((β * aeval y.val δ).map (Φ w) *
        (interpolate univ r fun i : n ↦ ((ε * η) i : ℂ)).aeval g).PosDef := by
  intro r g
  -- for a suitable `d`, positivity of `β q(y)` is positivity of all `d i * q (r i)`
  obtain ⟨k, d, -, h_diag, -⟩ := exists_eigenbasis_diag_form h w 1
  have h_scalar (i : n) : 0 < d i * (ε i : ℂ) ↔
      0 < d i * ((δ.map (Φ w)).eval (r i) * ((ε i : ℂ) * (η i : ℂ))) := by
    rw [← mul_pos_iff_of_pos_right (h_sign i)]
    simp only [r, mul_assoc, mul_comm, mul_left_comm]
  rw [Matrix.map_mul, map_aeval_matrix, mul_assoc, ← map_mul, h_diag, h_diag]
  simpa [r, -interpolate_apply, eval_interpolate_univ_node] using forall_congr' h_scalar

/-- Let y be an elliptic similitude of a form with multiplier ν
(`New.Variety.IsEllipticSimilitude`). Then every complex root r of the characteristic polynomial
satisfies r r̄ = ν, under every embedding of E into ℂ. -/
lemma IsEllipticSimilitude.root_mul_star {ν : ℚ} {β : Matrix n n E}
    (h : IsEllipticSimilitude ν y β) (σ : E →+* ℂ) (r : ℂ)
    (hr : r ∈ (y.val.charpoly.map σ).roots) : r * star r = ν := by
  rcases Φ_mk_eq_or_star_eq σ with hσ | hσ
  · exact h.root_mul_star_Φ (.mk σ) r (by rwa [hσ])
  · rw [← hσ, roots_map_conjugate, Multiset.mem_map] at hr
    obtain ⟨s, hs, rfl⟩ := hr
    rw [star_star, mul_comm, h.root_mul_star_Φ (.mk σ) s hs]

/-- Let δ be a polynomial with δ(y) invertible. Then y is an elliptic similitude of β δ(y) with
multiplier ν if and only if it is one of β, because δ(y) commutes with y. -/
lemma isEllipticSimilitude_mul_aeval_iff {ν : ℚ} {β : Matrix n n E} {δ : E[X]}
    (h_unit : IsUnit (aeval y.val δ)) :
    IsEllipticSimilitude ν y (β * aeval y.val δ) ↔ IsEllipticSimilitude ν y β := by
  have h_sim : y.valᴴ * β * y.val = (ν : E) • β ↔
      y.valᴴ * (β * aeval y.val δ) * y.val = (ν : E) • (β * aeval y.val δ) := by
    rw [← h_unit.mul_left_inj]
    simp [aeval_semiconj, mul_assoc]
  exact ⟨fun h ↦ { h with conjTranspose_mul_mul := h_sim.2 h.conjTranspose_mul_mul },
    fun h ↦ { h with conjTranspose_mul_mul := h_sim.1 h.conjTranspose_mul_mul }⟩

/-- Let P, the characteristic polynomial of y, be irreducible. For each infinite place w let Φ w be
the embedding of the CM type at w and r_w the numbering of the complex roots of P under Φ w. Then
the embeddings of E[X]/(P) that extend Φ w and send the root to r_w i give different infinite
places for different pairs (w, i). -/
lemma eq_of_mk_lift_numberedRoots_eq [Fact (Irreducible y.val.charpoly)]
    (h_root : ∀ (w : InfinitePlace E) (i : n),
      y.val.charpoly.eval₂ (Φ w) (numberedRoots (Φ w) y.val.charpoly i) = 0)
    (w w' : InfinitePlace E) (i i' : n) (h_eq :
      InfinitePlace.mk (lift (Φ w') (numberedRoots (Φ w') y.val.charpoly i') (h_root w' i')) =
        InfinitePlace.mk (lift (Φ w) (numberedRoots (Φ w) y.val.charpoly i) (h_root w i))) :
    (w', i') = (w, i) := by
  let r (w : InfinitePlace E) : n ↪ ℂ := numberedRoots (Φ w) y.val.charpoly
  obtain ⟨h_emb, h_root_eq⟩ | ⟨h_emb, -⟩ : Φ w' = Φ w ∧ r w' i' = r w i ∨
      ComplexEmbedding.conjugate (Φ w') = Φ w ∧ starRingEnd ℂ (r w' i') = r w i := by
    simpa [r, InfinitePlace.mk_eq_iff, AdjoinRoot.ringHom_ext_iff] using h_eq
  · -- `Φ w` determines `w`, and the numbering of the roots is injective
    obtain rfl : w' = w := by rw [← mk_Φ w', h_emb, mk_Φ]
    rw [(r w').injective h_root_eq]
  · -- here too `w' = w`, so `Φ w` would be a real embedding of a CM field
    obtain rfl : w' = w := by rw [← mk_Φ w', ← mk_conjugate_eq, h_emb, mk_Φ]
    exact absurd h_emb (IsTotallyComplex.complexEmbedding_not_isReal (Φ w'))

/-- If the characteristic polynomial of y divides the difference of ḡ(c) g and δ, then
ḡ(c(y)) g(y) = δ(y) over the finite adeles, by the Cayley–Hamilton theorem. Here ḡ has the
conjugate coefficients of g. -/
lemma aeval_conj_comp_mul_aeval_eq {c δ : E[X]} {g : (𝔸f E)[X]}
    (hg : y.val.charpoly.map (algebraMap E (𝔸f E)) ∣
      (g.map (starRingEnd (𝔸f E))).comp (c.map (algebraMap E (𝔸f E))) * g -
        δ.map (algebraMap E (𝔸f E))) :
    aeval (y.val.map (algebraMap E (𝔸f E)))
        ((g.map (starRingEnd (𝔸f E))).comp (c.map (algebraMap E (𝔸f E)))) *
        aeval (y.val.map (algebraMap E (𝔸f E))) g =
      (aeval y.val δ).map (algebraMap E (𝔸f E)) := by
  rw [map_aeval_matrix, ← sub_eq_zero, ← map_mul, ← map_sub]
  exact aeval_eq_zero_of_dvd_aeval_eq_zero (by rwa [charpoly_map]) (aeval_self_charpoly _)

/-- Let y be an elliptic similitude of β with multiplier ν and let P be its characteristic
polynomial. Let c, δ over E and g over the finite adeles be polynomials with X c = ν and
ḡ(c) g = δ modulo P. Then the Gram matrix of β in the frame g(y) is β δ(y). -/
lemma gram_aeval_eq_map_mul_aeval {ν : ℚ} {β : Matrix n n E}
    (h : IsEllipticSimilitude ν y β) {c δ : E[X]} {g : (𝔸f E)[X]}
    (hc : y.val.charpoly ∣ X * c - C (ν : E))
    (hg : y.val.charpoly.map (algebraMap E (𝔸f E)) ∣
      (g.map (starRingEnd (𝔸f E))).comp (c.map (algebraMap E (𝔸f E))) * g -
        δ.map (algebraMap E (𝔸f E))) :
    (aeval (y.val.map (algebraMap E (𝔸f E))) g)ᴴ * β.map (algebraMap E (𝔸f E)) *
        aeval (y.val.map (algebraMap E (𝔸f E))) g =
      (β * aeval y.val δ).map (algebraMap E (𝔸f E)) := by
  let j : E →+* 𝔸f E := algebraMap E (𝔸f E)
  let Y : Matrix n n (𝔸f E) := y.val.map j
  -- by Cayley–Hamilton the congruences become equations at `y`
  have h_mul : y.val * aeval y.val c = (ν : E) • (1 : Matrix n n E) := by
    simpa [sub_eq_zero, algebraMap_eq_smul_one] using
      aeval_eq_zero_of_dvd_aeval_eq_zero hc y.val.aeval_self_charpoly
  -- `c(y)` is the adjoint of `y`, hence `ḡ(c(y))` is that of `g(y)`
  have h_adj : β.map j * aeval Y (c.map j) = Yᴴ * β.map j := by
    rw [← map_aeval_matrix, ← Matrix.map_mul, mul_aeval_eq_conjTranspose_mul h h_mul,
      Matrix.map_mul, conjTranspose_map j fun a : E ↦ by simp [j]]
  calc (aeval Y g)ᴴ * β.map j * aeval Y g
      = β.map j * (aeval Y ((g.map (starRingEnd (𝔸f E))).comp (c.map j)) * aeval Y g) := by
        rw [← star_eq_conjTranspose, star_aeval, star_eq_conjTranspose, ← aeval_semiconj h_adj,
          aeval_comp, mul_assoc]
    _ = (β * aeval y.val δ).map j := by rw [aeval_conj_comp_mul_aeval_eq hg, Matrix.map_mul]

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GreenbergWiles.SelmerLevels
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-! ### Selmer cocycles, `N`-units and split places -/

namespace IsLargeLevel

variable {N} in
lemma mem_sUnits_iff {x : DiscreteUnits Ω} :
    x ∈ sUnits N ↔ ∀ B : ClosurePlace, B N = 1 → B (x.toMul : Ω) = 1 :=
  Iff.rfl

/-! ### `N`-units of `K` and split primes -/

end IsLargeLevel

end New

/-!
## Places above N and infinity and the equivariant unit theorem

For an open normal subgroup `Q` of `G`, `New.IsLargeLevel.fixedSUnits N Q` is the group of `N`-units
of `Ω` fixed by `Q`, written additively, with its action of `G ⧸ Q`. The unit theorem is stated for
its product with `ℤ`: this summand shifts all the logarithms at infinity at once and makes up for
the `- 1` in Dirichlet's rank.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Cohomology.ProperBaseChange.Theorem
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instLinearOrderIdealOFlat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.actAmax _root_.GRHReadable.New.Period.actBPlus _root_.GRHReadable.New.Period.actBdR _root_.GRHReadable.New.Period.actBdRPlus _root_.GRHReadable.New.Period.actBmax _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.flat_padicInt_of_algebra_padic _root_.GRHReadable.New.Period.instAlgebraBdROfBdRPlus _root_.GRHReadable.New.Period.instAlgebraBmaxBdR _root_.GRHReadable.New.Period.instAlgebraBmaxOfBPlus _root_.GRHReadable.New.Period.instAlgebraPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instAlgebraPadicBPlus _root_.GRHReadable.New.Period.instAwayBPlusCastAinfMuBmax _root_.GRHReadable.New.Period.instCharZeroAmax _root_.GRHReadable.New.Period.instCharZeroBdR _root_.GRHReadable.New.Period.instCoeSortGroupOverGpType _root_.GRHReadable.New.Period.instFaithfulSMulAinfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBdRPlusOfBPlus _root_.GRHReadable.New.Period.instFaithfulSMulBmaxBdR _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instIsDiscreteValuationRingBdRPlus _root_.GRHReadable.New.Period.instIsDomainAmax _root_.GRHReadable.New.Period.instIsDomainBPlus _root_.GRHReadable.New.Period.instIsDomainBdRPlus _root_.GRHReadable.New.Period.instIsDomainBmax _root_.GRHReadable.New.Period.instIsScalarTowerBmaxBdR _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHReadable.New.Period.instIsScalarTowerPadicIntPadicBPlus _root_.GRHReadable.New.Period.instIsTorsionFreeBmaxTensorProductPadicInt _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfAmax _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAinfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHReadable.New.Period.instSMulDistribClassFrobGalBmaxOfBPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBdR _root_.GRHReadable.New.Period.instSMulDistribClassGpBdRPlus _root_.GRHReadable.New.Period.instSMulDistribClassGpBmaxBdR _root_.GRHReadable.New.Period.isLocalizationAway_p_bPlus _root_.GRHReadable.New.QZChar.instFactIsOpenKerMultiplicativeQZToHom _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Selmer.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoeffRing.norm_le_one _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.iterate_frobEnd_teichmuller _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.BPlus.isUnit_p _root_.GRHReadable.New.Period.BPlus.iterate_frobEnd_algebraMap _root_.GRHReadable.New.Period.BdR.smul_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.BdRPlus.isUnit_iff _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.p_mul_X _root_.GRHReadable.New.Period.thetaAmax_algebraMap _root_.GRHReadable.New.Period.thetaBPlus_ainf _root_.GRHReadable.New.Period.thetaBPlus_algebraMap_Amax _root_.GRHReadable.New.Period.thetaBdR_ainf _root_.GRHReadable.New.Period.thetaBdR_algebraMap_BPlus _root_.GRHReadable.New.Period.thetaBdR_algebraMap_padicAlgCl _root_.GRHReadable.New.Period.thetaBdR_smul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.HodgeH.map_zero _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.Variety.conjugate_ne_self _root_.GRHReadable.New.Variety.detCochain _root_.GRHReadable.New.Variety.pi_comp_detCocycle _root_.GRHReadable.New.Variety.tensorPush_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- Let `W` be a functor on rings that is proper over `R` through `s` (`hs`: closed diagonal and a
valuative criterion), `ℓ` a prime invertible in `R` (`hℓ`), and `A` an absolutely integrally closed
local domain (every monic polynomial of positive degree has a root) that is a valuation ring
(`PreValuationRing A`), with a ring map `a : R ⟶ A`. The residue map `A → κ` onto the residue field
of `A` induces a map `W_κ → W_A` of base changes (`baseChangeTransition`), and pull-back along it is
injective on `Hⁿ(–, ℤ/ℓ)`, the cohomology of functors on rings computed on test rings with locally
constant coefficients `ℤ/ℓ`: a class on `W_A` is determined by its restriction to the closed
fibre. -/
lemma IsProperOver.injective_map_residue {ℓ n : ℕ} {W : CommRingCat ⥤ Type 1} [ThePrime ℓ]
    {R : CommRingCat} {s : W ⟶ reprBy R} (hs : IsProperOver s) (hℓ : IsUnit (ℓ : R)) {A : Type}
    [CommRing A] [IsAbsIntegrallyClosedLocal A] [PreValuationRing A] {a : R ⟶ of A} :
    Function.Injective
      (TestCohomology.map ⟨ZMod ℓ⟩ (baseChangeTransition s (ofHom (residue A)) (a := a) rfl)
        n) := by
  -- By proper base change, restriction to the closed fibre `X₀` of `W_A` (the points that kill the
  -- maximal ideal) is injective, and the inclusion of `X₀` factors through `res : W_κ ⟶ W_A`.
  let pr : baseChangeOf s a ⟶ reprBy (of A) := fibreProd.snd s (reprMap a)
  let X₀ : Subfunctor (baseChangeOf s a) := zeroPoints pr (maximalIdeal A)
  let res : baseChangeOf s (a ≫ ofHom (residue A)) ⟶ baseChangeOf s a :=
    baseChangeTransition s (ofHom (residue A)) rfl
  have h_proper : IsProperOver pr := hs.baseChange a
  have hℓ_unit : IsUnit (ℓ : A) := by simpa using hℓ.map a.hom
  have h_equiv : IsTestCohomEquiv ⟨ZMod ℓ⟩ X₀.ι := h_proper.proper_base_change hℓ_unit
  have h_inj : Function.Injective (map ⟨ZMod ℓ⟩ X₀.ι n) := (h_equiv n).injective
  -- The ring map `A → B` of a point of `X₀` kills the maximal ideal, so it factors through `κ`.
  let fromResidue {B : CommRingCat} (y : X₀.toFunctor.obj B) : of (ResidueField A) ⟶ B :=
    ofHom (Ideal.Quotient.lift (maximalIdeal A) (baseRingMap pr y.val).hom y.property)
  -- `w` keeps the point of `W` and replaces the ring map `A → B` by `fromResidue y`.
  let w : X₀.toFunctor ⟶ baseChangeOf s (a ≫ ofHom (residue A)) :=
    { app B := ↾fun y ↦
        ⟨((fibreProd.fst s (reprMap a)).app B y.val, ⟨fromResidue y⟩), y.val.property⟩
      naturality B B' f := by
        -- Both sides have the same point of `W`, and their ring maps agree on each residue class.
        ext y
        exact baseChangeOf.ext rfl (residue_surjective.forall.mpr fun _ ↦ rfl) }
  have h_fac : w ≫ res = X₀.ι := rfl
  intro x y (hxy : map ⟨ZMod ℓ⟩ res n x = map ⟨ZMod ℓ⟩ res n y)
  apply h_inj
  calc map ⟨ZMod ℓ⟩ X₀.ι n x
      = map ⟨ZMod ℓ⟩ w n (map ⟨ZMod ℓ⟩ res n x) := by rw [← h_fac, map_comp]
    _ = map ⟨ZMod ℓ⟩ w n (map ⟨ZMod ℓ⟩ res n y) := by rw [hxy]
    _ = map ⟨ZMod ℓ⟩ X₀.ι n y := by rw [← h_fac, map_comp]

variable {ℓ n : ℕ} {W : CommRingCat ⥤ Type 1} [ThePrime ℓ] {R S T : CommRingCat} {s : W ⟶ reprBy R}

/-- Let `W` be proper over `R`, `ℓ` a prime invertible in `R`, `T` a test ring with a ring map
`a : R ⟶ T`, and `x` a class on `W_T` that restricts to zero on the base change to the residue
field at a prime `P` of `T`. Then for some `b ∉ P` the class `x` vanishes on the points of `W_T`
at which `b` becomes a unit. -/
lemma exists_notMem_map_unitPoints_ι_eq_zero_of_map_residue_eq_zero (hs : IsProperOver s)
    (hℓ : IsUnit (ℓ : R)) {T : TestRing} {a : R ⟶ of T.obj}
    {x : H (freeAb.obj (testIncl ⋙ baseChangeOf s a)) (locConstCoeff ⟨ZMod ℓ⟩) n}
    (P : PrimeSpectrum T.obj)
    (hP : map ⟨ZMod ℓ⟩
      (baseChangeTransition s (ofHom (algebraMap T.obj P.asIdeal.ResidueField)) (a := a) rfl) n
      x = 0) :
    ∃ b ∉ P.asIdeal, map ⟨ZMod ℓ⟩ (unitPoints (fibreProd.snd s (reprMap a)) {b}).ι n x = 0 := by
  -- The class vanishes over the local ring at `P` by `injective_map_residue`, so on `U M` for the
  -- complement `M` of `P`; by continuity it vanishes on `U t` for a finite `t ⊆ M`; take
  -- `b = ∏ t`.
  let U : Set T.obj → Subfunctor (baseChangeOf s a) := unitPoints (fibreProd.snd s (reprMap a))
  let M : Submonoid T.obj := P.asIdeal.primeCompl
  obtain ⟨h_aic_local, h_valuation, -⟩ := T.property.exists_valuationSubring_atPrime P.asIdeal
  let loc : baseChangeOf s (a ≫ ofHom (algebraMap T.obj (Localization M))) ⟶ baseChangeOf s a :=
    baseChangeTransition s (ofHom (algebraMap T.obj (Localization M))) rfl
  -- the residue field of the local ring at `P` is that of `P`
  have h_loc : map ⟨ZMod ℓ⟩ loc n x = 0 := hs.injective_map_residue hℓ (by simpa [← map_comp])
  -- `loc` is the pull-back of the localisation map, whose image holds the points inverting `M`.
  obtain ⟨w, h_fac⟩ : ∃ w, w ≫ loc = (U M).ι := by
    let pr : baseChangeOf s a ⟶ reprBy (of T.obj) := fibreProd.snd s (reprMap a)
    have h_pb : IsPullback (fibreProd.snd ..) loc (reprMap (ofHom (algebraMap ..))) pr :=
      isPullback_fibreProd.of_bot rfl isPullback_fibreProd
    let toImage := fromPreimage _ pr ≫ homOfLe (unitPoints_le_range_reprMap (Localization M) M)
    exact ⟨_, h_pb.lift_snd _ (U M).ι
      ((Category.assoc ..).trans
        (toImage ≫= IsIso.inv_hom_id_assoc (toRange (uliftCoyoneda.map _)) (ι _)))⟩
  have h_rep (I : Set T.obj) : IsRelAffine (U I).ι :=
    isRelAffine_ι_of_forall_map_mem_iff fun y ↦
      ⟨∅, baseRingMap (fibreProd.snd s (reprMap a)) y '' I, by simp [U, unitPoints]⟩
  have h_anti_U : Antitone U := fun _I _I' h_le _C _y hy c hc ↦ hy c (h_le hc)
  -- `U M` is the intersection of the `U t`, so its cohomology is the filtered colimit of theirs
  have h_cont := ((hs.baseChange a).isCohomContinuous
    (Λ := ⟨ZMod ℓ⟩)).isFilteredColimit_antitoneFamily h_anti_U h_rep
    (D := (monotone_image.comp (@Finset.coeEmb M).monotone).functor)
    (m := ⟨M, .mk fun _ ↦ ⟨⟨image_val_subset⟩⟩⟩) (fun hy c hc ↦ hy {⟨c, hc⟩} c (by simp)) (n := n)
  have h_M : map ⟨ZMod ℓ⟩ (U M).ι n x = 0 := map_eq_zero_of_factors h_fac h_loc
  obtain ⟨t, _, ht⟩ := h_cont.1 ∅ (map _ (ι _) n x) ((map_comp ..).symm.trans h_M)
  have h_fin : map ⟨ZMod ℓ⟩ (U (Subtype.val '' (t : Set M))).ι n x = 0 :=
    ((map_comp _ (ι _) x).trans ht :)
  have h_dvd_prod : ∀ d ∈ Subtype.val '' (t : Set M), d ∣ ∏ c ∈ t, (c : T.obj) :=
    forall_mem_image.mpr fun _ ↦ t.dvd_prod_of_mem _
  exact ⟨∏ c ∈ t, (c : T.obj), M.prod_mem fun c _ ↦ c.property,
    map_unitPoints_ι_eq_zero_of_forall_dvd h_dvd_prod h_fin⟩

end FieldExtension

/-! ## Powers of the projective line; proper base change for coefficients on a zero locus -/

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Weil.Unramified.SplitHecke
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hecke operators and Hecke polynomials at split places; spherical eigenvectors

Let `w` be a split finite place (`star w ≠ w`) with residue field of order `q`. Through
`New.ofSplitPlace`, the spherical Hecke operators of `GL_n(E_w)` act on representations of the
finite adelic unitary group `New.Gf`. A vector is spherical at `w` when it lies in
`New.sphericalAt`, that is, when it is fixed by the integral elements `New.maxCompactAt` supported
at `w` and `w̄`.

## Main definitions and results

* `New.heckeSplit`: the operator `T_{w,j}` of the double coset `New.basicDoubleCoset` of
  `diag (ϖ 1_j, 1)`.
* `New.heckeSplit_star`: on vectors spherical at `w`, `T_{w̄,j}` is the action at `w` of the inverse
  double coset. Hence `New.heckeSplit_dual` (`ϖ T_{w̄,i} = T_{w,n-i}` on such vectors) and
  `New.heckeSplit_adjoint` (`T_{w̄,j}` is adjoint to `T_{w,j}` on spherical vectors, for a
  `G_f`-invariant pairing).
* `New.heckeSplit_comm`: the operators at two split places commute on vectors spherical at both.
* `New.IsUnitary.le_span_joint_eigenvectors`: in a representation unitary for a form `B`
  (`B y y > 0` for `y ≠ 0`, `B (π g x) (π g y) = B x y`), a finite-dimensional stable space of
  spherical vectors is spanned by joint eigenvectors. `New.IsUnitary.le_span_hecke_eigenvectors` is
  the form for places given by a predicate.
* `New.heckePolyEval`, `New.heckePolyOp`: the Hecke polynomial `∑ (-X)^i q^(i choose 2) T_{w,i}`,
  where `i` runs from `0` to `n`, `q` is the order of the residue field at `w`, and
  `New.heckePolyOp` takes the `T_{w,i}` to be the operators `New.heckeSplit`, while
  `New.heckePolyEval` allows any coefficients `t i`.
* `New.HasHeckePolynomial`: vectors spherical at `w` (`New.sphericalAt`) on which this polynomial
  acts by given scalars.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K.
* `New.heckeFun`: For a function f on G, the operator ∑ f(g)π(g), summed over representatives g of
  G/K.
* `New.stdLevel`: The subgroup K₀ = G_f ∩ GL_n(Ô) of the finite adelic unitary group.
* `New.Gf.supportedOn`: The subgroup of G_f of elements supported on S ∪ S̄, that is, with component
  1 at every place outside S ∪ S̄; `New.Gf.trivialOn`: those with component 1 at every place in S.
* `New.localIntGL`: For a finite place w of E, the subgroup GL_n(O_w) of GL_n(E_w) of matrices that,
  with their inverses, have entries in the local integers.

## Relation to the literature

Known; see `Lib.General.LinearAlgebra.IntegralLattices` for sources.
-/

namespace New

section SplitHecke

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.New.Gf _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.RingHom

variable {n A W W' E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] [IsCMField E]
  [CommRing A] [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W']
  {w u : FinPlace E} (π : Representation A (Gf E n) W) {π' : Representation A (Gf E n) W'} {v : W}

variable {π} {σ : A →+* A}

/-- For a finite set S of places containing neither w nor w̄, every vector of π fixed by the
elements of K₀ with component 1 at all places of S is spherical at w. -/
lemma levelSpace_le_sphericalAt {S : Finset (FinPlace E)} (hw : w ∉ S) (hw' : star w ∉ S) :
    levelSpace π (stdLevel E n ⊓ trivialOn n S) ≤ sphericalAt π w := by
  -- An element supported at `w, w̄` has component 1 at the places of `S`.
  have h_supp : supportedOn n {w} ≤ trivialOn n S := by
    intro g hg
    have h_one : ∀ u : FinPlace E, u ≠ w → star u ≠ w → g.atPlace u = 1 := by simpa using hg
    suffices h_S : ∀ u ∈ S, g.atPlace u = 1 by simpa [trivialOn] using h_S
    exact fun u hu ↦ h_one u (ne_of_mem_of_not_mem hu hw)
      (by simpa using star_injective.ne (ne_of_mem_of_not_mem hu hw'))
  exact levelSpace_anti (inf_le_inf_left (stdLevel E n) h_supp)

/-! ### The operators on spherical vectors -/

/-! ### Joint eigenvectors in a unitary representation -/

end SplitHecke

/-! ## The Hecke polynomial at a split place -/

/-!
## Spherical eigenvectors and adjoints of the Hecke polynomial

Eigenvectors of the `T_{w,i}` and of the Hecke polynomial, equivariant maps and adjoints.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.BaseChange.CommutingHeckeFamilies
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSemilocalFieldLocProd _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isAdelic_Ô _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.G.adeleMatrix_ofMatrix _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.isUnit_J _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.ZetaIntegral.adelicTent _root_.GRHReadable.New.ZetaIntegral.ideleModule_pos _root_.GRHReadable.New.ZetaIntegral.ideleModule_principal_eq_one _root_.GRHReadable.New.abelianLift_artinMap_adeleNorm _root_.GRHReadable.New.adeleExtension_algebraMap _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.conjTranspose_map_toAdele _root_.GRHReadable.New.conjTranspose_stdForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.isUnit_reduceAt_unitary _root_.GRHReadable.New.isUnit_stdForm _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.norm_unitary_fst _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.stdForm_mul_self _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdForm_one _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Gf end GRHReadable.New.Gf
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Steps E'/E of base change and commuting families of Hecke operators

This file sets up base change along an extension `E'/E` of prime degree. It records
place-by-place properties of base change `New.baseChangeGf` and of the Galois action
`New.galoisGf` on the finite adelic unitary group. It defines matching pairs of test functions at
the places above a set `S` of places. It relates operators on fixed vectors to functions on the
group through a common element of the group ring, and builds commuting families of local and
spherical Hecke operators.

## Main definitions and results

* `New.IsStep`: the extension `E'/E` with a character `μ` of the finite ideles of `E` that detects
  norms: `μ (z z̄) = 1` exactly when `z` is a principal idele times a norm from `E'`.
* `New.IsMatched`: the places of `E` that split completely in `E'` and at which `μ` is trivial.
* `New.placesAbove E' S`: the places of `E'` above `S ∪ S̄`; `New.IsMatchingPairAbove`: matching
  pairs of functions (`New.IsMatchingPair`) at these places.
* `New.IsLocalRetraction`, `New.isLocalRetraction_ofSplitPlace`: a group `A` that is a retract of
  the finite adelic unitary group at a set `S` of places; GL_n of the completion at a split place is
  one.
* `New.exists_isHeckeFunctionRelation`: the Hecke operators of `A` and spherical operators away from
  `S` commute on the vectors fixed by the level, and their products are operators of functions.

Notions from other files:
* `New.adeleNorm`: for an extension `L/K` of number fields, the norm from the finite adeles of `L`
  to the finite adeles of `K`, as a multiplicative map.
* `New.Gf.supportedOn`, `New.Gf.trivialOn`: the elements with component `1` at every place outside
  `S ∪ S̄`, and those with component `1` at every place of `S`.
* `New.localLevel`: the elements whose component at each `w ∈ S` lies in `K w`; by default `K w` is
  `New.localIntGL`, the integral matrices with integral inverse.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` and `Lib.Adelic.Hecke.ClassSums` for
sources.
-/

/-!
## Steps, compatible CM types and matched places

* `New.CMTypeOver`: a CM type of the larger field that restricts to the given one.
* `New.kerCompNorm`: the ideles of `E'` whose norm is killed by `μ`.
-/

section StepDefs

open _root_.NumberField

namespace New

variable {E : Type}
  (E' : Type) [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E'] [Algebra E E']
  (μ : outParam ((𝔸f E)ˣ →* ℂˣ))

/-- The group of finite ideles of `E'` whose norm to `E` is killed by `μ`. -/
noncomputable abbrev kerCompNorm : Subgroup (𝔸f E')ˣ := (μ.comp (Units.map (adeleNorm E E'))).ker

/-- The place `w` of `E` is matched: `μ` is trivial on `E_w^×`, and every place `u` of `E'` above
`w` has the same norm as `w` (`u.q = w.q`, the sizes of the residue fields; so `u` has residue
degree `1`) and is moved by every `σ ≠ 1`. -/
def IsMatched (w : FinPlace E) : Prop :=
  -- (a) `μ` is trivial on the ideles supported at `w`
  (∀ x : (LocField w)ˣ, μ (locIdele w x) = 1) ∧
  -- (b) every place `u` above `w` has the norm of `w` and is moved by every `σ ≠ 1`
  ∀ u : FinPlace E', u.below E = w → u.q = w.q ∧ ∀ σ ≠ (1 : Gal(E'/E)), u.comap σ ≠ u

end New

end StepDefs

namespace New

/-!
## Base change and Galois action place by place

* `New.atPlace_galoisGf`, `New.atPlace_baseChangeGf`: local components;
  `New.baseChangeGf_mem_stdLevel`, `New.baseChangeGf_mem_supportedOn`: base change respects
  integrality and supports.

`g.atPlace w` is the component at `w`; `New.Gf.supportedOn n S` consists of the elements trivial
outside `S ∪ S̄`, `New.Gf.trivialOn n S` of those trivial on `S`; `New.idem S` is the indicator
adele of `S`.
-/

section BaseChangePlaces

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Valued _root_.Module _root_.Matrix.Module _root_.GRHReadable.New.Gf _root_.IsGalois

variable {E E' n : Type _} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E'] [Fintype n]
  [DecidableEq n] (σ : Gal(E'/E)) (μ : (𝔸f E)ˣ →* ℂˣ) {w : FinPlace E} {u : FinPlace E'}
  (S : Set (FinPlace E)) (g : Gf E n)

/-! ### Places above `S` and local components -/

omit [CMType E] in
/-- If `σ` pulls the place `u` back to `v`, the component of `σ g` at `u` is the image of the
component of `g` at `v` under `locMap σ h`, the map of completions given by `σ`, where
`h : u.comap σ = v`. -/
lemma atPlace_galoisGf (g : Gf E' n) {v : FinPlace E'} h :
    (galoisGf σ g).atPlace u = .map (locMap σ h) (g.atPlace v) := by
  subst h
  rfl

lemma continuous_baseChangeGf : Continuous (baseChangeGf : Gf E n → Gf E' n) := U.continuous_map

/-- The component of the base change of `g` at `u` is the image of the component of `g` at the
place below `u`. -/
lemma atPlace_baseChangeGf :
    (baseChangeGf g).atPlace u =
      GeneralLinearGroup.map (locMap (algebraMap E E') rfl) (g.atPlace (u.below E)) := rfl

lemma atPlace_sub_one_apply (i j : n) : ((g.atPlace w).val - 1) i j = (g.val.val - 1) i j w := by
  aesop (add simp Matrix.one_apply)

/-! ### Integrality and supports -/

end BaseChangePlaces

/-!
## Operators on fixed vectors coming from one group ring element

Bookkeeping for the trace formula. For a representation `π` of `G` and a subgroup `K`,
`New.IsOperatorOf π K T f` says that the operator `T` on the `K`-fixed vectors and the function `f`
on `G` come from one element `a` of the group ring: `T` is the action of `a`, and `f` is read from
its image `New.Variety.cosetFn K a` in `ℂ[G ⧸ K]`.
-/

/-!
## Local retracts and commuting families of Hecke operators

* `New.exists_isHeckeFunctionRelation`: commuting local and spherical Hecke operators on the vectors
  fixed by the level, with the functions of their products.
* `New.exists_remaining_places`: the places not above `S ∪ S̄` are cut into those above `T ∪ T̄`,
  where the level is maximal, and the rest.
-/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.HodgeTateJumps
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period.hodgeTateMaps end GRHReadable.New.Period.hodgeTateMaps
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Hodge frames and Hodge–Tate jumps under operations on representations

This file works with the period ring B_dR⁺, its uniformiser `t` and its residue map θ to ℂ_p. An
invertible matrix `U` of de Rham periods with `N g · g U = U` for `g` near 1 is brought into the
form `New.Period.hodgeMatrix W k` by an algebraic change of basis, and the columns of θ(W) are then
Hodge–Tate vectors. From this the file builds Hodge–Tate frames of potentially crystalline
representations, counts their jumps, and computes the jumps under base change, restriction of
scalars, twists, duals and submodules of products.

## Main definitions and results

* `New.Period.exists_isHodgeFrame`: an invertible `U` over B_dR with `N g · g U = U` becomes
  `hodgeMatrix W k`, with `W` invertible over B_dR⁺, after an algebraic change of basis of
  determinant 1.
* `New.Period.IsPotentiallyCrystalline.exists_isHodgeTateFrame`: there is an invertible `P` over
  `ℂ_[p]` whose columns are Hodge–Tate vectors of weights `k` (`New.Period.IsHodgeTateFrame`); the
  `k i` are the jumps, and the rows of `P⁻¹` form a basis of Hodge–Tate maps
  (`New.Period.hodgeTateMaps`).
* `New.Period.IsPotentiallyCrystalline.exists_hasJumps`: the number of jumps is the rank.
* `New.Period.jump_baseChange`, `New.Period.IsPotentiallyCrystalline.sum_jump_eq_jump_overZp`:
  extension, restriction of scalars.
* `New.Period.jump_twist_of_period`, `New.Period.jump_twist_cyclotomicGp`,
  `New.Period.hasJumps_of_cyclotomicGp_zpow`: twists shift jumps.
* `New.Period.exists_jump_of_jointly_injective`: a jump of a submodule of ∏ S_i is a jump of some
  S_i.

Notions from other files:
* `New.Period.BdRPlus`, `New.Period.BdR` (built for the prime p fixed by the instance `ThePrime p`,
  hence written without `p`): the discrete valuation ring B_dR⁺, with uniformiser `t`
  (`New.Period.tPeriod`) and residue map θ to ℂ_p (`New.Period.thetaBdR`), and its fraction field
  B_dR.
* `New.cyclotomicGp`: The p-adic cyclotomic character χ of G_p = Gal(Q̄_p over Q_p) (`New.Gp`);
  `New.Period.χ` is its composite with `toGp : Γ → G_p`, the map supplied by the class `OverGp Γ p`;
  the "open image" of `toGp` assumed in the lemmas comes with this class.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along `toGp` of the filter of
  neighbourhoods of the identity.
* `New.Period.IsPotentiallyCrystalline`: ρ is potentially crystalline: the vectors of Bmax ⊗ T (Bmax
  the crystalline period ring B_max, a ℤ_p-algebra on which G_p acts) fixed by `toGp g ⊗ ρ g` for
  `g` near 1 span Bmax ⊗ T.
* `New.Period.hodgeTateMaps`, `New.Period.jump`: the space of γ-semilinear forms f on T with f(g
  x) = χ(g)^(−u) · g f(x) for g near 1, and its dimension, the multiplicity of the jump u.
* `New.Period.overZp`: A representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.HasJumps`: The property of a multiset J of integers that for every integer u the
  multiplicity of the jump u of T at γ equals its count in J.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

noncomputable section

namespace New.Period

/-!
## The Hodge frame of a Galois-invariant matrix of de Rham periods

`New.Period.BdRPlus` is the discrete valuation ring B_dR⁺ with uniformiser `t`
(`New.Period.tPeriod`; `New.Period.tUnit` as a unit of the field B_dR) and residue map
`New.Period.thetaBdR` to ℂ_p. Galois acts on `t` by the cyclotomic character.

* `New.Period.hodgeMatrix W k`: the matrix `W · diag (t ^ k i)`.

Group elements are `toGp g` with `g` along a filter `F` coarser than `New.Period.nearOne Γ`.
-/

/-!
## Hodge–Tate frames and jumps of potentially crystalline modules

For `ρ` potentially crystalline (`New.Period.IsPotentiallyCrystalline`) on a free `R`-module with
basis `e`, with `R` algebraic over `ℤ_[p]` and `toGp` of open image, the Hodge–Tate decomposition is
written in matrices.

The frame is the image under θ (`New.Period.thetaBdR`) of a basis adapted to the Hodge filtration
(`New.Period.exists_isHodgeFrame`).
-/

section HodgeTateFrame

open _root_.Filter _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.LinearMap

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Algebra.IsAlgebraic ℤ_[p] R] [OverGp Γ p] {ρ : Representation R Γ T}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι R T)

variable [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]

/-- Let `toGp` have open image, R be algebraic over Z_p, and T be finite free over R and potentially
crystalline. Then at each γ: R → C_p the jumps of T, with multiplicity, form a multiset of
cardinality the rank of T.

This is the equality between the number of Hodge–Tate weights of a potentially crystalline
representation and its rank (Brinon–Conrad), for R algebraic over Z_p, with weights counted as jumps
at each embedding γ: R → C_p of the coefficients. -/
lemma IsPotentiallyCrystalline.exists_hasJumps (h : IsPotentiallyCrystalline ρ) [Free R T]
    [Module.Finite R T] (γ : R →ₐ[ℤ_[p]] ℂ_[p]) :
    ∃ J : Multiset ℤ, J.card = finrank R T ∧ HasJumps ρ γ J := by
  have : Nontrivial R := γ.domain_nontrivial
  -- The weights `k` of a Hodge–Tate frame in a basis of `T` are the jumps; there are `finrank R T`.
  obtain ⟨-, k, -, h_jumps, -⟩ := h.exists_isHodgeTateFrame (finBasis R T) γ
  exact ⟨univ.val.map k, by simp, h_jumps⟩

end HodgeTateFrame

/-!
## Hodge–Tate jumps under operations on representations

Here Γ maps to G_p by `toGp`, with open image, and acts on an R-module T; γ : R → ℂ_p is a
ℤ_p-algebra map. `New.Period.hodgeTateMaps ρ γ u` is the Q̄_p-space of γ-semilinear forms f on T
with f(g x) = χ(g)^(−u) · g f(x) for g near 1 (`New.Period.nearOne`), and `New.Period.jump ρ γ u`,
its dimension, is the multiplicity of the jump u; so χ^c has the jump −c.

* `New.Period.jump_baseChange`, `New.Period.jump_twist_of_period`: extension of scalars, twists.
* `New.Period.exists_jump_bound`: the jumps at γ are bounded.
* `New.Period.jump_eq_of_pairing`: duals.
-/

section Jumps

open _root_.LinearEquiv _root_.Filter _root_.Module _root_.Submodule _root_.LinearMap _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Period.hodgeTateMaps _root_.Algebra _root_.RingHomClass _root_.Fintype _root_.GRHReadable.Finite _root_.Finite _root_.Module.Finite _root_.IsAlgebraic _root_.Algebra.IsAlgebraic _root_.GRHReadable.Matrix _root_.Matrix

section

variable {p : ℕ} [ThePrime p]
  {Γ R T T' R' ι κ : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [AddCommGroup T'] [OverGp Γ p]
  {ρ ρ' : Representation R Γ T} [CommRing R'] [Module R' T'] [Algebra ℤ_[p] R']
  {σ : Representation R' Γ T'} {γ' : R' →ₐ[ℤ_[p]] ℂ_[p]} {φ : R' →+* R} {u : ℤ}
  {γ : R →ₐ[ℤ_[p]] ℂ_[p]}

/-! ### Pull-back of forms, base change and twists -/

/-- Extension of scalars. Let R' be algebraic over Z_p, and let f: T → T' be semilinear along φ:
R → R', map a basis to a basis, and be equivariant near 1. Then the jump u has the same multiplicity
for T' at γ' as for T at γ'∘φ; T need not be potentially crystalline. This is the invariance of
Hodge–Tate weights under extension of coefficients. -/
lemma jump_baseChange {φ : R →ₐ[ℤ_[p]] R'} (f : T →ₛₗ[toRingHom φ] T') (b : Basis ι R T)
    (b' : Basis ι R' T') (hb : ∀ i : ι, f (b i) = b' i)
    (hf : ∀ᶠ g : Γ in nearOne Γ, ∀ x : T, f (ρ g x) = σ g (f x)) [Algebra.IsAlgebraic ℤ_[p] R'] :
    jump σ γ' u = jump ρ (γ'.comp φ) u := by
  -- Composition with `f` identifies the semilinear maps on `T'` and on `T`, as both are determined
  -- freely by their values on the bases; it respects the weight in both directions.
  have : RingHomCompTriple (toRingHom φ) (toRingHom γ') (toRingHom (γ'.comp φ)) :=
    ⟨(γ'.comp_toRingHom φ).symm⟩
  -- The values of `F.comp f` on `b` are the values of `F` on `b'`.
  have h_eval_comp : (fun F : T' →ₛₗ[toRingHom γ'] ℂ_[p] ↦
      evalOnBasis b (F.comp f : T →ₛₗ[toRingHom (γ'.comp φ)] ℂ_[p])) = evalOnBasis b' :=
    funext fun F ↦ funext fun i ↦ congrArg F (hb i)
  have h_bij : Function.Bijective fun F : T' →ₛₗ[toRingHom γ'] ℂ_[p] ↦
      (F.comp f : T →ₛₗ[toRingHom (γ'.comp φ)] ℂ_[p]) :=
    .of_comp_left (by rw [Function.comp_def, h_eval_comp]; exact (evalOnBasis b').bijective)
      (evalOnBasis b).injective
  have h_iff (F : T' →ₛₗ[toRingHom γ'] ℂ_[p]) :
      F ∈ hodgeTateMaps σ γ' u ↔ F.comp f ∈ hodgeTateMaps ρ (γ'.comp φ) u := by
    refine ⟨fun hF ↦ (pull f hf ⟨F, hF⟩).property, fun hF ↦ ?_⟩
    -- The condition at `b' i = f (b i)` is the condition for `F.comp f` at `b i`.
    refine mem_hodgeTateMaps_of_span b'.span_eq fun i ↦ ?_
    filter_upwards [hf, hF (b i)] with g h_equiv hg
    simpa [h_equiv, hb] using hg
  let e_forms : hodgeTateMaps σ γ' u ≃ₗ[PadicAlgCl p] hodgeTateMaps ρ (γ'.comp φ) u :=
    { pull f hf, (Equiv.ofBijective _ h_bij).subtypeEquiv h_iff with }
  exact finrank_eq e_forms

variable [Module.Finite R T]

/-! ### Bounds, duals and cyclotomic twists -/

variable [Algebra.IsAlgebraic ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [Free R T]

/-- For R algebraic over Z_p, `toGp` with open image and T finite free over R, if ρ(g)x = χ(g)^c x
for all g and x, then the only jump at γ is −c, with multiplicity the rank of T. -/
lemma hasJumps_of_cyclotomicGp_zpow (c : ℤ) (h : ∀ (g : Γ) (x : T), ρ g x = (χ g ^ c).val • x) :
    HasJumps ρ γ (Multiset.replicate (finrank R T) (-c)) := by
  -- The coordinate forms of a basis, the rows of the identity matrix, all have weight `-c`.
  have : Nontrivial R := γ.domain_nontrivial
  let e : Basis (Fin (finrank R T)) R T := finBasis R T
  have h_rows (g : Γ) (i l : Fin (finrank R T)) :
      ((1 : GL (Fin (finrank R T)) ℂ_[p]).val * ((ρ g).toMatrix e e).map γ) i l =
        (χ g ^ (-(-c))).val • toGp g • (1 : GL (Fin (finrank R T)) ℂ_[p]) i l := by
    simp +contextual [h, LinearMapClass.map_smul_of_tower (S := R), one_apply, toMatrix_apply,
      apply_ite]
  obtain ⟨h_jumps, -⟩ := hasJumps_of_rows e 1 (fun _ ↦ -c) (.of_forall h_rows)
  simpa using h_jumps

end

end Jumps

end New.Period

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Crystalline.Regularity
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period.Bmax end GRHReadable.New.Period.Bmax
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

open _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Filter _root_.Submodule _root_.Finsupp _root_.Module _root_.LinearMap _root_.GRHReadable.Function _root_.Function _root_.Polynomial _root_.GRHReadable.New.Lift _root_.Module.Free _root_.GRHReadable.New.Period.Bmax _root_.Multiplicative _root_.Submodule.IsPrincipal _root_.Module.IsPrincipal _root_.Multiset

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

section

/-! ### The operators attached to Weil pairs

Here `hs : IsWeilPair (toGp s) m` says that `(toGp s, m)` is a Weil pair: `toGp s` acts on the
residue field of the integers of `Q̄_p` as `x ↦ x ^ (1 / p ^ m)`. -/

attribute [local simp] _root_.GRHReadable.New.Period.linearFrob_apply
include h hs in
/-- Multiplicativity of the linear Frobenius: for `ρ` potentially crystalline (`h`) and Weil pairs
`(toGp s, m)` (`hs`) and `(toGp t, k)` (`ht`), one has `β_{st, m+k} = β_{s,m} β_{t,k}`, where
`β_{s,m}` is `linearFrob ρ s m`. -/
lemma linearFrob_mul (ht : IsWeilPair (toGp t) k) :
    linearFrob ρ (s * t) (m + k) = linearFrob ρ s m * linearFrob ρ t k := by
  -- Both sides are linear, so it suffices to compare them on `Dpcris ρ`, which spans, by
  -- `linearFrob_apply`; for this the image of `d` under `t` must lie in `Dpcris ρ` again.
  refine ext_on h fun d hd ↦ ?_
  -- Conjugation by `t` keeps elements near `1`, and the image of `d` under `t` is fixed by `g`
  -- as soon as `d` is fixed by `t⁻¹ * g * t`.
  have h_conj : Tendsto (fun g ↦ t⁻¹ * g * t) (nearOne Γ) (nearOne Γ) := by
    simpa [nearOne, tendsto_comap_iff, comp_def] using
      ((tendsto_comap (f := toGp) (x := nhds 1)).const_mul (toGp t)⁻¹).mul_const (toGp t)
  have h_mem : tensorAction Bmax (ofAdd k, toGp t) (ρ t) d ∈ Dpcris ρ := by
    filter_upwards [h_conj.eventually hd] with g hg
    calc tensorAction Bmax (toGp g) (ρ g) (tensorAction Bmax (ofAdd k, toGp t) (ρ t) d)
        = tensorAction Bmax (ofAdd k, toGp t) (ρ t)
            (tensorAction Bmax (toGp (t⁻¹ * g * t)) (ρ (t⁻¹ * g * t)) d) := by
          rw [tensorAction_gp_eq_tensorAction_frobGal, tensorAction_gp_eq_tensorAction_frobGal,
            tensorAction_tensorAction, tensorAction_tensorAction]
          simp [← map_mul, mul_assoc]
      _ = tensorAction Bmax (ofAdd k, toGp t) (ρ t) d := congrArg _ hg
  rw [Module.End.mul_apply, linearFrob_apply h (hs.mul ht) hd, linearFrob_apply h ht hd,
    linearFrob_apply h hs h_mem, tensorAction_tensorAction]
  simp

include h hs in
/-- For `ρ` potentially crystalline (`h`) and `(toGp s, m)` a Weil pair (`hs`),
`β_{s^n, n m} = β_{s,m}^n` for every natural number `n`, where `β_{s,m}` is `linearFrob ρ s m`. -/
lemma linearFrob_pow (n : ℕ) : linearFrob ρ (s ^ n) (n * m) = linearFrob ρ s m ^ n := by
  induction n with
  | zero =>
    -- An element of `Dpcris ρ` is fixed by all `g` near `1`, in particular by `1`.
    refine ext_on h fun d hd ↦ ?_
    have h_weil : IsWeilPair (toGp (1 : Γ)) 0 := by simp [isWeilPair_zero_iff]
    rw [pow_zero, zero_mul, pow_zero, Module.End.one_apply, linearFrob_zero_apply h h_weil hd]
    exact mem_of_mem_nhds (mem_comap'.mp hd) toGp.map_one
  | succ n ih => rw [pow_succ s n, add_one_mul, linearFrob_mul h (hs.pow n) hs, ih, pow_succ]

include h hs in
/-- Let `ρ` be potentially crystalline (`h`), `(toGp s, m)` a Weil pair (`hs`), and let `σ` be the
twist of `ρ` by the power `-d` of the cyclotomic character `χ = cyclotomicGp ∘ toGp` (`hσ`). Then
the operator `β_{s,m} = linearFrob σ s m` of `σ` equals `p ^ (m d)` times that of `ρ`. -/
lemma linearFrob_twist_cyclotomicGp (d : ℕ)
    (hσ : ∀ (g : Γ) (x : T), σ g x = ((χ g ^ (-d : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) • ρ g x) :
    linearFrob σ s m = (p : Bmax) ^ (m * d) • linearFrob ρ s m := by
  -- Multiplication by the unit `u` of `exists_tate_twist_unit` carries `Dpcris ρ` into `Dpcris σ`,
  -- and `(ofAdd m, toGp s)` acting on `u • y` produces the factor `p ^ (m * d)`.
  obtain ⟨u, hu⟩ := exists_tate_twist_unit _ hσ
  refine ext_on h fun y hy ↦ ?_
  have h_mem : (u : Bmax) • y ∈ Dpcris σ := by
    filter_upwards [hy.out] with g hg
    refine (hu 0 g y).trans ?_
    simp [← tensorAction_gp_eq_tensorAction_frobGal, hg]
  have h_beta : linearFrob σ s m ((u : Bmax) • y) =
      ((u * Bmax.pUnit ^ (m * -(-d : ℤ)) : Bmaxˣ) : Bmax) •
        tensorAction Bmax (ofAdd m, toGp s) (ρ s) y :=
    (linearFrob_apply (h.tate_twist _ hσ) hs h_mem).trans (hu m s y)
  -- Cancel the unit `u` on both sides; `Bmax.pUnit` is `p`.
  show linearFrob σ s m y = (p : Bmax) ^ (m * d) • linearFrob ρ s m y
  simpa [mul_smul, zpow_mul, pow_mul, Bmax.coe_pUnit, h, hs, hy] using h_beta

end

include hs hf hi in
/-- Let `(toGp s, m)` be a Weil pair (`hs`), and let `F` be a filter with `nearOne Γ ⊔ pure s ≤ F`.
Let finitely many `ℤ_[p]`-linear maps `f i : T' → S i` be jointly injective (`hi`), semilinear along
`φ : R' → R` (`hφ`), and equivariant along `F` (`hf`). If the image `P` of `Q` under `φ` kills
`(s, m)` on every `S i` (`IsKilledBy`: the representation is potentially crystalline and
`P(β_{s,m}) = 0`), then `Q` kills `(s, m)` on `T'`.

A form of the exactness of Fontaine's Weil–Deligne functor, for subobjects. -/
lemma IsKilledBy.of_jointly_injective (h_le : nearOne Γ ⊔ pure s ≤ F)
    (h : ∀ i : κ, IsKilledBy (τ i) s m P) {φ : R' →+* R} {Q : R'[X]}
    (hP : Polynomial.map φ Q = P) (hφ : ∀ (i : κ) (a : R') (x : T'), f i (a • x) = φ a • f i x) :
    IsKilledBy ρ' s m Q := by
  have h_pot (i : κ) : IsPotentiallyCrystalline (τ i) := (h i).left
  have h_zero (i : κ) : eval₂ (coeffEnd R (S i)) (linearFrob (τ i) s m) P = 0 := (h i).right
  have h_pcr : IsPotentiallyCrystalline ρ' := IsAdmissible.of_jointly_injective le_rfl h_pot f
    (fun i ↦ (hf i).filter_mono (le_sup_left.trans h_le)) hi
  -- Each `1 ⊗ f i` intertwines `Q(β)` on `T'` with `φ(Q)(β)` on `S i`.
  have h_comm (i : κ) (Q : R'[X]) (x : Bmax ⊗[ℤ_[p]] T') :
      (f i).baseChange Bmax (eval₂ (coeffEnd R' T') (linearFrob ρ' s m) Q x) =
        eval₂ (coeffEnd R (S i)) (linearFrob (τ i) s m) (Q.map φ) ((f i).baseChange Bmax x) := by
    have h_frob (y : Bmax ⊗[ℤ_[p]] T') :
        (f i).baseChange Bmax (linearFrob ρ' s m y) =
          linearFrob (τ i) s m ((f i).baseChange Bmax y) :=
      baseChange_linearFrob h_pcr hs (h_pot i) (f i) (h_le (hf i)) y
    have h_coef (a : R') (y : Bmax ⊗[ℤ_[p]] T') :
        (f i).baseChange Bmax (coeffEnd R' T' a y) =
          coeffEnd R (S i) (φ a) ((f i).baseChange Bmax y) := by
      induction y with
      | tmul r z => simp [hφ]
      | add y y' hy hy' => simp [hy, hy']
    induction Q using recOnHorner generalizing x with
    | M0 => simp
    | MC Q a _ _ ih => simp [ih, h_coef]
    | MX Q _ ih => simp [ih, h_frob]
  -- The `1 ⊗ f i` are jointly injective, and `P(β) = 0` on each `S i`.
  obtain ⟨Ψ, hΨ⟩ := exists_leftInverse_baseChange f hi
  refine ⟨h_pcr, ext fun x ↦ hΨ.injective ?_⟩
  simp [h_comm, hP, h_zero]

variable [AddCommGroup T''] [Module R T''] [Module ℤ_[p] T''] [IsScalarTower ℤ_[p] R T''] (c : ℤ)
  {σ : Representation R Γ T''}
  (v : IsPotentiallyCrystalline σ) (B : (T'' →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] T' : Type))
  (hB_equiv : ∀ (g : Γ) (x : T'') (y : T), B (σ g x) (ρ g y) = ρ' g (B x y))

include hB_equiv

include h hs v in
/-- Let toGp have open image, let (toGp s, m) be a Weil pair, and let B: T'' × T → T' be an
equivariant ℤ_p-bilinear map of potentially crystalline representations. Its base change satisfies
B(β_{s,m}x, β_{s,m}y) = β_{s,m}B(x, y), where β_{s,m} is `linearFrob σ s m`, `linearFrob ρ s m`,
`linearFrob ρ' s m` on Bmax ⊗ T'', Bmax ⊗ T, Bmax ⊗ T' respectively.

Proves the form of the compatibility of the Weil–Deligne functor with tensor products that is used
here, for bilinear maps only. -/
lemma linearFrob_baseChangePairing (hρ' : IsPotentiallyCrystalline ρ') :
    (baseChangePairing B).compl₁₂ (linearFrob σ s m) (linearFrob ρ s m) =
      (baseChangePairing B).compr₂ (linearFrob ρ' s m) := by
  -- Check on fixed elements, where each `linearFrob` is the action of `(ofAdd m, toGp s)` by
  -- `linearFrob_apply`; the product of two fixed elements is fixed, and `baseChangePairing` is
  -- equivariant by `hB_equiv`.
  refine ext_on v fun x hx ↦ ext_on h fun y hy ↦ ?_
  simp only [compl₁₂_apply, compr₂_apply, linearFrob_apply v hs hx, linearFrob_apply h hs hy,
    linearFrob_apply hρ' hs (baseChangePairing_mem_fixedPeriods B hB_equiv hx hy)]
  exact baseChangePairing_map B (hB_equiv s) x y (smul_mul' (ofAdd m, toGp s))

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
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.LocalConditions
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.cmConj_algebraMap _root_.GRHReadable.New.cmConj_cmConj _root_.GRHReadable.New.conjGal_conjGal _root_.GRHReadable.New.conjGal_mem_inertiaGroup_iff _root_.GRHReadable.New.conjPlace_conjPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Local conditions on ℓ-adic Galois representations and their passage to retracts

This file defines local conditions on an `ℓ`-adic representation `r` of `Gal(Ω/E)` (`New.GalRep`) at
a place `A` of `Ω`, that is a `ClosurePlace`: a valuation subring of the fixed field `Ω`, with
valuation `A.valuation`. For `A` above `ℓ`, each condition is stated along the local data
`New.GaloisRep.PadicPlaceEmbedding E A ℓ`. These data consist of an embedding of `Ω` in `ℚ̄_ℓ` that
induces `A`, and a map with open image from the decomposition group to the Galois group of `ℚ_ℓ`.
This map respects Frobenius elements, inertia and the cyclotomic character. Finite type and killing
polynomials pass from a representation to one that embeds in it near the identity. This covers
subrepresentations, restriction to open subgroups and conjugation by automorphisms of `Ω`.

## Main definitions and results

* `New.GaloisRep.IsGoodAt`: unramified, or crystalline.
* `New.GaloisRep.IsFiniteTypeAt`: trivial on an open part of inertia, or potentially crystalline.
* `New.GaloisRep.PolyKillsAt`: the polynomial `P` kills `s`.
* `New.GaloisRep.JumpsRelAt`, `New.GaloisRep.HasJumpsAt`: the Hodge–Tate jumps compared with
  multisets `J`.
* `New.GaloisRep.IsSphericalAbove`: the three conditions that hold at a spherical place `w` of `E`.
* `New.GaloisRep.isFiniteTypeAt_of_retract`, `New.GaloisRep.polyKillsAt_of_retract`,
  `New.GaloisRep.jumpsRelAt_of_retract` (under an extra hypothesis), bundled in
  `New.GaloisRep.local_clauses_of_retract`: finite type, killing polynomials and jumps pass from
  `r'` to a representation `r` that embeds in `r'` near the identity.

Notions from other files:
* `New.Gp`: The absolute Galois group G_p = Gal(Q̄_p over Q_p).
* `New.Period.IsCrystalline`: The elements of B⊗T fixed by the whole group (for
  `New.Period.IsPotentiallyCrystalline`: by the elements near 1) span B⊗T over the period ring B.
* `New.Period.IsWeilPair`: (s, m) with s in G_p acting on the residue field as x ↦ x^(1/p^m).
* `New.Period.IsKilledBy`: T is potentially crystalline and P(β_{s,m}) = 0 on B⊗T, where β_{s,m} is
  the operator `New.Period.linearFrob` of the pair (s, m).
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.inertiaGroup`: the σ with `New.IsFrob A 1 σ`.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` and `Lib.ClassField.Places.LocalFields` for sources.
-/

/-!
## Local conditions at a place

All conditions except those on jumps also have a clause for `A` not above `ℓ` (`A.valuation ℓ = 1`).
-/

/-!
## Local embeddings and Frobenii, inertia and the cyclotomic character

Take the data `New.GaloisRep.PadicPlaceEmbedding E A ℓ`. The map of the decomposition group of `A`
into Gal(ℚ̄_ℓ over ℚ_ℓ) respects Frobenius elements
(`New.GaloisRep.PadicPlaceEmbedding.isFrob_iff`). It respects inertia
(`New.GaloisRep.PadicPlaceEmbedding.isWeilPair_zero_iff`). It respects the cyclotomic character
(`New.GaloisRep.PadicPlaceEmbedding.cyclotomicGp_eq_cyclotomicChar`).
-/

namespace New.GaloisRep.PadicPlaceEmbedding

variable {ℓ : ℕ} [ThePrime ℓ]
  {E : Type} [Field E] [Algebra E Ω]
  {A : ClosurePlace} [h : PadicPlaceEmbedding E A ℓ]

/-- Let j = `h.toGp` be the map of decomposition groups of the local datum h at A. For g in the
decomposition group of A, the cyclotomic character of Gal(ℚ̄_ℓ/ℚ_ℓ) at j g equals the ℓ-adic
cyclotomic character of Gal(Ω/E) at g. -/
lemma cyclotomicGp_eq_cyclotomicChar (g : decompGroup Gal(Ω/E) A) :
    cyclotomicGp (h.toGp g) = cyclotomicChar Ω ℓ g.val := by
  -- `j g` acts on the image of `e` as `g` acts on `Ω`.
  obtain ⟨⟨-, h_equivariant⟩, -⟩ := h.inducesPlace
  have h_e_smul (x : Ω) : h.e (g.val • x) = h.toGp g • h.e x := (h_equivariant g x).symm
  exact (cyclotomicChar_eq_of_equivariant ℓ h_e_smul).symm

end New.GaloisRep.PadicPlaceEmbedding

/-!
## Passage of local conditions to retracts and open embeddings

`New.GaloisRep.isFiniteTypeAt_of_retract`, `New.GaloisRep.jumpsRelAt_of_retract` and
`New.GaloisRep.polyKillsAt_of_retract` move local conditions from a Galois representation `r'` to a
representation `r` that embeds in it near the identity (for jumps, isomorphically near the
identity), possibly over another number field. They also cover isomorphic representations.
-/

section LocalTransfer

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Topology _root_.GRHReadable.New.Period

/-! ### Local data read through conjugation by an automorphism `c` of `Ω` -/

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] {E E' m m' : Type} [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] [Field E] [Algebra E Ω] [Field E'] [EmbeddedNumberField E'] {A : ClosurePlace}
  (c : Ω ≃+* Ω) {φ : Gal(Ω/E') →* Gal(Ω/E)} {r : GalRep ℓ E m}
  {r' : Gal(Ω/E') →* GL m' (PadicAlgCl ℓ)} {P : Matrix m' m (PadicAlgCl ℓ)}
  {P' : Matrix m m' (PadicAlgCl ℓ)} {S : Set Gal(Ω/E')}

/-- Let `L` be a local datum at `A`, with embedding `e` and map `j` of decomposition groups, and
`φ` conjugation by `c`. Then `e ∘ c` induces `A.comap c`, with map `j ∘ decompComap c hφ` of
decomposition groups. -/
lemma PadicPlaceEmbedding.inducesPlace_comp (L : PadicPlaceEmbedding E A ℓ)
    (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) :
    InducesPlace E' (A.comap c.toRingHom) (L.e.comp c.toRingHom)
      (L.toGp.comp (decompComap c hφ)) := by
  -- `e ∘ c` induces `A.comap c` with some map `j'`; `j'` and `j ∘ decompComap c hφ` agree on the
  -- dense image of `e ∘ c`, so they are equal.
  obtain ⟨⟨h_comap_e, h_e_equivariant⟩, -⟩ : InducesPlace E A L.e L.toGp := L.inducesPlace
  have h_comap : (intQpBar ℓ).comap (L.e.comp c.toRingHom) = A.comap c.toRingHom := by
    rw [← ValuationSubring.comap_comap, h_comap_e]
  obtain ⟨j', hj'⟩ := exists_inducesPlace E' Gal(Ω/E') h_comap
  suffices hj'_eq : j' = L.toGp.comp (decompComap c hφ) by rwa [hj'_eq] at hj'
  obtain ⟨⟨-, hj'_equivariant⟩, -⟩ := hj'
  refine j'.ext fun g ↦ eq_of_smul_eq_smul <|
    (denseRange_emb_padicAlgCl (L.e.comp c.toRingHom)).eq fun x ↦ ?_
  calc j' g (L.e (c x)) = L.e (c (g.val • x)) := hj'_equivariant g x
    _ = L.e ((decompComap c hφ g).val • c x) := congrArg L.e (hφ g x).symm
    _ = L.toGp (decompComap c hφ g) (L.e (c x)) := (h_e_equivariant _ (c x)).symm

/-- The map `j ∘ decompComap c hφ` of decomposition groups that goes with the embedding `e ∘ c`
(`L` has embedding `e` and map `j`) is an open embedding. -/
lemma PadicPlaceEmbedding.isOpenEmbedding_comp
    (L : PadicPlaceEmbedding E A ℓ) (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) :
    IsOpenEmbedding (L.toGp.comp (decompComap c hφ)) := by
  obtain ⟨-, h_open, -⟩ := L.inducesPlace_comp c hφ
  exact h_open

/-- The local datum at `A.comap c` given by a local datum `L` at `A` (embedding `e`, map `j`) and
conjugation `φ` by `c`: the embedding `e ∘ c` and the map `j ∘ decompComap c hφ`. -/
noncomputable abbrev PadicPlaceEmbedding.comap (L : PadicPlaceEmbedding E A ℓ)
    (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) :
    PadicPlaceEmbedding E' (A.comap c.toRingHom) ℓ :=
  { toGp := L.toGp.comp (decompComap c hφ),
    isOpen_range := ⟨(L.isOpenEmbedding_comp c hφ).isOpen_range⟩,
    e := L.e.comp c,
    inducesPlace := L.inducesPlace_comp c hφ }

/-- The map `decompComap c hφ` carries the filter of elements near `1` (along `L.comap c hφ`) to
that along `L`. -/
lemma PadicPlaceEmbedding.map_nearOne_comap (L : PadicPlaceEmbedding E A ℓ)
    (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) :
    (nearOne (decompGroup Gal(Ω/E') (A.comap c.toRingHom)) (𝒥 := (L.comap c hφ).toOverGp)).map
        (decompComap c hφ) = nearOne (decompGroup Gal(Ω/E) A) := by
  obtain ⟨-, h_open, -⟩ := L.inducesPlace
  exact map_nearOne (decompComap c hφ) h_open.injective _

/-- Let `r' g * P = P * r (φ g)` for `g` in `S`. Then multiplication by `P` carries
`decompRep (r ∘ φ) B` to `decompRep r' B` at the elements of `S` in the decomposition group of
`B`. -/
lemma toLin'_decompRep_comp_of_mem
    (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) {B : ClosurePlace}
    (g : decompGroup Gal(Ω/E') B) (hg : (g : Gal(Ω/E')) ∈ S) (x : m → PadicAlgCl ℓ) :
    P.toLin'.restrictScalars ℤ_[ℓ] (decompRep (r.comp φ) B g x) =
      decompRep r' B g (P.toLin'.restrictScalars ℤ_[ℓ] x) := by
  simp [mulVec_mulVec, h_comm g hg]

/-- With `P` and `S` as in `New.GaloisRep.toLin'_decompRep_comp_of_mem` and `S` a neighbourhood of
`1`: the same holds at the elements near `1` along the local datum `L.comap c hφ`. -/
lemma PadicPlaceEmbedding.eventually_toLin'_decompRep
    (L : PadicPlaceEmbedding E A ℓ) (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x))
    (hS : S ∈ 𝓝 1) (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) :
    ∀ᶠ g in nearOne (decompGroup Gal(Ω/E') (A.comap c.toRingHom)) (𝒥 := (L.comap c hφ).toOverGp),
      ∀ x : m → PadicAlgCl ℓ,
        P.toLin'.restrictScalars ℤ_[ℓ] (decompRep (r.comp φ) (A.comap c.toRingHom) g x) =
          decompRep r' (A.comap c.toRingHom) g (P.toLin'.restrictScalars ℤ_[ℓ] x) := by
  rw [nearOne_eq_nhds_one (𝒥 := (L.comap c hφ).toOverGp) (L.isOpenEmbedding_comp c hφ)]
  exact (continuousAt_subtype_val.eventually_mem hS).mono (toLin'_decompRep_comp_of_mem h_comm)

/-- Let `P' * P = 1` and `r' g * P = P * r (φ g)` on a neighbourhood `S` of `1`. If `r'` is
potentially crystalline on the decomposition group of `A.comap c` along `L.comap c hφ`, then `r`
is potentially crystalline on that of `A` along `L`. -/
lemma PadicPlaceEmbedding.isPotentiallyCrystalline_decompRep_of_comap
    (L : PadicPlaceEmbedding E A ℓ) (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x))
    (hS : S ∈ 𝓝 1) (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) (hP : P' * P = 1)
    (h_r' : IsPotentiallyCrystalline (𝒥 := (L.comap c hφ).toOverGp)
      (decompRep r' (A.comap c.toRingHom))) :
    IsPotentiallyCrystalline (𝒥 := L.toOverGp) (decompRep r A) := by
  -- `P` embeds `decompRep (r ∘ φ)` in `decompRep r'` near `1`; then read back along
  -- `decompComap c hφ`.
  let _ : PadicPlaceEmbedding E' (A.comap c.toRingHom) ℓ := L.comap c hφ
  rw [IsPotentiallyCrystalline, ← L.map_nearOne_comap c hφ,
    ← isAdmissible_comp_iff (decompComap c hφ) (L.comap c hφ).isOpen_range]
  exact .of_jointly_injective le_rfl (fun _ ↦ h_r') (fun _ ↦ P.toLin'.restrictScalars ℤ_[ℓ])
    (fun _ ↦ L.eventually_toLin'_decompRep c hφ hS h_comm)
    (fun x hx ↦ eq_zero_of_mulVec_eq_zero_of_mul_eq_one hP (hx ()))

/-- With `P`, `P'` and `S` as in `isPotentiallyCrystalline_decompRep_of_comap`, let `s ∈ S` lie in
the decomposition group of `A.comap c`. If `Q` kills the Weil pair `(j' s, k)` on `r'` along
`L.comap c hφ` (map `j'`), then `Q` kills the Weil pair `(j (φ s), k)` on `r` along `L`
(map `j`). -/
lemma PadicPlaceEmbedding.isKilledBy_decompRep_of_comap
    (L : PadicPlaceEmbedding E A ℓ) (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x))
    (hS : S ∈ 𝓝 1) (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) (hP : P' * P = 1)
    {s : decompGroup Gal(Ω/E') (A.comap c.toRingHom)} (hs : (s : Gal(Ω/E')) ∈ S) {k : ℕ}
    (hk : IsWeilPair ((L.comap c hφ).toGp s) k) {Q : Polynomial (PadicAlgCl ℓ)}
    (h_r' : IsKilledBy (𝒥 := (L.comap c hφ).toOverGp) (decompRep r' (A.comap c.toRingHom)) s k Q) :
    IsKilledBy (𝒥 := L.toOverGp) (decompRep r A) (decompComap c hφ s) k Q := by
  let _ : PadicPlaceEmbedding E' (A.comap c.toRingHom) ℓ := L.comap c hφ
  let f : (m → PadicAlgCl ℓ) →ₗ[ℤ_[ℓ]] (m' → PadicAlgCl ℓ) := P.toLin'.restrictScalars ℤ_[ℓ]
  -- `f` is equivariant near `1` and at `s`, and commutes with scalars.
  have h_f_near : ∀ᶠ g in nearOne (decompGroup Gal(Ω/E') (A.comap c.toRingHom))
      (𝒥 := (L.comap c hφ).toOverGp) ⊔ pure s, ∀ x : m → PadicAlgCl ℓ,
        f (decompRep (r.comp φ) (A.comap c.toRingHom) g x) =
          decompRep r' (A.comap c.toRingHom) g (f x) :=
    Filter.eventually_sup.mpr ⟨L.eventually_toLin'_decompRep c hφ hS h_comm,
      Filter.eventually_pure.mpr (toLin'_decompRep_comp_of_mem h_comm s hs)⟩
  -- `f` is injective, as `P` has the left inverse `P'`.
  have h_f_inj (x : m → PadicAlgCl ℓ) (hx : ∀ _ : Unit, f x = 0) : x = 0 :=
    eq_zero_of_mulVec_eq_zero_of_mul_eq_one hP (hx ())
  -- Apply `IsKilledBy.of_jointly_injective` to the family `f` with one member.
  have h_killed : IsKilledBy (decompRep (r.comp φ) (A.comap c.toRingHom)) s k Q :=
    .of_jointly_injective hk (fun _ ↦ f) (fun _ ↦ h_f_near) h_f_inj le_rfl (fun _ ↦ h_r')
      Q.map_id (fun _ a x ↦ by simp [f])
  -- `decompRep (r ∘ φ)` is `decompRep r` read along `decompComap c hφ`.
  simp only [IsPotentiallyCrystalline, IsKilledBy, linearFrob, Dpcris, ← L.map_nearOne_comap c hφ]
  exact h_killed

/-- With `P`, `P'` and `S` as in `isPotentiallyCrystalline_decompRep_of_comap`, and also
`P * P' = 1`: the multiplicity of the Hodge–Tate jump `u` at `γ` is the same for `r'` along
`L.comap c hφ` and for `r` along `L`. -/
lemma PadicPlaceEmbedding.jump_decompRep_comap
    (L : PadicPlaceEmbedding E A ℓ) (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x))
    (hS : S ∈ 𝓝 1) (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) (hP : P' * P = 1)
    (hP' : P * P' = 1) (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (u : ℤ) :
    jump (𝒥 := (L.comap c hφ).toOverGp) (decompRep r' (A.comap c.toRingHom)) γ u =
      jump (𝒥 := L.toOverGp) (decompRep r A) γ u := by
  -- `P` is an isomorphism from `decompRep (r ∘ φ)` to `decompRep r'` near `1`.
  let _ : PadicPlaceEmbedding E' (A.comap c.toRingHom) ℓ := L.comap c hφ
  let b := Pi.basisFun (PadicAlgCl ℓ) m
  have h_jump_r' : jump (decompRep r' (A.comap c.toRingHom)) γ u =
      jump (decompRep (r.comp φ) (A.comap c.toRingHom)) γ u :=
    jump_baseChange (φ := 1) _ b (b.map (toLin'OfInv hP hP'))
      (fun a ↦ (b.map_apply (toLin'OfInv hP hP') a).symm)
      (L.eventually_toLin'_decompRep c hφ hS h_comm)
  -- Jumps are defined near `1`, and `decompComap c hφ` carries the elements near `1` to those
  -- near `1`.
  have h_maps : hodgeTateMaps (𝒥 := (L.comap c hφ).toOverGp)
      (decompRep (r.comp φ) (A.comap c.toRingHom)) γ u = hodgeTateMaps (decompRep r A) γ u := by
    simp [hodgeTateMaps, ← L.map_nearOne_comap c hφ]
    -- the two sides agree once `decompComap c hφ` is unfolded
    rfl
  exact h_jump_r'.trans (LinearEquiv.finrank_eq (.ofEq _ _ h_maps))

/-- Let `φ : Gal(Ω/E') → Gal(Ω/E)` be conjugation by the automorphism `c` of `Ω`
(`φ g (c x) = c (g x)`), an open embedding. Let `P` have the left inverse `P'`, and let
`r' g * P = P * r (φ g)` for `g` in a neighbourhood `S` of `1`. If `r'` is of finite type at
`A.comap c`, then `r` is of finite type at `A`. -/
lemma isFiniteTypeAt_of_retract (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x))
    (hφ_open : IsOpenEmbedding φ) (hS : S ∈ 𝓝 1)
    (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) (hP : P' * P = 1)
    (h_finite : IsFiniteTypeAt r' (A.comap ↑c)) : IsFiniteTypeAt r A := by
  obtain ⟨h_inertia_r', h_potCrys_r'⟩ := h_finite
  refine ⟨fun hℓ ↦ ?_, ?_⟩
  · -- Away from `ℓ`: `r (φ g) = P' r'(g) P = 1` for `g` in `S` and in inertia near `1`.
    rw [← map_one φ, ← hφ_open.map_nhds_eq]
    refine (h_inertia_r' (valuation_comap_eq_one c hℓ)).mp (.mono hS fun g hg h_triv hI ↦ ?_)
    have h_r'_one : r' g = 1 := h_triv (mem_inertiaGroup_comap_of_apply_mem_inertiaGroup c hφ hI)
    refine Units.ext ?_
    calc (r (φ g)).val = P' * P * (r (φ g)).val := by rw [hP, Matrix.one_mul]
      _ = P' * ((r' g).val * P) := by rw [Matrix.mul_assoc, h_comm g hg]
      _ = 1 := by rw [h_r'_one, Units.val_one, Matrix.one_mul, hP]
  · -- Above `ℓ`: read `r'` along the local datum `L.comap c hφ` at `A.comap c`.
    intro L
    let _ : PadicPlaceEmbedding E' (A.comap ↑c) ℓ := L.comap c hφ
    exact L.isPotentiallyCrystalline_decompRep_of_comap c hφ hS h_comm hP h_potCrys_r'

/-- Let `φ`, `P`, `P'` and `S` be as in `New.GaloisRep.isFiniteTypeAt_of_retract`, without asking
`φ` to be open, let also `P * P' = 1`, and let `i : E → E'` satisfy `c (i x) = x` on `E`. If the
jumps of `r'` at `A.comap c` are related by `R` to `J` read on the restrictions `σ ∘ i`, then
the jumps of `r` at `A` are related by `R` to `J`. -/
lemma jumpsRelAt_of_retract [PadicIso ℓ] (i : E →+* E')
    (hi : ∀ x : E, c (algebraMap E' Ω (i x)) = algebraMap E Ω x)
    (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x)) (hS : S ∈ 𝓝 1)
    (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) (hP : P' * P = 1)
    (hP_right : P * P' = 1) {R : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ}
    (h_jumps : JumpsRelAt r' (A.comap ↑c) R (fun σ : E' →+* ℂ ↦ J (σ.comp i))) :
    JumpsRelAt r A R J := by
  -- Read the hypothesis along `L.comap c hφ`, whose embedding `e ∘ c` restricts along `i` to `e`.
  intro L γ g hg u
  let L' : PadicPlaceEmbedding E' (A.comap ↑c) ℓ := L.comap c hφ
  let ιg : PadicAlgCl ℓ →+* ℂ := RingHom.comp ιℓ.symm ((g⁻¹ : Gp ℓ) : PadicAlgCl ℓ →+* PadicAlgCl ℓ)
  have h_emb : ((L.e.comp ↑c).comp (algebraMap E' Ω)).comp i = L.e.comp (algebraMap E Ω) :=
    RingHom.ext fun x ↦ by simp [hi x]
  have h_r' : R ((J ((ιg.comp ((L.e.comp ↑c).comp (algebraMap E' Ω))).comp i)).count u)
      (jump (decompRep r' (A.comap ↑c)) γ u) := h_jumps (L := L') hg u
  have h_jump : jump (decompRep r' (A.comap ↑c)) γ u = jump (decompRep r A) γ u :=
    L.jump_decompRep_comap c hφ hS h_comm hP hP_right γ u
  rwa [RingHom.comp_assoc, h_emb, h_jump] at h_r'

/-- Let `φ`, `P`, `P'` and `S` be as in `New.GaloisRep.isFiniteTypeAt_of_retract`, without asking
`φ` to be open, and let `s ∈ S`. A polynomial `Q` that kills `s` for `r'` at `A.comap c` kills
`φ s` for `r` at `A`. -/
lemma polyKillsAt_of_retract (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x))
    (hS : S ∈ 𝓝 1) (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) (hP : P' * P = 1)
    {s : Gal(Ω/E')} (hs : s ∈ S) {Q : Polynomial (PadicAlgCl ℓ)}
    (h_kills : PolyKillsAt r' (A.comap ↑c) s Q) : PolyKillsAt r A (φ s) Q := by
  obtain ⟨h_kills_away, h_kills_above⟩ := h_kills
  refine ⟨fun hℓ ↦ ?_, ?_⟩
  · -- Away from `ℓ`: `Q (r (φ s)) = P' Q (r' s) P = 0`.
    have h_semiconj : P * Polynomial.aeval (r (φ s)).val Q = Polynomial.aeval (r' s).val Q * P :=
      aeval_semiconj (h_comm s hs).symm Q
    calc Polynomial.aeval (r (φ s)).val Q = P' * (P * Polynomial.aeval (r (φ s)).val Q) := by
          rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
      _ = 0 := by rw [h_semiconj, h_kills_away (valuation_comap_eq_one c hℓ), Matrix.zero_mul,
            Matrix.mul_zero]
  · -- Above `ℓ`: `Q` kills `s` on `r'` along `L.comap c hφ`, hence `φ s` on `r` along `L`.
    intro L hφs k hk
    let L' : PadicPlaceEmbedding E' (A.comap ↑c) ℓ := L.comap c hφ
    have hk' : IsWeilPair (L'.toGp ⟨s, (apply_mem_decompGroup_iff c hφ s).mp hφs⟩) k := hk
    exact L.isKilledBy_decompRep_of_comap c hφ hS h_comm hP hs hk' (h_kills_above hk')

end New.GaloisRep

/-- Let `c` be an automorphism of `Ω` that carries `i : E → E'` to the inclusion of `E`, and let
`φ : Gal(Ω/E') → Gal(Ω/E)` be conjugation by `c`, an open embedding. Let `P` have a left inverse
`P'` and intertwine `r ∘ φ` with `r'` on a neighbourhood `S` of `1`. Put `A' = c⁻¹ A`. Then: (a) if
`r'` is of finite type at `A'` (trivial on inertia near `1` if ℓ is a unit there, potentially
crystalline otherwise), so is `r` at `A`; (b) if also `P * P' = 1`, a relation `R` between the
multiplicities in `J` and those of the Hodge–Tate jumps passes from `r'` (with `J` read on the
restrictions `σ ∘ i` of the embeddings `σ` of `E'` in `ℂ`) to `r`; (c) a polynomial that kills
`s ∈ S` for `r'` at `A'` (`PolyKillsAt`) kills `φ s` for `r` at `A`.

This is the form in which the compatibility of Weil–Deligne representations and Hodge–Tate weights
with subrepresentations, restriction and conjugation is used; it goes from `r'` to `r` only. -/
lemma New.GaloisRep.local_clauses_of_retract {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E E' m m' : Type}
    [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {P : Matrix m' m (PadicAlgCl ℓ)}
    {P' : Matrix m m' (PadicAlgCl ℓ)} [Field E] [Algebra E Ω] [Field E'] [EmbeddedNumberField E']
    {r : GalRep ℓ E m} {r' : Gal(Ω/E') →* GL m' (PadicAlgCl ℓ)} {A : ClosurePlace} (c : Ω ≃+* Ω)
    (i : E →+* E') (hi : ∀ x : E, c (algebraMap E' Ω (i x)) = algebraMap E Ω x)
    {φ : Gal(Ω/E') →* Gal(Ω/E)} (hφ : ∀ (g : Gal(Ω/E')) (x : Ω), φ g (c x) = c (g x))
    (hφ_open : IsOpenEmbedding φ) {S : Set Gal(Ω/E')} (hS : S ∈ 𝓝 1)
    (h_comm : ∀ g ∈ S, (r' g).val * P = P * (r (φ g)).val) (hP : P' * P = 1) :
    -- (a)
    (IsFiniteTypeAt r' (A.comap ↑c) → IsFiniteTypeAt r A) ∧
    -- (b)
    (P * P' = 1 →
     ∀ {R : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ},
       JumpsRelAt r' (A.comap ↑c) R (fun σ : E' →+* ℂ ↦ J (σ.comp i)) →
       JumpsRelAt r A R J) ∧
    -- (c)
    ∀ s ∈ S, ∀ {Q : Polynomial (PadicAlgCl ℓ)},
      PolyKillsAt r' (A.comap ↑c) s Q → PolyKillsAt r A (φ s) Q :=
  ⟨isFiniteTypeAt_of_retract c hφ hφ_open hS h_comm hP,
    fun hP_right _ _ h_jumps ↦ jumpsRelAt_of_retract c i hi hφ hS h_comm hP hP_right h_jumps,
    fun _ hs _ h_kills ↦ polyKillsAt_of_retract c hφ hS h_comm hP hs h_kills⟩

end LocalTransfer
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.QuadraticRelation
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHReadable.New.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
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

/-- An element lies in `New.proIwahori` iff it lies in the parahoric `New.blockParahoric id` and
every diagonal entry is congruent to 1 modulo the maximal ideal. -/
lemma mem_proIwahori_iff_blockParahoric :
    g ∈ proIwahori ↔ g ∈ blockParahoric id ∧ ∀ i : Fin N, g i i ∈ {x : F | v (x - 1) < 1} :=
  and_assoc.symm

/-- Let `c` and `d` be level functions `ℕ → ℕ` (see `New.blockParahoric`), and let `g` lie in the
parahoric of level function `d`. Let `m = σ diag(t)`, with `σ` a permutation matrix. Suppose that
for all `a`, `b` either `g_{σa,σb} = 0` or
`log v(t_b) + [c(b) < c(a)] ≤ log v(t_a) + [d(σb) < d(σa)]`, where `log` gives the integer exponent
of a valuation. Then `m⁻¹ g m` lies in the parahoric of level function `c`. -/
lemma conj_monomial_mem_blockParahoric_of_mem (t : Fin N → Fˣ) (σ : Perm (Fin N))
    (hg : g ∈ blockParahoric d)
    (ht : ∀ a b : Fin N,
      g (σ a) (σ b) = 0 ∨
      log (v (t b).val) + (if c b < c a then 1 else 0) ≤
        log (v (t a).val) + if d (σ b) < d (σ a) then 1 else 0) :
    (permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) ∈ blockParahoric c := by
  set k : GL (Fin N) F := (permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t)
  have h_entry (a b : Fin N) : k a b = (t a).val⁻¹ * g (σ a) (σ b) * (t b).val := by
    simp [k, ← map_inv, mul_apply, symm_apply_eq, diagonal, mul_assoc]
  have h_det : k.val.det = g.val.det := det_units_conj' _ _
  simp only [mem_blockParahoric, mem_intGL_iff_det, h_entry, h_det, map_mul, map_inv₀] at hg ⊢
  obtain ⟨⟨hg_int, hg_det⟩, hg_below⟩ :
      ((∀ a b : Fin N, v (g a b) ≤ 1) ∧ v g.val.det = 1) ∧
        (∀ i j : Fin N, d j.val < d i.val → v (g i j) < 1) := hg
  refine ⟨⟨fun a b ↦ ?_, hg_det⟩, fun i j hij ↦ ?_⟩
  -- For a nonzero entry of `g` take `log` of its valuation, an integer that is `≤ 0`, or `≤ -1`
  -- if `d (σ b) < d (σ a)`, and add the inequality `ht`.
  · -- the entries of `k` are integral
    grind [Units.ne_zero, =_ log_le_log, =_ log_lt_log, map_eq_zero, log_mul, log_inv, mul_eq_zero,
      one_pos]
  · -- the entries `(i, j)` of `k` with `c j < c i` lie in the maximal ideal
    grind [Units.ne_zero, =_ log_le_log, =_ log_lt_log, map_eq_zero, log_mul, log_inv, mul_eq_zero,
      one_pos]

omit [Valued F ℤᵐ⁰] in
/-- The diagonal entries of `m⁻¹ g m`, for `m = σ diag(t)`, are those of `g`, permuted by `σ`; so
they lie in every set `S` that holds the diagonal entries of `g`. -/
lemma conj_monomial_apply_self_mem (t : Fin N → Fˣ) (σ : Perm (Fin N)) {S : Set F}
    (hgS : ∀ i : Fin N, g i i ∈ S) (i : Fin N) :
    ((permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) : GL (Fin N) F) i i ∈ S := by
  have h_entry (a b : Fin N) :
      ((permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) : GL (Fin N) F) a b =
        (t a).val⁻¹ * g (σ a) (σ b) * (t b).val := by
    simp [← map_inv, mul_apply, symm_apply_eq, diagonal, mul_assoc]
  rw [h_entry, mul_right_comm, inv_mul_cancel₀ (t i).ne_zero, one_mul]
  exact hgS (σ i)

/-- Let `g` lie in the parahoric of level function `d`, with diagonal entries in `S`, and let
`m = σ diag(t)` satisfy the condition of `New.conj_monomial_mem_blockParahoric_of_mem`. Then
`m⁻¹ g m` lies in the parahoric of level function `c`, with diagonal entries in `S`. -/
lemma conj_monomial_mem_blockParahoric (t : Fin N → Fˣ) (σ : Perm (Fin N)) (S : Set F)
    (hg : g ∈ blockParahoric d ∧ ∀ i : Fin N, g i i ∈ S)
    (ht : ∀ a b : Fin N,
      g (σ a) (σ b) = 0 ∨
      log (v (t b).val) + (if c b < c a then 1 else 0) ≤
        log (v (t a).val) + if d (σ b) < d (σ a) then 1 else 0) :
    (permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) ∈ blockParahoric c ∧
      ∀ i : Fin N, ((permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) : GL (Fin N) F) i i ∈ S :=
  ⟨conj_monomial_mem_blockParahoric_of_mem t σ hg.left ht,
    conj_monomial_apply_self_mem t σ hg.right⟩

/-- If `x` is fixed by `New.proIwahori` and `σ a < σ b`, then `ρ(σ⁻¹) x` is fixed by `1 + c E_ab`
for integral `c`. -/
lemma transvectionGL_apply_permGL_inv {h : a ≠ b} {σ : Perm (Fin N)}
    (hx : x ∈ levelSpace ρ.ρ proIwahori) (hσ : σ a < σ b) (c : F) (hc : v c ≤ 1) :
    ρ (transvectionGL h c) (ρ (permGL σ⁻¹) x) = ρ (permGL σ⁻¹) x := by
  -- Moved past the permutation, `transvectionGL h c` becomes an upper triangular element of
  -- `proIwahori`.
  have h_comm : transvectionGL h c * permGL σ⁻¹ = permGL σ⁻¹ * transvectionGL hσ.ne c := by
    simpa using (permGL_mul_transvectionGL σ⁻¹ hσ.ne c).symm
  have h_fix : ρ (transvectionGL hσ.ne c) x = x := by
    simpa using hx ⟨_, transvectionGL_mem_proIwahori hσ.ne (.inr ⟨hc, hσ⟩)⟩
  rw [← Module.End.mul_apply, ← map_mul ρ.ρ, h_comm, map_mul ρ.ρ, Module.End.mul_apply, h_fix]

/-! ### The quadratic relation -/

attribute [local simp] _root_.GRHReadable.New.swap_mul_transvectionGL
/-- For adjacent indices (`h : a ⋖ b`, that is `b = a + 1`) and `g` in `New.proIwahori` there is an
integral `c` such that the transposition of `a` and `b` conjugates `g (1 + c E_ab)` into
`New.proIwahori`. -/
lemma exists_swap_conj_mem_proIwahori (h : a ⋖ b) (hg : g ∈ proIwahori) :
    ∃ c : 𝒪[F],
      MulAut.conj (permGL (Equiv.swap a b)) (g * transvectionGL h.ne c.val) ∈ proIwahori := by
  -- Choose `c` so that the column operation `transvectionGL h.ne c` clears the entry `(a, b)`. As
  -- `a` and `b` are adjacent, this is the only entry that the swap moves from above the diagonal to
  -- below it.
  let c : F := -g a b / g a a
  have hc_int : v c ≤ 1 := by simp_all [c, v_diag_eq_one_of_mem_proIwahori, mem_proIwahori]
  have h_cleared : g * transvectionGL h.ne c ∈ proIwahori :=
    mul_mem hg (transvectionGL_mem_proIwahori _ (.inr ⟨hc_int, h.lt⟩))
  have h_conj_eq : MulAut.conj (permGL (Equiv.swap a b)) (g * transvectionGL h.ne c) =
      (permGL (swap a b) * diagGL 1)⁻¹ * (g * transvectionGL h.ne c) *
        (permGL (swap a b) * diagGL 1) := by simp [MulAut.conj_apply, ← map_inv]
  refine ⟨⟨c, hc_int⟩, ?_⟩
  rw [mem_proIwahori_iff_blockParahoric] at h_cleared
  rw [h_conj_eq, mem_proIwahori_iff_blockParahoric]
  refine conj_monomial_mem_blockParahoric 1 (swap a b) _ h_cleared ?_
  -- For `t = 1` the condition of `conj_monomial_mem_blockParahoric` asks only that the entry
  -- `(a, b)` vanish.
  have h_entry_zero : (g.val * transvection a b c) a b = 0 := by
    have h_aa_ne : g a a ≠ 0 := fun h_zero ↦ by
      simpa [h_zero] using v_diag_eq_one_of_mem_proIwahori hg a
    simp [mul_transvection_apply_same, c, h_aa_ne]
  obtain ⟨h_lt, h_adj⟩ := h
  -- Only the pair `(a, b)` is exchanged across the diagonal, and there the entry is `0`.
  suffices h_pairs : ∀ i j : Fin N, (g.val * transvection a b c) (swap a b i) (swap a b j) = 0 ∨
        ((if j < i then 1 else 0 : ℤ) ≤ if swap a b j < swap a b i then 1 else 0) by
    simpa using h_pairs
  grind [one_pos]

/-- If `v u = 1`, every entry of the diagonal torus element with `-u⁻¹` at `a`, `u` at `b` and `1`
elsewhere has valuation `1`. -/
lemma v_mulSingle_neg_inv_mul_mulSingle_eq_one {u : Fˣ} (hu : v u.val = 1) (i : Fin N) :
    v ((Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u : Fin N → Fˣ) i).val = 1 := by
  aesop (add simp Pi.mulSingle_apply)

/-- The quadratic relation. Let `b = a + 1`, let `s` be the transposition of `a` and `b`, `q` the
order of the residue field, and `φ` a linear map invariant under `New.proIwahori`. Let `x` be fixed
by all `1 + r E_ba` with `r` integral. Let `φ (ρ(d) x) = c` for every diagonal `d` with `-u⁻¹` at
`a`, `u` at `b` and `1` elsewhere, where `v u = 1`. Then
`q φ (s (mean of x over New.proIwahori)) = φ (s x) + (q - 1) c`. -/
lemma quadratic_relation [CompactSpace 𝒪[F]] [IsSmoothRep ρ.ρ]
    (hab : a ⋖ b) (c : W) (hφ : ∀ k ∈ proIwahori, ∀ z : ρ, φ (ρ k z) = φ z)
    (hx : ∀ r : F, v r ≤ 1 → ρ (transvectionGL hab.ne' r) x = x)
    (hc : ∀ u : Fˣ, v u.val = 1 →
      φ (ρ (diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) x) = c) :
    Nat.card 𝓀[F] • φ (ρ (permGL (Equiv.swap a b)) (compactMean ρ.ρ proIwahori x)) =
      φ (ρ (permGL (Equiv.swap a b)) x) + (Nat.card 𝓀[F] - 1) • c := by
  classical
  -- Let `y = ∑ r, ρ (transvectionGL hab.ne (f r)) x`, with `f r` running over lifts of the residue
  -- field, and `τ` the matrix of the transposition. The mean of `y` is `q` times that of `x`, and
  -- `φ (ρ τ (ρ g y))` is the right side for every `g ∈ proIwahori`.
  choose f hf using (residue_surjective : ∀ r : 𝓀[F], ∃ f : 𝒪[F], residue 𝒪[F] f = r)
  set τ : GL (Fin N) F := permGL (swap a b) with hτ
  have h_term {w : F} (hw : v w ≤ 1) :
      φ (ρ (τ * transvectionGL hab.ne w) x) = if v w < 1 then φ (ρ τ x) else c := by
    rcases hw.lt_or_eq with hw_lt | hw_eq
    · -- Moved to the left of `τ`, `transvectionGL hab.ne w` lies in `proIwahori`.
      rw [ite_eq_left hw_lt, hτ, permGL_mul_transvectionGL, map_mul ρ.ρ, Module.End.mul_apply]
      exact hφ _ (transvectionGL_mem_proIwahori _ (.inl hw_lt)) _
    · -- Factor `τ (1 + w E_ab) = (1 + w⁻¹ E_ab) d (1 + w⁻¹ E_ba)`: the left factor lies in
      -- `proIwahori`, the right one fixes `x`, and `φ (ρ d x) = c`.
      have hw_unit : IsUnit w := isUnit_iff_ne_zero.mpr fun hw_zero ↦ by simp [hw_zero] at hw_eq
      lift w to Fˣ using hw_unit
      have hw_inv : v w.val⁻¹ ≤ 1 := by simp [hw_eq]
      rw [ite_eq_right hw_eq.not_lt, hτ, swap_mul_transvectionGL hab.ne w]
      simp only [map_mul ρ.ρ, Module.End.mul_apply, hx _ hw_inv,
        hφ _ (transvectionGL_mem_proIwahori hab.ne (.inr ⟨hw_inv, hab.lt⟩))]
      exact hc w hw_eq
  have h_tv (p q : F) :
      transvectionGL hab.ne p * transvectionGL hab.ne q = transvectionGL hab.ne (p + q) :=
    Units.ext (transvection_mul_transvection_same _ _ hab.ne p q)
  let y : ρ := ∑ r, ρ (transvectionGL hab.ne (f r)) x
  -- Each summand of `y` has the mean of `x`, as the transvections lie in `proIwahori`.
  have h_mean_term (r : 𝓀[F]) :
      compactMean ρ.ρ proIwahori (ρ (transvectionGL hab.ne (f r)) x) =
        compactMean ρ.ρ proIwahori x :=
    compactMean_apply (transvectionGL_mem_proIwahori hab.ne (.inr ⟨(f r).prop, hab.lt⟩)) x
  have h_mean : compactMean ρ.ρ proIwahori y = Nat.card 𝓀[F] • compactMean ρ.ρ proIwahori x := by
    simp [y, h_mean_term]
  have h_const (g : GL (Fin N) F) (hg : g ∈ proIwahori) :
      φ (ρ τ (ρ g y)) = φ (ρ τ x) + (Nat.card 𝓀[F] - 1) • c := by
    -- Modulo `proIwahori` on the left, `τ * g` is `τ * transvectionGL hab.ne (-z)`, which shifts
    -- `f r` to `f r - z`.
    obtain ⟨z, hk⟩ : ∃ z : 𝒪[F],
        MulAut.conj (permGL (Equiv.swap a b)) (g * transvectionGL hab.ne z.val) ∈ proIwahori :=
      exists_swap_conj_mem_proIwahori hab hg
    have h_shift (r : 𝓀[F]) :
        φ (ρ (τ * g * transvectionGL hab.ne (f r).val) x) =
          φ (ρ (τ * transvectionGL hab.ne (f r - z).val) x) := by
      have h_prod : τ * g * transvectionGL hab.ne (f r).val =
          MulAut.conj (permGL (Equiv.swap a b)) (g * transvectionGL hab.ne z.val) *
            (τ * transvectionGL hab.ne (f r - z).val) := by
        simp [τ, MulAut.conj_apply, mul_assoc, h_tv]
      rw [h_prod, map_mul ρ.ρ, Module.End.mul_apply, hφ _ hk]
    have h_lt_iff (r : 𝓀[F]) : v (f r - z).val < 1 ↔ r = residue 𝒪[F] z := by
      rw [← residue_eq_zero_iff_valuation_lt_one, map_sub, hf, sub_eq_zero]
    calc
      _ = ∑ r, φ (ρ (τ * g * transvectionGL hab.ne (f r).val) x) := by simp [y]
      _ = ∑ r, if v (f r - z).val < 1 then φ (ρ τ x) else c :=
        sum_congr rfl fun r _ ↦ (h_shift r).trans (h_term (f r - z).prop)
      -- Exactly one `r`, the residue of `z`, has `v (f r - z) < 1`.
      _ = ∑ r, if r = residue 𝒪[F] z then φ (ρ τ x) else c :=
        sum_congr rfl fun r _ ↦ if_congr (h_lt_iff r) rfl rfl
      _ = _ := by simp [sum_ite, filter_ne', card_filter]
  simpa [h_mean] using map_compactMean_of_const (φ ∘ₗ ρ τ) h_const

end New

/-!
## Injectivity of some U_t, and invariance properties of exponents

Some `U_t` with `t` strictly dominant is injective. For an exponent, the mean over `New.proIwahori`
in its defining identity can be dropped in two cases: at diagonal matrices of units
(`New.IsExponent.apply_diagGL_unit`) and at certain monomial translates
(`New.IsExponent.apply_diagGL_apply_diagGL_mul_permGL`).
-/

section IwahoriInjective

open _root_.WithZero _root_.Valued _root_.GRHReadable.Finset _root_.Finset _root_.Equiv _root_.OrderDual

namespace New

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰]
  {N : ℕ} {ϖ : Fˣ} (ρ : Rep ℂ (GL (Fin N) F)) [IsSmoothRep ρ.ρ] (hϖ : v ϖ.val = exp (-1))

/-- A diagonal matrix whose entries are units of the ring of integers conjugates every element of
`New.proIwahori` into `New.proIwahori`. -/
lemma diagGL_conj_mem_proIwahori_of_v_eq_one {t : Fin N → Fˣ} {k : GL (Fin N) F}
    (hk : k ∈ proIwahori) (ht : ∀ i : Fin N, v (t i).val = 1) :
    diagGL t * k * (diagGL t)⁻¹ ∈ proIwahori := by
  -- All entries of `t` have the same valuation, so every matrix is block triangular for it.
  exact diagGL_conj_mem_proIwahori hk fun i j hij ↦ by simp [ht] at hij

/-- Let `F` have a uniformiser `ϖ` (`v ϖ = exp (-1)`) and let `ρ` be a smooth representation of
`GL_N(F)`. For dominant diagonal `t`, `U_t = iwahoriHeckeHom ρ t` acts on the vectors fixed by the
pro-`p` Iwahori subgroup `New.proIwahori`: it applies `ρ (diagGL t)` and then takes the mean
`compactMean` over `proIwahori`. There is a strictly dominant `t` (the valuations `v (t i)`, written
multiplicatively, strictly increase) such that `U_t` is injective. It is a case of the Moy–Prasad
and Morris injectivity of fixed vectors into the Jacquet module. -/
lemma exists_iwahoriHeckeHom_injective [CompactSpace 𝒪[F]] (hϖ : v ϖ.val = exp (-1)) :
    ∃ t : Fin N → Fˣ, ∃ h : StrictMono fun i : Fin N ↦ v (t i).val,
      Function.Injective (iwahoriHeckeHom ρ ⟨t, h.monotone⟩) := by
  -- Take `t = ∏ a, s a`, where `s a` is `ϖ⁻¹` from the index `a` on and `1` before it.
  let s (a : Fin N) : dominantTorus (n := Fin N) (F := F) :=
    ⟨fun i ↦ if a ≤ i then ϖ⁻¹ else 1, by
      simp +decide [dominantTorus, Monotone, apply_ite, ite_apply, hϖ]
      lia⟩
  have h_strict : StrictMono fun i : Fin N ↦ v ((∏ a, s a).val i).val := by
    simp [StrictMono, prod_ite, filter_ge_eq_Iic, s, hϖ]
  -- The `U` with zero kernel form a submonoid, so it is enough that each `U (s a)` has zero kernel.
  suffices h_ker :
      ∀ (a : Fin N) (x : levelSpace ρ.ρ proIwahori), iwahoriHeckeHom ρ (s a) x = 0 → x = 0 by
    have h_mem : (∏ a, s a) ∈ (nonZeroSMulDivisors (Module.End ℂ (levelSpace ρ.ρ proIwahori))
        (levelSpace ρ.ρ proIwahori)).comap (iwahoriHeckeHom ρ) := prod_mem fun a _ ↦ h_ker a
    exact ⟨(∏ a, s a).val, h_strict, (injective_iff_map_eq_zero _).mpr h_mem⟩
  intro a x hx
  -- A cyclic permutation makes `s a` an element `n` that normalises `proIwahori`, so `proIwahori`
  -- fixes `y`.
  have hN : NeZero N := a.neZero
  let n : GL (Fin N) F := permGL (finCycle a)⁻¹ * diagGL (s a)
  let y : ρ := ρ n x
  have h_conj (k : GL (Fin N) F) (hk : k ∈ proIwahori) : n⁻¹ * k * n ∈ proIwahori := by
    refine mem_proIwahori_iff_blockParahoric.mpr
      -- The torus element, the permutation and the set are inferred from the goal.
      (conj_monomial_mem_blockParahoric _ _ _ (mem_proIwahori_iff_blockParahoric.mp hk) ?_)
    -- The valuation condition is an inequality between indicator functions on `Fin N`, which
    -- holds for every pair of indices.
    suffices h_ind : ∀ i j : Fin N,
        ((if a ≤ j then 1 else 0) + if j < i then 1 else 0 : ℤ) ≤
          (if a ≤ i then 1 else 0) + if j - a < i - a then 1 else 0 by
      simpa [s, apply_ite Units.val, apply_ite v, apply_ite log, hϖ] using
        fun i j : Fin N ↦ Or.inr (h_ind i j)
    fin_omega
  have hy : y ∈ levelSpace ρ.ρ proIwahori := by
    simpa [y, Representation.inv_apply_eq_iff] using fun k hk ↦ x.prop ⟨_, h_conj k hk⟩
  -- `U (s a) x = 0` says that `P` holds for the inverse of the cycle.
  let φ : Module.End ℂ ρ := compactMean ρ.ρ proIwahori
  let P (σ : Perm (Fin N)) : Prop := φ (ρ (permGL σ⁻¹) y) = 0
  have hx_zero : compactMean ρ.ρ proIwahori (ρ (diagGL (s a)) x) = 0 := congrArg Subtype.val hx
  have h_start : P (finCycle a)⁻¹ := by simpa [P, φ, y, n] using hx_zero
  -- The quadratic relation, with `c = 0`, carries `P` across a transposition that removes an
  -- inversion.
  have h_swap (σ : Perm (Fin N)) (i j : Fin N) (hij : i ⋖ j) (hσ : σ j < σ i) (hP : P σ) :
      P (σ * swap i j) := by
    let z : ρ := ρ (permGL σ⁻¹) y
    let w : Module.End ℂ ρ := ρ (permGL (swap i j))
    have hz : φ z = 0 := hP
    -- a diagonal matrix of units normalises `proIwahori`, so `z` may be replaced by its mean
    have h_diag (t : Fin N → Fˣ) (ht : ∀ i : Fin N, v (t i).val = 1) : φ (ρ (diagGL t) z) = 0 :=
      calc
        _ = φ (ρ (diagGL t) (φ z)) :=
          (map_compactMean_of_factor (fun _ ↦ compactMean_apply) fun k hk ↦
            ⟨k, diagGL_conj_mem_proIwahori_of_v_eq_one hk ht, by simp⟩).symm
        _ = 0 := by simp [hz]
    have h_quad : Nat.card 𝓀[F] • φ (w (φ z)) = φ (w z) + (Nat.card 𝓀[F] - 1) • 0 :=
      quadratic_relation hij 0 (fun _ ↦ compactMean_apply) (transvectionGL_apply_permGL_inv hy hσ)
        fun u hu ↦ h_diag _ (v_mulSingle_neg_inv_mul_mulSingle_eq_one hu)
    -- the left side vanishes by `hz`, so the first term on the right does
    simpa [P, w, z, hz, ← map_inv] using h_quad.symm
  -- Sorting (`exists_antitone_of_swap`) ends at the monotone permutation `σ = 1`, where `P` says
  -- `y = 0`; and `ρ n` is injective.
  obtain ⟨σ, hP, h_anti⟩ := exists_antitone_of_swap toDual P ⟨_, h_start⟩ h_swap
  have hσ_one : σ = 1 := (Perm.monotone_iff σ).mp (antitone_toDual_comp_iff.mp h_anti)
  -- `y` is fixed by `proIwahori`, so it equals its mean, which vanishes by `P 1`.
  have hy_zero : y = 0 := by simpa [P, φ, hσ_one, compactMean_eq_self _ hy] using hP
  exact Subtype.ext ((map_eq_zero_iff (ρ.ρ n) (ρ.ρ.apply_bijective n).injective).mp hy_zero)

/-! ### Exponents -/

end New

end IwahoriInjective
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Duality.LineIntegration
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QZChar.instNonarchimedeanGroup _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TestOver.hasCoveringPoints _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingResidueField_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.Function end GRHReadable.Function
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

section AtSection

variable (Θ : Theory g)

namespace IdealFamily

variable {X : TestOver A ⥤ Type 1} (I : IdealFamily (ringOf (elementsProj X ⋙ 𝟭 (TestOver A))))
  (q : (g ⋙ X).sections)

/-- Let `I` be a family of ideals on the points of a functor `X` on tests, `q` a section of `X`
along `g`, `Θ` a theory along `g`, `φ : C' ⥤ C` a functor, `K` a theory along `φ ⋙ g`, and `b` a
class in the total Ext group from `φ ⋙ Θ.functor` to `K.functor`. Write `R` for the map
`y ↦ (y restricted along φ) · b` from classes with coefficients in `Θ.functor` to classes with
coefficients in `K.functor`. Then `R` commutes with `extendToZeros`: for a class `x` on
`(ℤ[X]/ℤ[I.topPoints])/ℓ` along `g`, the image under `R` of the extension of `x` for `Θ` and `q` is
the extension of `R x` for `K` and the restriction of `q` along `φ`. -/
lemma extendToZeros_naturality {C' : Type 1} [Category C'] (φ : C' ⥤ C) (K : Theory (φ ⋙ g))
    (b : TotalH (φ ⋙ Θ.functor) K.functor)
      (x : TotalH (g ⋙ abCoker (ℓ • 𝟙 (relFreeAb I.topPoints))) Θ.functor) :
    mapThenComp (restrictAlong φ) b (I.extendToZeros Θ q x) =
      I.extendToZeros K (φ.sectionsPrecomp q) (mapThenComp (restrictAlong φ) b x) := by
  -- Apply `zerosEquiv` to both sides: each becomes `R` of the pull-back of `x` along `q`, since
  -- `R` commutes with pull-backs and `zerosEquiv` is one.
  let q' : ((φ ⋙ g) ⋙ X).sections := φ.sectionsPrecomp q
  let R {N : AbFunctor C} : TotalH N Θ.functor →+ TotalH (φ ⋙ N) K.functor :=
    mapThenComp (restrictAlong φ) b
  have R_pullback {N N' : AbFunctor C} (f : N ⟶ N') (y : TotalH N' Θ.functor) :
      R (pullbackAlong f y) = pullbackAlong (φ.whiskerLeft f) (R y) :=
    mapThenComp_comp map_homClass
  have R_zerosEquiv :
      I.zerosEquiv K q' (R (I.extendToZeros Θ q x)) =
        R (I.zerosEquiv Θ q (I.extendToZeros Θ q x)) :=
    (R_pullback ((sectionLift g q).whiskerLeft I.constToZeros) (I.extendToZeros Θ q x)).symm
  have R_atSectionMod :
      pullbackAlong (I.atSectionMod q') (R x) = R (pullbackAlong (I.atSectionMod q) x) :=
    (R_pullback (I.atSectionMod q) x).symm
  have h_left :
      I.zerosEquiv K q' (R (I.extendToZeros Θ q x)) = R (pullbackAlong (I.atSectionMod q) x) :=
    R_zerosEquiv.trans (congrArg R (I.zerosEquiv_extendToZeros Θ q x))
  have h_right :
      I.zerosEquiv K q' (I.extendToZeros K q' (R x)) = R (pullbackAlong (I.atSectionMod q) x) :=
    (I.zerosEquiv_extendToZeros K q' (R x)).trans R_atSectionMod
  exact (I.zerosEquiv K q').injective (h_left.trans h_right.symm)

end IdealFamily

end AtSection

end MovingKernel

/-!
## Integration over the line and compared cohomology theories

`New.Variety.lerayHirsch θ` is the map `w ↦ ∑ Φ (w i) · θ i` for an exact functor `Φ`, here a
restriction, where x · y = `New.Variety.TotalH.comp x y` is the Yoneda product (x followed by y).
-/

section ComparedTheories

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.Fin _root_.GRHReadable.New.Variety.TotalH _root_.CategoryTheory.Functor.Elements _root_.Finsupp
open _root_.Function hiding comp comp_id id_comp
open _root_.GRHReadable.Function

set_option backward.isDefEq.respectTransparency false

/-! ### Compared theories and natural operations -/

end ComparedTheories

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicComparison.Duality.GoodPairs
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.CategoryTheory end GRHReadable.CategoryTheory
namespace GRHReadable.CategoryTheory.Subfunctor end GRHReadable.CategoryTheory.Subfunctor
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.New.Variety.TotalH end GRHReadable.New.Variety.TotalH
namespace GRHReadable.New.Variety.projLine end GRHReadable.New.Variety.projLine
namespace GRHReadable.New.Variety.relFreeAb end GRHReadable.New.Variety.relFreeAb
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Good pairs: excision, Thom retraction and Alexander duality for principal opens

Spaces are set-valued functors on the tests over `A` (`New.Variety.TestOver`, the full subcategory
of `A`-algebras satisfying `IsTest`). A pair `(Y, U)` is the functor
`New.Variety.relFreeAb U = ℤ[Y] / ℤ[U]`. The pair is good,
`New.Variety.ComparedTheory.IsFiniteLerayHirsch D`, if its cohomology with locally constant
`ℤ/ℓ`-coefficients is finite and compares bijectively with the theory `D`. Here
`New.Variety.offClosedFibre Y` is the part of `Y` on tests where the maximal ideal of `A` generates
the unit ideal.

* `New.Variety.ComparedTheory.isFiniteLerayHirsch_iff_of_locally_bijective`: excision along a map
  that is Zariski-locally bijective on pairs.
* `New.Variety.ComparedTheory.isFiniteLerayHirsch_of_prod_projLine`: goodness descends from the
  product with `(ℙ¹, ℙ¹ ∖ (0 : 1))`.
* `New.Variety.ComparedTheory.isFiniteLerayHirsch_principal_open`: principal opens of affine space
  inside `(ℙ¹)^d`, by Alexander duality.
* `New.Variety.ComparedTheory.isFiniteLerayHirsch_standard_etale`: standard étale charts, by two
  excisions.

Notions from other files:
* `New.Variety.projLine.unimodularRow`: homogeneous coordinates (1 + uv, v) of a point of P¹(B) with
  chosen representative (u, v); `New.Variety.projLine.affinePt x` is the point (x : 1).
* `New.Variety.ComparedTheory`: a theory along g with morphisms to its coefficient from the locally
  constant ℤ/ℓ-valued functions, such that it and `New.Variety.Theory.locallyConstant` satisfy the
  projective line formula.
* `New.Variety.IsZariskiLocallyTop ι U`: every point of `Y` lies in `U` after inverting some element
  outside any given maximal ideal, that is, `U` is all of `Y` Zariski-locally.

## Relation to the literature

Known result: Comparison of cohomology theories by duality, via a diagonal kernel on products of P¹.
This step is common to several comparison theorems. It concerns torsion coefficient theories in
which the projective line is computed. In these theories, a class supported on the diagonal of
(P¹)^d carries finiteness and comparison from the point to standard étale charts over affine space.
Sources for the theorems: SGA 4 XVI, SGA 4½ Finitude/Dualité; Faltings, Scholze primitive
comparison. The proof is in the spirit of Dold–Puppe dualisability.
-/

noncomputable section

namespace New.Variety

open _root_.GRHReadable.CategoryTheory _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.CommAlgCat _root_.GRHReadable.New.Variety.TotalH _root_.GRHReadable.New.Variety.projLine _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.CategoryTheory.Subfunctor _root_.CategoryTheory.Subfunctor _root_.GRHReadable.New.Variety.relFreeAb
open _root_.Polynomial hiding comp

set_option backward.isDefEq.respectTransparency false

variable {Γ : Type 1} [Category Γ] {ℓ d : ℕ} {A B R T : Type} [CommRing A]
  {g : Γ ⥤ TestOver A} [CommRing B] [CommRing R] {E Y : TestOver A ⥤ Type 1}
  {U V : Subfunctor Y} [CommRing T] [Algebra A T] (e : MvPolynomial (Fin d) A ≃ₐ[A] T)

/-! ### Points of the line, principal open sets and the ideal of their complement -/

/-- For e: A[X_1,…,X_d] ≅ T, the map from Spec T to (P¹)^d on tests over A sending ψ to the
points (ψ(e X_i) : 1). -/
def affineToLines : testSpec A T ⟶ ringOf (𝟭 _) ⋙ projLinePow (Fin d) where
  app _c := ↾fun ψ i ↦ affinePt (testSpec.asAlgHom ψ (e (.X i)))
  -- A ring map sends the point `(x : 1)` to the point `(f x : 1)`.
  naturality _ _ _ := congr(↾fun _ _ ↦ $(.symm (map_affinePt ..)))

/-- `affineToLines e` is a monomorphism: a point of Spec `T` is determined by its values at the
generators `e (X i)`. -/
instance instMonoFunctorFullSubcategoryCommAlgIsTestCarrierTypeAffineToLines : Mono (affineToLines e) :=
  mono_of_app_injective fun c ψ χ h_app_eq ↦ by
    -- Two points with the same image agree on the generators `e (X i)` of `T`.
    refine ULift.down_injective ((cancel_epi (CommAlgCat.isoMk e).hom).mp ?_)
    ext i
    exact affinePt_injective (congrFun h_app_eq i)

variable [InvertsPrime A ℓ] (D : ComparedTheory g)

/-- The part of `Y` on the tests in which the maximal ideal of `A` generates the unit ideal, that
is the part away from the special fibre. -/
abbrev offClosedFibre (Y : TestOver A ⥤ Type 1) : Subfunctor Y :=
  (IdealFamily.ofMaximalIdeal (A := A)).topLocus.preimage (toUnit Y)

end New.Variety

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.Kisin.PeriodMatrixBasis
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.Ainf end GRHReadable.New.Period.Ainf
namespace GRHReadable.New.Period.Amax end GRHReadable.New.Period.Amax
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Period matrices over a chart: lattice bases and existence for crystalline lattices

This file studies period matrices over a chart `c` (`New.Lift.Chart`). `A_inf ⊂ B⁺ = A_max[1/p]` are
the period rings `New.Period.Ainf`, `New.Period.BPlus`, and `amaxImage` is the image of `A_max` in
`B⁺`. A chart gives a subring `S` of `A_inf` with elements `z` and `E`. Here `E` is `ξ` times a
unit, and `ξ` generates the kernel of `θ`. `S_B` denotes `New.Lift.Chart.bicommutant`. Write
`μ = [ε] - 1` (`New.Period.mu`) and `τ = [ε^{1/p}] - 1` (`New.Period.tau`). Then `E τ` is `μ` times
a unit.

## Main definitions and results

* `New.Lift.Chart.IsPeriodMatrix`: period matrices `U` over `B⁺` of height `h`.
* `New.Lift.Chart.IsPeriodMatrix.exists_basis`: a basis `Q`, `Z` for `U`
  (`New.Lift.Chart.IsPeriodBasis`): the `x` over `A_inf` with `E ^ h x ∈ U S_B ^ d` are the `S`-span
  of the columns of a nonsingular matrix `Q`.
* `New.Lift.Chart.IsChartOf.exists_mem_bicommutant_of_fixed`: elements of `New.Period.Bmax` fixed by
  `Γ` come from `c.bicommutant`, an `S`-subalgebra of `New.Period.BPlus` in which `p` is invertible
  (defined as a commutant, `New.Lift.Chart.bicommutant`).
* `New.Lift.Chart.IsChartOf.exists_isPeriodMatrixOf`: if the Hodge–Tate jumps lie in `[-a, b]`, an
  invariant basis `M` gives the period matrix `(E τ) ^ a M` of height `a + b`
  (`New.Lift.Chart.IsPeriodMatrix`).

Notions from other files:
* `New.Period.mu`, `New.Period.tau`, `New.Period.xi`: The elements μ = [ε] − 1, τ = [ε^{1/p}] − 1
  and ξ = ∑_{i<p} [ε^{1/p}]^i of A_inf, with ξτ = μ; brackets denote Teichmüller lifts, and ε = (1,
  ζ_p, ζ_{p²}, …) is `New.Period.epsTilt`.
* `New.Lift.Chart.z`, `New.Lift.Chart.E`: For a chart, the images in S of X and of the series X^e
  A + p, A a unit of Λ[[X]]. Here Λ = `New.Lift.WittFq` = W(F_{p^f}).
* `New.Period.jump`: The multiplicity of an integer as a Hodge–Tate jump of ρ at an embedding.
* `New.Lift.Chart.IsChartOf`: The field of the chart contains the field fixed by the image of j:
  Γ → G_p: every g in G_p that fixes Λ pointwise and fixes θ(z) lies in the image of j.
* `New.Lift.Chart.extendToBPlus`: a chosen `S`-linear extension to `B⁺` of an `S`-linear map
  `A_inf → A_inf`; it maps `amaxImage` into itself.
* `New.Period.frobEnd`: the Frobenius endomorphism `φ` of the period rings.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

/-!
## Lifting the exponent and bases for period matrices

Denominators are bounded uniformly: first in `A_max`, then in `A_inf` by
`New.Period.exists_Ainf_eq_of_contraction`.
-/

section PeriodMatrixBasis

namespace New.Lift

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.Ainf _root_.GRHReadable.New.Period.BPlus _root_.Fintype _root_.RingHom _root_.GRHReadable.Function _root_.Function _root_.Algebra _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Period.Amax _root_.Fact _root_.GRHReadable.Ideal _root_.Ideal

variable {p : ℕ} [ThePrime p] {d : Type}
  (c : Chart) [Fintype d] [DecidableEq d]
  (U : Matrix d d BPlus) (h : ℕ) (v : Ainfˣ)

/-! ### Lifting the exponent -/

/-- If `x - 1` is not a unit of `A_inf` and `p ∤ m`, then `1 + x + ⋯ + x ^ (m - 1)` is a unit. -/
lemma isUnit_geom_sum {x : Ainf} {m : ℕ} (hx : ¬IsUnit (x - 1)) (hm : ¬p ∣ m) :
    IsUnit (∑ i ∈ Finset.range m, x ^ i) := by
  -- The sum is `m` modulo `x - 1`, and `A_inf` is `(x - 1)`-adically complete.
  have h_complete : IsAdicComplete (span {x - 1}) Ainf := isAdicComplete_span_singleton hx
  have hm_unit : IsUnit (m : Ainf) := by
    simp [Ainf.isUnit_iff_isUnit_constantCoeff, CharP.isUnit_natCast_iff (out : p.Prime), hm]
  have h_sum : x - 1 ∣ ∑ i ∈ .range m, x ^ i - m := by
    simpa using (Finset.range m).dvd_sum fun i _ ↦ sub_one_dvd_pow_sub_one x i
  exact isUnit_of_dvd_sub hm_unit h_sum

end New.Lift

end PeriodMatrixBasis

/-!
## Period matrices of crystalline lattices with bounded jumps

`ρ` is a representation of `Γ` on a free `ℤ_p`-module with basis `e` (matrices
`New.Period.repMatrix ρ e g`), `𝒥.toGp` maps `Γ` onto an open subgroup of `Gal(ℚ̄_p/ℚ_p)`, and `c`
is a chart for it (`hc : IsChartOf c 𝒥.toGp`). Here `Bmax = BPlus [1/μ]`, `BdRPlus ⊂ BdR` with
`t = tUnit`, `hodgeMatrix P k = P diag (t ^ k i)`, `hodgeFil s` is the filtration `t ^ s BdRPlus`,
and the prime `p` is fixed by the instance `[ThePrime p]`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.PadicHodge.RadiusLemma
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.isUnit_integer_iff_norm_eq_one _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.seriesToCp_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Ideal end GRHReadable.Ideal
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.BPlus end GRHReadable.New.Period.BPlus
namespace GRHReadable.PowerSeries end GRHReadable.PowerSeries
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

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Period.BPlus _root_.GRHReadable.Matrix _root_.Matrix _root_.Algebra _root_.GRHReadable.PowerSeries _root_.PowerSeries _root_.WittVector _root_.GRHReadable.Ideal _root_.Ideal _root_.GRHReadable.Function _root_.Function _root_.NeZero _root_.RingHom _root_.Algebra.RingHom _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {p : ℕ} [ThePrime p] {c : Chart} {d : Type} [Fintype d] [DecidableEq d] {t : Gp p}

/-- `E` divides `xi - p * b` for some `b` in `Ainf` (for `b = 0`, as `E` and `xi` are
associates). -/
lemma exists_E_dvd_xi_sub_p_mul : ∃ b : Ainf, c.E.val ∣ xi - p * b :=
  ⟨0, by simp [associated_E_xi, Associated.dvd]⟩

/-- The identity `n - v_p(n!) + 2 = (n + 1 - v_p((n + 1)!)) + v_p(n + 1) + 1` of `p`-adic
valuations, from `v_p((n + 1)!) = v_p(n + 1) + v_p(n!)` and `v_p((n + 1)!) ≤ n + 1`. -/
lemma sub_padicValNat_factorial_add_two_eq (n : ℕ) :
    n - padicValNat p n ! + 2 = n + 1 - padicValNat p (n + 1)! + padicValNat p (n + 1) + 1 := by
  grind [padicValNat_factorial_le, factorial, padicValNat.mul]

/-- If `tau` divides `E ^ h * a` in `BPlus`, for `a` in `Ainf`, then `tau` divides `a` in
`Ainf`. -/
lemma tau_dvd_of_dvd_E_pow_mul {h : ℕ} {a : Ainf}
    (h_dvd : ainfToBPlus tau ∣ ainfToBPlus (c.E ^ h * a)) : tau ∣ a :=
  c.dvd_of_dvd_E_pow_mul not_p_dvd_tau exists_tau_dvd_xi_sub_p_mul theta_tau_ne_zero h_dvd

/-- Let `c` be a chart with z = `c.z` and E = `c.E` (the image in A_inf of the series
X^e·(unit) + p, ξ times a unit), and let τ = [ε^{1/p}] − 1. If τ^m·z^n divides E^h·a in `BPlus`,
for a in `Ainf`, then τ^m·z^n divides a in `Ainf`. -/
lemma tau_pow_mul_z_pow_dvd_of_dvd_E_pow_mul {m n h : ℕ} {a : Ainf}
    (h_dvd : ainfToBPlus (tau ^ m * c.z ^ n) ∣ ainfToBPlus (c.E ^ h * a)) :
    tau ^ m * c.z ^ n ∣ a := by
  -- Remove the factors `tau` one at a time, cancel `tau ^ m` in the domain `BPlus`, and remove
  -- the factors `c.z` one at a time.
  obtain ⟨b, rfl⟩ : tau ^ m ∣ a := by
    refine pow_dvd_of_map (T := fun x ↦ ainfToBPlus (c.E ^ h * x)) (ϖ := ainfToBPlus tau)
      ?_ ?_ (fun _ ↦ tau_dvd_of_dvd_E_pow_mul) ?_
    · simp [mul_left_comm]
    · simp
    · rw [← map_pow]
      exact (map_dvd ainfToBPlus (dvd_mul_right _ _)).trans h_dvd
  refine mul_dvd_mul_left _ (pow_dvd_of_map (T := fun x ↦ ainfToBPlus (c.E ^ h * x))
    (ϖ := ainfToBPlus c.z) ?_ ?_ (fun _ ↦ c.z_dvd_of_dvd_E_pow_mul) ?_)
  · simp [mul_left_comm]
  · simp [ne_zero_of_map c.theta_z_ne_zero]
  · simpa [mul_left_comm, mul_dvd_mul_iff_left, -isUnit_map_iff] using h_dvd

/-- If `tau * z ^ n` divides `E ^ h * a` in `BPlus`, for `a` in `Ainf`, then it divides `a`
in `Ainf`. -/
lemma tau_mul_z_pow_dvd_of_dvd_E_pow_mul {n h : ℕ} {a : Ainf}
    (h_dvd : ainfToBPlus (tau * c.z ^ n) ∣ ainfToBPlus (c.E ^ h * a)) : tau * c.z ^ n ∣ a := by
  rw [← pow_one tau] at h_dvd ⊢
  exact tau_pow_mul_z_pow_dvd_of_dvd_E_pow_mul h_dvd

/-- `φ ^ l` on `BPlus` restricts on `S` to the Frobenius `c.φ ^ l` of the chart. -/
lemma frobEnd_pow_ainfToBPlus (l : ℕ) (s : c.S) :
    (frobEnd ^ l) (ainfToBPlus s.val) = ainfToBPlus ((c.φ ^ l) s).val := by
  rw [coe_phi_pow, coe_pow, iterate_frobEnd_algebraMap]

/-! ### The action of t and the radius lemma -/

/-- Let `c` be a chart with z = `c.z` and S_B = `c.bicommutant`, let τ = [ε^{1/p}] − 1, and let
t ∈ G_p fix Λ and θ(z) (`c.FixesThetaZ t`). Then τ·z divides t•y − y in `BPlus` for every y in
S_B. -/
lemma tau_mul_z_dvd_smul_sub (ht_fixes : c.FixesThetaZ t) {y : BPlus} (hy : y ∈ c.bicommutant) :
    ainfToBPlus (tau * c.z) ∣ t • y - y := by
  -- Write `t • y - y = z * b`; it remains to see `tau ∣ b`, which is tested by `θ ∘ φ ^ (i + 1)`.
  obtain ⟨b, hb⟩ : ainfToBPlus c.z ∣ t • y - y := c.z_dvd_sub ht_fixes.left hy
  have tau_dvd_b : ainfToBPlus tau ∣ b := by
    refine dvd_of_thetaBPlus_frobEnd_eq_zero b tau_dvd_of_theta_frobEnd fun i ↦ ?_
    -- Up to a power of `p`, `φ ^ (i + 1) y` lies in `S + E * S_B`; `θ` kills `E`, and `t` fixes
    -- `θ S`.
    have h_theta_eq_zero : thetaBPlus (frobEnd^[i + 1] (t • y - y)) = 0 := by
      -- Stated with `algebraMap`, the form that `hs` uses.
      obtain ⟨k, a, ha⟩ : ∃ k : ℕ, ∃ a : Amax, p ^ k * frobEnd^[i + 1] y = algebraMap _ BPlus a :=
        exists_p_pow_mul_eq_amax
      obtain ⟨s, v, -, hs⟩ :=
        c.exists_pow_mul_extendedCoord_eq_add c.E c.exists_E_dvd_xi_sub_p_mul a 1
      have h_iterate_mem : frobEnd^[i + 1] y ∈ c.bicommutant :=
        Set.MapsTo.iterate (fun _ ↦ c.frobEnd_mem_bicommutant) _ hy
      rw [← ha, map_p_pow_mul, c.extendedCoord_oneIndex_eq_self h_iterate_mem] at hs
      -- Apply `x ↦ θ (t • x - x)` to `p ^ (k + 1) * φ ^ (i + 1) y = s + E * v`.
      simpa [c.smul_theta_of_fixesThetaZ ht_fixes, NeZero.ne, theta_E, sub_eq_zero,
        ← Commute.iterate_right (smul_frobEnd t) _ _] using
          congrArg (fun x : BPlus ↦ thetaBPlus (t • x - x)) hs
    -- The factor `θ (φ ^ (i + 1) z)` is a power of `θ z ≠ 0`.
    have h_untilt : PreTilt.untilt c.varpiFlat ≠ 0 := by
      simpa [z_eq_teichmuller] using c.theta_z_ne_zero
    simpa [hb, z_eq_teichmuller, h_untilt] using h_theta_eq_zero
  grw [hb, map_mul, mul_comm, tau_dvd_b]

/-- Truncation of a power series at order `D`, evaluated at `X = z ^ N / p ^ 2`: after clearing the
denominator `p ^ (2 * D)` the truncation lies in `S` and the tail is a multiple of `z ^ (N * D)`. -/
lemma exists_p_pow_mul_ev_eq_add_z_pow_mul {N : ℕ} {ev : c.S⟦X⟧ →ₐ[c.S] BPlus}
    (hX : ainfToBPlus c.z ^ N = p ^ 2 * ev X) (D : ℕ) (G : c.S⟦X⟧) :
    ∃ s : c.S, ∃ G' : c.S⟦X⟧,
      p ^ (2 * D) * ev G = ainfToBPlus s + ainfToBPlus c.z ^ (N * D) * ev G' := by
  induction D with
  | zero => exact ⟨0, G, by simp⟩
  | succ D ih =>
    -- Move the constant term of `G'` into `s`; the factor `p ^ 2` turns `ev X` into `z ^ N`.
    obtain ⟨s, G', hs⟩ := ih
    refine ⟨p ^ 2 * (s + constantCoeff G' * c.z ^ (N * D)), .mk fun i ↦ coeff (i + 1) G', ?_⟩
    rw [G'.eq_X_mul_shift_add_const] at hs
    linear_combination (norm :=
      (simp [pow_mul, hX, C_eq_algebraMap, Subalgebra.algebraMap_def, sub_eq_zero]
       ring) ) p ^ 2 * hs

/-- Values of `ev` at `X = z ^ N / p ^ 2` are fixed by the projection onto `S_B`. -/
lemma extendedCoord_oneIndex_ev {N : ℕ} (hN : 0 < N) {ev : c.S⟦X⟧ →ₐ[c.S] BPlus}
    (hX : ainfToBPlus c.z ^ N = p ^ 2 * ev X) (G : c.S⟦X⟧) :
    c.extendedCoord c.oneIndex (ev G) = ev G := by
  -- The projection fixes the truncations, so the difference is divisible by every power of `z`.
  refine sub_eq_zero.mp (c.eq_zero_of_z_pow_dvd fun n ↦ ?_)
  obtain ⟨s, G', hs⟩ := exists_p_pow_mul_ev_eq_add_z_pow_mul hX n G
  grw [Nat.le_mul_of_pos_left n hN, ← (isUnit_p.pow (2 * n)).dvd_mul_left]
  simp [mul_sub, ← map_p_pow_mul, hs, _root_.dvd_sub, extendedCoord_oneIndex_eq_self, pow_mem,
    extendToBPlus_mul]

/-- Let `Z` be a matrix over `S_B` with `Z' * Z = E ^ h`. Then there are a matrix `B` over `BPlus`
whose entries are fixed by every `g` that fixes the constants Λ, and a matrix `W` over `S_B`, with
`B * Z = 1 + z • W`. -/
lemma exists_mul_eq_one_add_z_smul {Z Z' : Matrix d d BPlus} {h : ℕ}
    (hZ : ∀ i j : d, Z i j ∈ c.bicommutant) (hZ' : Z' * Z = c.E ^ h • 1) :
    ∃ B W : Matrix d d BPlus,
      (∀ g : Gp p, FixesLambda c.f g → ∀ i j : d, g • B i j = B i j) ∧
      (∀ i j : d, W i j ∈ c.bicommutant) ∧
      B * Z = 1 + ainfToBPlus c.z • W := by
  obtain ⟨u, hu, hup⟩ := c.exists_bicommutant_mul_p_eq_one
  obtain ⟨q, hq⟩ : c.z ∣ c.E ^ h - p ^ h := c.z_dvd_E_sub_p.trans (sub_dvd_pow_sub_pow _ _ h)
  have hu_fix (g : Gp p) : g • u = u := by
    simpa [mul_assoc, mul_eq_one_symm hup] using congrArg (g • · * u) hup
  -- `B` holds the constant terms of the `S_B`-components of `p⁻¹ ^ h Z'`.
  choose m w y hy h_dec using fun i j ↦
    (c.eventually_exists_pow_mul_eq_add_z_mul
      (c.extendedCoord_mem_bicommutant c.oneIndex (u ^ h * Z' i j))).exists
  let B : Matrix d d BPlus := of fun i j ↦ u ^ m i j * ainfToBPlus (algebraMap _ _ (w i j))
  let W : Matrix d d BPlus := (u ^ h * ainfToBPlus q) • 1 - (of fun i j ↦ u ^ m i j * y i j) * Z
  have hW_mem (i j : d) : W i j ∈ c.bicommutant := by
    simp (maxDischargeDepth := 5) [W, mul_apply, sub_mem, _root_.sum_mem, mul_mem, hu, hy, hZ,
      Matrix.one_apply, ite_mem, pow_mem]
  refine ⟨B, W, fun g hg i j ↦ ?_, hW_mem, ?_⟩
  · simp [B, hg, hu_fix]
  · -- Project `Z' Z = E ^ h` to `S_B`, multiply by `u ^ h`, and insert `hq` and `h_dec`.
    ext i j
    have h_proj :
        u ^ h * (c.extendedCoord c.oneIndex ((Z' * Z) i j) +
            ainfToBPlus (c.E ^ h - p ^ h : c.S) * row 1 i j) =
          u ^ h * (c.extendedCoord c.oneIndex ((c.E ^ h • (1 : Matrix d d BPlus)) i j) +
            ainfToBPlus (c.z * q : c.S) * row 1 i j) :=
      by rw [hZ', hq]
    linear_combination (norm :=
      (simp [B, W, mul_apply, ← sub_eq_of_eq_add (h_dec _ _), mul_sub, mul_add, ← mul_assoc,
         ← mul_pow, hup, mul_sum, hu, hZ, mul_comm (Z' _ _), smul_def (A := BPlus),
         mul_right_comm _ (Z _ _), pow_mem, extendToBPlus_mul, sub_mul, Matrix.one_apply,
       Subalgebra.algebraMap_def, ite_mem, extendedCoord_oneIndex_eq_self, sub_eq_zero]
       split
       · ring_nf
       · ring_nf) )
      h_proj

end New.Lift.Chart
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.Transfer.MarkedPairs
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instInfiniteSubtypeMemSubmonoidUnitary _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.Core.ideleAbs_det_map_toAdele _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Eigenline reflections of a separable matrix, and the term of the count at a marked triple

Invariance properties of the terms of the point count `New.Variety.countTerm`, a function on
GL_n(E)-orbits of triples (coset xK, rational matrix y, index μ of a root), the type
`MarkedTriple (levelGU n 𝔑) n`.

* `New.Variety.isReflection_markedReflection` and
  `New.Variety.exists_eq_markedReflection_iff_of_ratConj_eq` (bundled as
  `New.Variety.isReflection_markedReflection_and_exists_eq_iff`): for y with separable
  characteristic polynomial, the matrices `New.Variety.markedReflection y i` are reflections, and
  each reflection that commutes with y equals exactly one of them.
* `New.Variety.countTerm_mk`: the term of an orbit may be computed at any representative.
* `New.Variety.finsum_countTerm_eq_sum`: the weighted count as a finite sum over the support of the
  count of weight 1.

`New.Variety.IsReflection J` says J = u wᵀ - 1 with w · u = 2. `New.Variety.ratConj z` conjugates by
Φ_{v₀}(z), the image of z in GL_n(ℂ) under the fixed embedding Φ v₀ : E → ℂ used throughout.
`New.Variety.IsSignedFrame x J` says that x is a frame for a rational form whose signature is given
by J.

Notions from other files:
* `New.Variety.heckeAlgebra`: the Hecke algebra of level K(𝔑): the subalgebra of elements ∑ a_g [g]
  of ℂ[GL_n(𝔸_f)] that are supported on `GUPlus E n` and whose function ∑ a_g 1_{gK} is left
  K(𝔑)-invariant.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.toFinGL`: The diagonal embedding of GL_n(E) in GL_n of the finite adeles of E.
* `New.Variety.heckeCosetFn f`: for f = ∑ a_g [g] in the Hecke algebra, the function ∑ a_g 1_{gK} on
  the cosets of the level `K`.
* `New.Variety.eigenReflection ε y μ`: if `ε` holds, the matrix `New.Variety.markedReflection y μ`,
  a polynomial in Φ_{v₀}(y) that is `1` on the eigenline of the `μ`-th listed root of the
  characteristic polynomial and `-1` on the other eigenlines; if `ε` fails, the identity.

## Relation to the literature

Known; see `Lib.Shimura.Transfer.WeightOccurs` and `Lib.Shimura.TraceFormula.MarkedDefiniteSums` for
sources.
-/

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.Polynomial _root_.Lagrange _root_.MulAction _root_.Quotient _root_.MulAction.Quotient _root_.ConjAct

namespace New.Variety

variable {E n : Type}
  [Field E]
  [CMBase E]
  [Fintype n]
  [DecidableEq n]
  {x g : GL n (𝔸f E)}
  {ℓ : Matrix n n ℂ}
  {y : GL n E}
  {𝔑 : 𝓞 E}

/-- For y, z in GL_n(E), conjugating the eigenline reflection `New.Variety.eigenReflection` of y by
Φ_{v₀}(z) gives the eigenline reflection of zyz⁻¹. -/
lemma ratConj_eigenReflection {ε : Prop} {μ : n} (z : GL n E) :
    ratConj z (eigenReflection ε y μ) = eigenReflection ε (z * y * z⁻¹) μ := by
  simp [eigenReflection, ratConj, ← aeval_smul, units_smul_def, ← map_inv]

/-- The signature condition is unchanged when `x` is multiplied by a similitude `g` (an element of
`GU E n`) on the right, or by a rational `z` on the left with `ℓ` conjugated by `z`. -/
lemma isSignedFrame_mul_iff (z : GL n E) (hg_GU : g ∈ GU E n) :
    IsSignedFrame (x * g) ℓ ↔ IsSignedFrame (toFinGL z * x) (ratConj z ℓ) :=
  ⟨fun hx ↦ by simpa [mul_assoc] using hx.mul z (inv_mem hg_GU),
    fun hx ↦ by simpa [ratConj] using hx.mul z⁻¹ hg_GU⟩

/-- Under the permutation representation of a group `G` on `k[H]`, the coefficient of `g • v` at
`g • q` is the coefficient of `v` at `q`. -/
lemma _root_.GRHReadable.Representation.coeff_ofMulAction_smul {G H k : Type*} [Group G] [MulAction G H]
    [Semiring k] (g : G) (v : MonoidAlgebra k H) (q : H) :
    (Representation.ofMulAction k G H g v).coeff (g • q) = v.coeff q := by
  simp

end New.Variety
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Shimura.TraceFormula.DefiniteTrace
attribute [-instance] _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.CoordChange.map_vacElem _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.SiegelWeil.blockEmb_mem_Gamma_iff _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.Splitting.ActsOnFrame _root_.GRHReadable.New.Space.Splitting.adeleMatrix_radicalCentre _root_.GRHReadable.New.Space.Splitting.coord_mul_frame _root_.GRHReadable.New.Space.Splitting.coord_mul_frame_mul _root_.GRHReadable.New.Space.Splitting.radicalCentre_mem _root_.GRHReadable.New.Space.boxProd_vacElem _root_.GRHReadable.New.Space.finHeisenbergOp_vacElem _root_.GRHReadable.New.Space.firstMinimum_le_one _root_.GRHReadable.New.Space.height_pos _root_.GRHReadable.New.Space.heisenbergRep_left_rho _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.integrated_integrated _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.Space.projReal_eq_self_of_mem_finitePart _root_.GRHReadable.New.Space.projReal_vacElem _root_.GRHReadable.New.Space.semichar_ne_zero _root_.GRHReadable.New.Space.vacElem_mem_finitePart _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adeleNorm_adeleNorm _root_.GRHReadable.New.adelicSum_real_eq_realVec _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.latticeMeasure_stdLattice _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_eq_adeleMatrix_mulVec _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.stdForm_mul_stdForm_mul _root_.GRHReadable.New.stdLattice.norm_selfDualAddChar _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLattice.traceOneAdele_add_star _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Core end GRHReadable.New.Core
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Trace formula for algebraic forms, finiteness of signed frame classes, the definite side

This file gives a trace formula for a Hecke operator on a finite-dimensional space of algebraic
forms, computed from class representatives with weights. It also shows that only finitely many
double cosets GL_n(E) x (GU ∩ V), with V an open subgroup, contain a signed frame. These results
serve the definite side of the comparison of traces. There the trace of a regular Hecke element on
forms supported on definite frames is written as a sum over orbits of triples.

## Main definitions and results

* `New.trace_eq_weighted_sum`: the trace of the twisted Hecke operator `T` on a finite-dimensional
  space of algebraic forms, from representatives `r i` with weights `w i`.
* `New.Variety.finite_isSignedFrame_classes`: for an open subgroup V, only finitely many double
  cosets GL_n(E) x (GU ∩ V) contain a signed frame.
* `New.Variety.definiteForms`: the forms with values in a representation `ξ` of `GL n E` that
  are left `GL n E`-equivariant, vanish off the definite frames and are right invariant under the
  level.
* `New.Variety.definiteForms.rep`: the action of the Hecke algebra `New.Variety.heckeAlgebra` on it.
* `New.Variety.finite_definiteForms`, `New.Variety.finite_support_countTerm_definite`,
  `New.Variety.trace_definiteForms_eq_finsum_countTerm`: finite dimension, finite support and the
  trace formula.

Notions from other files:
* `New.levelSpace π K`: The vectors fixed by the subgroup `K` under the representation `π`; here
  `π` is `New.rightRegular`, the action of `G` on functions `G → W` by right translation.
* `New.Variety.GU`: The unitary similitudes: the `g ∈ GL_n(𝔸f E)` with `c • gᴴ g = ε • 1` for some
  rational `c > 0` and unit `ε` of `Ẑ`, that is, the frames of the forms `c • 1`.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.IsRegularHecke`: a(x⁻¹y⁻¹xK) ≠ 0 forces the characteristic polynomial of `y` to
  be separable.
* `New.Variety.IsNeat`: The level 𝔑 is neat: 𝔑 ≠ 0 and, whenever `x` is a signed frame with `ℓ` for
  some form (`New.Variety.IsSignedFrame`), every y in GL_n(E) with x⁻¹yx in `levelGU n 𝔑` that fixes
  ℓ under `New.Variety.ratConj` equals 1.

## Relation to the literature

Known; see `Lib.Shimura.TraceFormula.MarkedDefiniteSums` and
`Lib.Shimura.Uniformisation.AppellHumbert` for sources.
-/

noncomputable section

/-!
## Trace of a Hecke operator from weighted class representatives

The identity of a space `M` of equivariant forms is written as a weighted sum of maps that factor
through `W` by evaluation at representatives `r i`; the trace then moves over to `W`.
-/

section TraceFormula

open _root_.GRHReadable.Function _root_.Function _root_.LinearMap _root_.GRHReadable.New _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Variety

/-- Let `S g` be finite sets of elements of `Γ` with `γ ∈ S g ↔ g⁻¹ * (e γ * r) ∈ K`, empty for
`g ∈ D`. Then for every `v ∈ W` the function `g ↦ ∑ γ ∈ S g, ρ γ v` is equivariant along `e`
(it lies in `ρ.coindV e`), vanishes on `D` and is right `K`-invariant. -/
lemma New.pi_sum_apply_mem_coindV_inf_levelSpace {A G Γ W : Type*} [Field A] [Group G]
    [Group Γ] [AddCommGroup W] [Module A W] {e : Γ →* G} {ρ : Representation A Γ W}
    {K : Subgroup G} {D : Set G} (r : G) (S : G → Finset Γ)
    (h_mem_S : ∀ (g : G) (γ : Γ), γ ∈ S g ↔ g⁻¹ * (e γ * r) ∈ K) (h_empty : ∀ g ∈ D, S g = ∅)
    (v : W) :
    LinearMap.pi (fun g : G ↦ ∑ γ ∈ S g, ρ γ) v ∈
      ρ.coindV e ⊓ Submodule.pi D ⊥ ⊓ levelSpace (rightRegular A G W) K := by
  -- equivariance: multiplication by `γ⁻¹` matches `S (e γ * g)` with `S g`
  have equivariant (γ : Γ) (g : G) : ∑ δ ∈ S (e γ * g), ρ δ v = ∑ δ ∈ S g, ρ γ (ρ δ v) :=
    Finset.sum_equiv (.mulLeft γ⁻¹) (by simp [h_mem_S, mul_assoc]) (by simp)
  have invariant (k : K) (g : G) : S (g * k) = S g := by
    ext γ
    simp [h_mem_S, mul_assoc, mul_mem_cancel_left]
  refine ⟨⟨fun γ g ↦ ?_, fun g hg ↦ ?_⟩, fun k ↦ funext fun g ↦ ?_⟩
  · simpa using equivariant γ g
  · simp [h_empty g hg]
  · simp [invariant]

/-- The trace of one term of the trace formula `New.trace_eq_weighted_sum`. Let `J : W → M` be
linear with `ι (J v) g = ∑ γ ∈ S g, ρ γ v`, where `γ ∈ S g ↔ g⁻¹ * (e γ * r) ∈ K`; let `σ` be an
automorphism of `G` preserving `K`, and let `T` send `F` to the right translate of `s ∘ F ∘ σ⁻¹` by
the group ring element `a`. Then the trace of `T ∘ J ∘ (F ↦ F r) ∘ ι` on `M` is `∑ᶠ γ, cosetFn K a
(r⁻¹ * σ (e γ) * σ r) * trace (s * ρ γ)`. Here `cosetFn K a x` is the sum of the coefficients `a g`
over the `g` with `g K = x K`. -/
lemma New.trace_mul_comp_proj_comp_eq_finsum_cosetFn {A G Γ W M : Type*} [Field A]
    [Group G] [Group Γ] [AddCommGroup W] [Module A W] [Module.Finite A W] [AddCommGroup M]
    [Module A M] [Module.Finite A M] {e : Γ →* G} {ρ : Representation A Γ W} {K : Subgroup G}
    (ι : M →ₗ[A] G → W) (r : G) (S : G → Finset Γ)
    (h_mem_S : ∀ (g : G) (γ : Γ), γ ∈ S g ↔ g⁻¹ * (e γ * r) ∈ K)
    (σ : G ≃* G) (hσ : K.comap (σ : G →* G) = K)
    {s : Module.End A W} {a : MonoidAlgebra A G} {T : Module.End A M}
    (hT : ∀ ψ : M,
      ι (T ψ) = (rightRegular A G W).asAlgebraHom a fun g : G ↦ s (ι ψ (σ.symm g)))
    (J : W →ₗ[A] M) (ι_J : ∀ (v : W) (g : G), ι (J v) g = ∑ γ ∈ S g, ρ γ v) :
    trace A M (T * J ∘ₗ proj r ∘ₗ ι) =
      ∑ᶠ γ : Γ, cosetFn K a (r⁻¹ * σ (e γ) * σ r) * trace A W (s * ρ γ) := by
  classical
  -- Moved over to `W`, the map is `v ↦ ι (T (J v)) r`, which `hT` computes.
  let S' (g : G) : Finset Γ := S (σ.symm (r * g))
  have on_W :
      (proj r ∘ₗ ι) ∘ₗ T ∘ₗ J = ∑ g ∈ a.coeff.support, ∑ γ ∈ S' g, a.coeff g • (s * ρ γ) := by
    ext v
    simp [hT, ι_J, S', asAlgebraHom_eq_sum_support, smul_sum]
  -- `γ` occurs in `S' g` exactly for the `g` of one coset, as `σ` preserves `K`.
  have mem_S' (γ : Γ) (g : G) : γ ∈ S' g ↔ (g : G ⧸ K) = (r⁻¹ * σ (e γ) * σ r : G) := by
    rw [h_mem_S, ← hσ, Subgroup.mem_comap, hσ]
    simp [QuotientGroup.eq, mul_assoc]
  calc
    trace A M ((T ∘ₗ J) ∘ₗ proj r ∘ₗ ι) = trace A W ((proj r ∘ₗ ι) ∘ₗ T ∘ₗ J) :=
      trace_comp_comm' _ _
    _ = ∑ x ∈ a.coeff.support.sigma S', a.coeff x.fst * trace A W (s * ρ x.snd) := by
      simp [on_W, sum_sigma]
    _ = ∑ᶠ γ : Γ, cosetFn K a (r⁻¹ * σ (e γ) * σ r) * trace A W (s * ρ γ) := by
      -- group the pairs `(g, γ)` by `γ`
      rw [← finsum_sum_filter fun x ↦ x.snd]
      refine finsum_congr fun γ ↦ ?_
      simp +contextual [sum_filter, sum_sigma, mem_S', cosetFn, asAlgebraHom_eq_sum_support,
        sum_mul, Finsupp.single_apply]

/-- Let `ι` identify `M` with the `F : G → W` with `F (e γ * g) = ρ γ (F g)`, zero on `D` and right
`K`-invariant; `T` sends `F` to the right translate of `s ∘ F ∘ σ⁻¹` by `a`, and `σ` preserves `K`.
For points `r i` of `G` and weights `w i` such that `S i g = {γ | e γ * r i ∈ g K}` is empty on `D`
and `∑ i, w i * #(S i g) = 1` off `D`, `M` is finite-dimensional and `tr T` is the sum over `i` of
`w i * ∑ᶠ γ, cosetFn K a ((r i)⁻¹ * σ (e γ) * σ (r i)) * tr (s * ρ γ)`; `cosetFn` = `∑ a_g [gK]`. -/
lemma New.trace_eq_weighted_sum {A G Γ W M I : Type*} [Field A] [Group G] [Group Γ]
    [AddCommGroup W] [Module A W] [Module.Finite A W] [AddCommGroup M] [Module A M] [Fintype I]
    {e : Γ →* G} {ρ : Representation A Γ W} {K : Subgroup G} {D : Set G}
    (ι : M →ₗ[A] G → W) (hι_injective : Injective ι)
    (hι_range : ι.range = ρ.coindV e ⊓ Submodule.pi D ⊥ ⊓ levelSpace (rightRegular A G W) K)
    (r : I → G) (w : I → A) (S : I → G → Finset Γ)
    (h_mem_S : ∀ (i : I) (g : G) (γ : Γ), γ ∈ S i g ↔ g⁻¹ * (e γ * r i) ∈ K)
    (h_empty : ∀ g ∈ D, ∀ i : I, S i g = ∅)
    (h_count : ∀ g ∉ D, ∑ i : I, w i * #(S i g) = 1)
    (σ : G ≃* G) (hσ : K.comap (σ : G →* G) = K)
    {s : Module.End A W} {a : MonoidAlgebra A G} {T : Module.End A M}
    (hT : ∀ ψ : M,
      ι (T ψ) = (rightRegular A G W).asAlgebraHom a fun g : G ↦ s (ι ψ (σ.symm g))) :
    Module.Finite A M ∧
    trace A M T =
      ∑ i : I, w i *
        ∑ᶠ γ : Γ, cosetFn K a ((r i)⁻¹ * σ (e γ) * σ (r i)) * trace A W (s * ρ γ) := by
  classical
  -- For `v : W` the function `g ↦ ∑ γ ∈ S i g, ρ γ v` lies in `M`; call it `J i v`. The maps
  -- `ψ ↦ J i (ι ψ (r i))`, weighted by `w i`, add up to the identity of `M`. So `M` is a quotient
  -- of `I → W`, and the trace of `T` is a weighted sum of traces that can be moved over to `W`.
  have mem_range (i : I) (v : W) : pi (fun g ↦ ∑ γ ∈ S i g, ρ γ) v ∈ ι.range :=
    hι_range.ge (pi_sum_apply_mem_coindV_inf_levelSpace (r i) (S i) (h_mem_S i)
      (fun g hg ↦ h_empty g hg i) v)
  let J (i : I) : W →ₗ[A] M :=
    codRestrictOfInjective (pi fun g ↦ ∑ γ ∈ S i g, ρ γ) ι hι_injective (mem_range i)
  have ι_J (i : I) (v : W) (g : G) : ι (J i v) g = ∑ γ ∈ S i g, ρ γ v := by simp [J]
  have sum_J (ψ : M) : ∑ i, w i • J i (ι ψ (r i)) = ψ := by
    refine hι_injective (funext fun g ↦ ?_)
    obtain ⟨⟨equivariant, vanishes⟩, invariant⟩ := hι_range.le (mem_range_self ι ψ)
    -- Each `γ ∈ S i g` contributes `ρ γ (ι ψ (r i)) = ι ψ (e γ * r i) = ι ψ g`.
    have h_rho_apply_eq (i : I) (γ : Γ) (hγ : γ ∈ S i g) : ρ γ (ι ψ (r i)) = ι ψ g := by
      rw [← equivariant]
      -- right invariance under `k = g⁻¹ * (e γ * r i)`, evaluated at `g`
      simpa using congrFun (invariant ⟨g⁻¹ * (e γ * r i), (h_mem_S i g γ).mp hγ⟩) g
    calc
      ι (∑ i, w i • J i (ι ψ (r i))) g = (∑ i, w i * #(S i g)) • ι ψ g := by
        simp +contextual [ι_J, h_rho_apply_eq, sum_smul, mul_smul, Nat.cast_smul_eq_nsmul]
      _ = ι ψ g := by
        by_cases hg : g ∈ D
        · rw [show ι ψ g = 0 from vanishes g hg, smul_zero]
        · rw [h_count g hg, one_smul]
  have h_finite : Module.Finite A M :=
    .of_surjective (lsum A (fun _ : I ↦ W) A J) fun ψ ↦
      ⟨fun i ↦ w i • ι ψ (r i), by simpa using sum_J ψ⟩
  have T_eq : T = ∑ i, w i • (T * J i ∘ₗ proj (r i) ∘ₗ ι) := by
    ext ψ
    simpa using congrArg T (sum_J ψ).symm
  have trace_T : trace A M T = ∑ i, w i * trace A M (T * J i ∘ₗ proj (r i) ∘ₗ ι) := by
    conv_lhs => rw [T_eq]
    simp
  refine ⟨h_finite, trace_T.trans (sum_congr rfl fun i _ ↦ ?_)⟩
  rw [trace_mul_comp_proj_comp_eq_finsum_cosetFn ι (r i) (S i) (h_mem_S i) σ hσ hT (J i) (ι_J i)]

end TraceFormula

/-!
## Finiteness of double cosets carrying signed frames

An element `x` is a frame for a rational matrix β (`New.Variety.IsFrameFor`) if xᴴ β x is a unit of
Ẑ times the identity. `New.Variety.IsSignedFrame x ℓ` asks for such a β that is positive definite at
all infinite places other than the base place v₀ given by `CMBase E`, and such that β ℓ is positive
definite at v₀.
-/

section FiniteClasses

open _root_.GRHReadable.Matrix _root_.Matrix _root_.ComplexOrder _root_.QuotientGroup _root_.Units _root_.DoubleCoset _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Core

/-- An invertible self-adjoint complex matrix `B` is congruent to a unitary one: for
`a = √|B⁻¹|`, built by the continuous functional calculus, the matrix `aᴴ B a` is unitary. -/
lemma New.Variety.exists_star_mul_mul_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (B : GL n ℂ) (hB : IsSelfAdjoint B.val) :
    ∃ a : GL n ℂ, (star a * B * a).val ∈ unitary (Matrix n n ℂ) := by
  -- The spectrum of `B` is finite, real and misses `0`, so every function on it is continuous, and
  -- `aᴴ B a` is the function `x / |x| = ±1` of `B`.
  have h_sq_one : ∀ x ∈ spectrum ℝ B.val,
      star (√|x⁻¹| * x * √|x⁻¹|) * (√|x⁻¹| * x * √|x⁻¹|) = 1 := by
    grind [star_trivial, zero_notMem_spectrum]
  have h_root_ne_zero : ∀ x ∈ spectrum ℝ B.val, √|x⁻¹| ≠ 0 := by grind [zero_notMem_spectrum]
  let a : GL n ℂ := cfcUnits (fun x : ℝ ↦ √|x⁻¹|) B h_root_ne_zero
  -- `a` is self-adjoint, so `aᴴ B a` is the function `√|x⁻¹| * x * √|x⁻¹|` of `B`.
  have h_conj_eq : (star a * B * a).val = cfc (fun x : ℝ ↦ √|x⁻¹| * x * √|x⁻¹|) B.val := by
    simp [a, star_trivial, cfc_mul, cfc_id', ← cfc_star, finite_real_spectrum.continuousOn, hB]
  exact ⟨a, by rwa [h_conj_eq, cfc_unitary_iff _ B.val]⟩

/-- There is a compact set `B` of adelic matrices such that every frame `x` for an invertible
rational form `J` (that is, `xᴴ J x` is a unit of `Ẑ` times `1`) can be completed by archimedean
components `a` to an adelic matrix `g = (a, x)` whose Gram matrix `gᴴ J g` lies in `B`. -/
lemma New.Variety.exists_isCompact_gram_mkAdelicGL_mem (E n : Type) [Field E] [CMBase E]
    [Fintype n] [DecidableEq n] :
    ∃ B : Set (GL n (𝔸 E)), IsCompact B ∧
      ∀ (J : GL n E) (x : GL n (𝔸f E)), IsFrameFor J.val x →
        ∃ a : NumberField.InfinitePlace E → GL n ℂ,
          star (mkAdelicGL (a, x)) * .map toAdele J * mkAdelicGL (a, x) ∈ B := by
  -- `B` consists of the `g` such that `g` and `g⁻¹` have entries that are integral and of norm at
  -- most `1` at infinity.
  let box : Set (Matrix n n (𝔸 E)) :=
    (Metric.closedBall (0 : NumberField.InfinitePlace E → ℂ) 1 ×ˢ (Ô E : Set (𝔸f E))).matrix
  have h_box : IsCompact box := isCompact_closedBall_prod_integral.matrix
  refine ⟨embedProduct (Matrix n n (𝔸 E)) ⁻¹' (box ×ˢ (MulOpposite.op '' box)),
    isClosedEmbedding_embedProduct.isCompact_preimage
      (h_box.prod (h_box.image_of_continuous MulOpposite.op)), fun J x h_frame ↦ ?_⟩
  -- Choose `a` making `J` unitary. The Gram matrix is then unitary at infinity and a unit scalar
  -- at the finite places.
  have h_unitary (w : NumberField.InfinitePlace E) :
      ∃ a : GL n ℂ, star a.val * J.val.map (Φ w) * a.val ∈ unitary (Matrix n n ℂ) := by
    simpa using exists_star_mul_mul_mem_unitary (.map (Φ w) J) h_frame.isHermitian_map
  choose a ha using h_unitary
  obtain ⟨ν, hν⟩ : ∃ ν : (Ô ℚ)ˣ,
      x.valᴴ * J.val.map (algebraMap E (𝔸f E)) * x.val = finAdeleIncl ℚ E ν • 1 := h_frame
  have h_gram : star (mkAdelicGL (a, x)) * .map toAdele J * mkAdelicGL (a, x) =
      mkAdelicGL (fun w ↦ Unitary.toUnits ⟨_, ha w⟩,
        ν.map ((finAdeleIncl ℚ E).domRestrict (Ô ℚ)).toMonoidHom • 1) := by
    refine ext (matrix_ext_𝔸 (fun w ↦ ?_) ?_)
    · push_cast [Matrix.map_mul]
      rfl
    · push_cast [Matrix.map_mul]
      exact hν
  use a
  rw [h_gram]
  simp [box, matrix, ← map_inv, entry_norm_bound_of_unitary, ha, ite_mem,
    pi_norm_le_iff_of_nonneg, smul_def, Matrix.one_apply]

/-- If `r` and `y` are frames for the same rational form `β` and lie in one coset of `V`, then
`r` and `Y y`, for `Y` in `GL_n(E)`, lie in one double coset `GL_n(E) r (GU E n ⊓ V)`. -/
lemma New.Variety.doubleCoset_mk_eq_of_isFrameFor {E n : Type} [Field E] [CMBase E]
    [Fintype n] [DecidableEq n] {V : Subgroup (GL n (𝔸f E))} {β : Matrix n n E}
    {r y : GL n (𝔸f E)} (hr : IsFrameFor β r) (hy : IsFrameFor β y)
    (h_coset : (r : GL n (𝔸f E) ⧸ V) = (y : GL n (𝔸f E) ⧸ V)) (Y : GL n E) :
    DoubleCoset.mk toFinGL.range (GU E n ⊓ V) r =
      DoubleCoset.mk toFinGL.range (GU E n ⊓ V) (toFinGL Y * y) := by
  have h_GU : r⁻¹ * y ∈ GU E n := ⟨1, one_pos, hr.mul_iff.mp (by simpa using hy)⟩
  have h_V : r⁻¹ * y ∈ V := QuotientGroup.eq.mp h_coset
  exact (DoubleCoset.eq ..).mpr ⟨toFinGL Y, ⟨Y, rfl⟩, r⁻¹ * y, ⟨h_GU, h_V⟩, by simp [mul_assoc]⟩

end FiniteClasses

/-!
## Definite forms, their Hecke action and their trace

Conventions: `New.Variety.IsSignedFrame x 1` says that `x` is a frame for a rational form that is
positive definite at every infinite place (a definite frame).
-/

end
end GRHReadable
end


