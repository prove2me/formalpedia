-- Prove2me | Definitions.hex_fa.hex_13.Def_GRHReadableT090
-- name    : GRHReadableT090
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:28:22.532383+00:00
-- url     : https://prove2.me/theorems/fa13f3a9-d718-5611-8ca6-a7c62accbf42
-- title:
--   Definitions bundle GRHReadableT090 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 51 declarations of that development: 30 definitions, 1 instance and 20 theorems. The definitions and types are `GRHReadable.New.Selmer.affineAction`, `GRHReadable.New.TestFunction.indicator`, `GRHReadable.New.TestFunction.partialApply`, `GRHReadable.New.TestFunction.setIndicator`, `GRHReadable.New.atSplitContinuous`, `GRHReadable.New.blockDiagonalGroup`, `GRHReadable.New.blockLocus`, `GRHReadable.New.charpolyLocus`, `GRHReadable.New.columnSpace`, `GRHReadable.New.convIndicator`, `GRHReadable.New.doubleCosetSum`, `GRHReadable.New.firstColumnExponent`, `GRHReadable.New.hyperplaneStabilizer`, `GRHReadable.New.idOrConjInv`, `GRHReadable.New.instMulSemiringActionPadicAlgCl`, `GRHReadable.New.iwasawaSet`, `GRHReadable.New.liftMatrix`, `GRHReadable.New.lineElement`, `GRHReadable.New.lineHecke`, `GRHReadable.New.lineHeckeLower`, `GRHReadable.New.lineLower`, `GRHReadable.New.lineRaise`, `GRHReadable.New.lineStabilizer`, `GRHReadable.New.lineTranslate`, `GRHReadable.New.lowerCosetRep`, `GRHReadable.New.raiseCosetRep`, `GRHReadable.New.sphericalMean`, `GRHReadable.New.sphericalMeanElement`, `GRHReadable.New.stepTorus`, `GRHReadable.New.upperRightBlock`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.TraceFormula.CoprimeFactors`, `Lib.Adelic.TraceFormula.CuspidalType`, `Lib.Adelic.TraceFormula.FibreIntegral`, `Lib.Adelic.TraceFormula.LineStabiliser`, `Lib.Adelic.TraceFormula.Stretch`, `Lib.Adelic.TraceFormula.TestFunction`, `Lib.ClassField.GaloisCohomology.TameSelmerCocycles`, `Lib.ClassField.Global.CMSplittingCharacters`, `Lib.ClassField.LocalDuality.CrystallineDuality`, `Lib.GLn.SchurModule.GramMatrix`, `Lib.General.NumberTheory.PadicLimitsValuation`, `Lib.LocalGL.Iwahori.SortedExponents`.
--
--   **Imports.** It imports the bundles `GRHReadableT061`, `GRHReadableT062`, `GRHReadableT063`, `GRHReadableT065`, `GRHReadableT066` and `GRHReadableT075` of this split.
--
--   **Imported by** (directly, in this split): the bundle `GRHReadableT106`; the statement `GRHReadable.New.Period.IsPotentiallyCrystalline.card_pairingAnnihilator_mul_card_dvd`; the proofs of `GRHReadable.New.exists_sorted_isIwahoriEigen_of_diagGL_smul` and `GRHReadable.New.exists_sorted_of_detChar`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_b1.hex_73.Def_GRHReadableT061
import Definitions.hex_44.hex_21.Def_GRHReadableT062
import Definitions.hex_21.hex_fe.Def_GRHReadableT063
import Definitions.hex_36.hex_f4.Def_GRHReadableT065
import Definitions.hex_70.hex_95.Def_GRHReadableT066
import Definitions.hex_c9.hex_ca.Def_GRHReadableT075

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.TestFunction
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Test functions and the two local conditions of the comparison of traces

Test functions on a topological group, their translates, and the function `a ⋆ 1_K` of an element
`a` of the group algebra. On the finite adelic group the comparison of traces asks for two
conditions: the test function is cuspidal at a split place (`IsCuspidalAt`), and at a second place
the components of the elements of its support are integral with a simple eigenvalue zero modulo the
place. `HasSimpleZero` is this last property of one matrix over the completion at the place.

Notions from other files:
* `Gf E n`: the group of finite adelic points of the unitary group of the `n × n` identity matrix;
* `LocField w`, `LocInt w`, `ResField w`, `localIntGL n w`: the completion at a finite place `w`,
  its ring of integers, its residue field, and `GL_n` of that ring inside `GL_n` of the completion;
* `ofSplitPlace hw`: at a split place `w`, the map from `GL_n` of the completion at `w` to `Gf E n`;
* `radicalHom`: for an idempotent `ε`, the homomorphism `Y ↦ 1 + ε Y (1 - ε)` onto the unipotent
  radical of the parabolic subgroup that keeps the image of `ε`.

## Relation to the literature

Known; see `Lib.Adelic.TraceFormula.TraceComparison` for sources.
-/

open _root_.NumberField _root_.Polynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.IsLocalRing _root_.Multiplicative

namespace New

section Group

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- The characteristic function of a compact open subgroup. -/
noncomputable def TestFunction.indicator {K : Subgroup G} (hK_open : IsOpen (K : Set G))
    (hK_compact : IsCompact (K : Set G)) : TestFunction G :=
  ⟨Set.indicator K 1,
    (LocallyConstant.indicator 1 ⟨K.isClosed_of_isOpen hK_open, hK_open⟩).isLocallyConstant,
    HasCompactSupport.intro hK_compact fun _ hx ↦ Set.indicator_of_notMem hx _, Set.subset_univ _⟩

/-- The linear map `a ↦ a ⋆ 1_K` from the group algebra to the test functions, for a compact open
subgroup `K`: the group element `b` goes to the characteristic function of the coset `b K`. -/
noncomputable def convIndicator {K : Subgroup G} (hK_open : IsOpen (K : Set G))
    (hK_compact : IsCompact (K : Set G)) : MonoidAlgebra ℂ G →ₗ[ℂ] TestFunction G :=
  (Representation.asAlgebraHom (TestFunction.translate.comp (.inl G G))).toLinearMap.flip
    (TestFunction.indicator hK_open hK_compact)

/-- The representation of `G × G` on test functions by translation is smooth: each test function is
fixed by all translations near the identity. -/
instance instIsSmoothRepProdSubtypeForallComplexMemSubmoduleTestFunctionTranslateOfWeaklyLocallyCompactSpace [WeaklyLocallyCompactSpace G] : IsSmoothRep (TestFunction.translate (G := G)) := by
  refine ⟨fun f : TestFunction G ↦ ?_⟩
  have h_const : IsLocallyConstant fun (g : G × G) (x : G) ↦ f.1 (g.1⁻¹ * x * g.2) :=
    schwartzBruhat.isLocallyConstant_curry f.2 (fun (g : G × G) (x : G) ↦ g.1⁻¹ * x * g.2)
      (fun (g : G × G) (x : G) ↦ g.1 * (x * g.2⁻¹)) (fun g x ↦ by group)
  filter_upwards [h_const.eventually_eq 1] with g hg
  ext x
  simpa using congrFun hg x

end Group

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.FibreIntegral
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.TestFunction end GRHReadable.New.TestFunction
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Integration over the fibres of a conjugation map

A group `Γ` acts on a group `G` by conjugation through `j : Γ → G`. Let `X` be a slice of a closed
set `C ⊆ G` (`IsSlice`): the map `(g, y) ↦ g y g⁻¹` from `Γ × X` onto `C` is open in the sense of
`IsSlice.eventually_exists_conj_mem`, and its fibres are the orbits of a closed subgroup `H` of `Γ`.
The file proves two steps of the descent of invariant distributions from `C` to `X`.

* Step 1, images. Integration over the fibres takes a test function `Ψ` on `Γ × G` to a test
  function on `C`. A test function on `G` that extends it is an image of `Ψ` (`IsImage`), and one
  exists (`IsSlice.exists_isImage`).
* Step 2, Haar measure. An invariant distribution on `C` kills the image of `Ψ` as soon as the
  integrals of `Ψ (·, y)` over `Γ` vanish for all `y ∈ X`
  (`IsInvariantDistribution.eq_zero_of_isImage`).

Functions on `Γ × X` and on `C` are handled as restrictions of test functions on `Γ × G` and on `G`.

Notions from other files:
* `TestFunction G`: the locally constant functions of compact support from `G` to `ℂ`.
* `TestFunction.translate (a, b) f`: the test function `x ↦ f (a⁻¹ * x * b)`.
* `compactMean ρ L x`: the mean of the orbit of the vector `x` under a compact subgroup `L`.

## Relation to the literature

Known result: descent of invariant distributions to a slice, after Harish-Chandra.
-/

open _root_.GRHReadable.Set _root_.Set _root_.Topology _root_.Filter _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Pointwise

namespace New
/-! ### Conjugation of test functions -/

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group Γ] [TopologicalSpace Γ]

/-! ### Test functions on products and on closed subsets -/

section Space

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

variable [T2Space Y] [T2Space Z]

/-- The test function `z ↦ Ψ (y, z)`. -/
def TestFunction.partialApply (Ψ : TestFunction (Y × Z)) (y : Y) : TestFunction Z :=
  ⟨fun z : Z ↦ Ψ.1 (y, z),
    schwartzBruhat.comp Ψ.2 Prod.snd (fun _ ↦ rfl) (mapsTo_univ _ _) (by fun_prop) continuous_snd⟩

/-- The characteristic function of a compact open set. -/
noncomputable def TestFunction.setIndicator {V : Set Y} (hV_open : IsOpen V)
    (hV_compact : IsCompact V) : TestFunction Y :=
  ⟨V.indicator 1,
    (LocallyConstant.indicator 1 ⟨hV_compact.isClosed, hV_open⟩).isLocallyConstant,
    HasCompactSupport.intro hV_compact fun _ hy ↦ indicator_of_notMem hy _, subset_univ _⟩

end Space

/-! ### Invariant distributions -/
open _root_.GRHReadable.New.TestFunction

/-! ### Uniqueness of Haar measure, with a parameter (for Step 2) -/

/-! ### Step 1: slices and images -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.CoprimeFactors
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDiscreteTopologySubtypeGfMemSubgroupΓf _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.TestFunction end GRHReadable.New.TestFunction
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Coprime factors

Let `w` be a split place, `A, B` coprime non-units of `E_w[X]`, and `C` the set of elements of the
finite adelic group `Gf E n` with characteristic polynomial `A B` at `w`. An invariant distribution
`I` on `C` kills every test function `φ` that is cuspidal at `w` (`eq_zero_of_coprime_factors`).

Let `H` be the block diagonal subgroup of `GL_n(E_w)` with blocks of sizes `deg A` and `deg B`, `N`
the group of the unipotent matrices `1 + z` with `z` an upper right block, and `X ⊆ C` the set of
the `y` whose component `y_w` is block diagonal, with `A, B` as characteristic polynomials of the
blocks up to scalars. First `φ` is replaced by the mean of its conjugates under `GL_n(O_w)`.

* Step 1, images. The projection onto the kernel of `A(y_w)` along the kernel of `B(y_w)` is a fixed
  polynomial in `y_w` for `y ∈ C`. So `X` is a slice of `C` for `H` (`isSlice_blockLocus`), and test
  functions `Ψ` on `GL_n(E_w) × X` can be integrated over the fibres of `(g, y) ↦ g y g⁻¹`.
* Step 2. If the integrals of `Ψ (·, y)` vanish, then `I` kills the image of `Ψ`. This is
  `IsInvariantDistribution.eq_zero_of_isImage`, proved for any slice.
* Step 3, the choice of `Ψ`. Put `Ψ (g, y) = φ (g y g⁻¹)` for `g` in `U = GL_n(O_w) N` and `0`
  otherwise. This is the restriction to `GL_n(E_w) × X` of a test function on `GL_n(E_w) × Gf E n`
  (`exists_testFunction_eq_indicator`), its image is `φ` times the volume of `H ∩ GL_n(O_w)`
  (`isImage_blockLocus_smul`), and its integrals over `GL_n(E_w)` vanish because the conjugates of
  `y ∈ X` under `N` fill the coset `y N` (`integral_indicator_iwasawaSet_eq_zero`).

Notions from other files:
* `upperBlocks ε` is the set of the upper right blocks, the matrices `z` with `ε z = z` and
  `z ε = 0`.
* `radicalHom hε Y` is `1 + ε Y (1 - ε)`, an element of the unipotent radical that belongs to the
  idempotent `ε`; `coordProjector T` is the projector on the coordinates in `T`.
* `intGL n O` is `GL_n(O)`, and `localIntGL n w` is `GL_n(O_w)`. A `TestFunction` on a space is a
  locally constant function to `ℂ` with compact support; `φ.1` is the function itself.
* `IsSlice j H C X`, for a continuous homomorphism `j` of `Γ` into a group, says that
  `(g, y) ↦ j g * y * (j g)⁻¹` takes `Γ × X` onto the closed set `C`, has local sections, and has
  the orbits of `H` as fibres; `IsImage j ν X Ψ f` says that `f` is the integral of `Ψ` over the
  fibres.

## Relation to the literature

Part of a known result: in a simple trace formula with a cuspidal test function the terms that are
not elliptic vanish (Deligne and Kazhdan). The proof here is a descent of invariant distributions to
the block diagonal subgroup.
-/

open _root_.NumberField _root_.Polynomial _root_.GRHReadable.Matrix _root_.Matrix _root_.Topology _root_.Filter _root_.Pointwise _root_.Multiplicative _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

namespace New

/-! ### The block diagonal group and the radical of an idempotent -/

section Levi

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k] {ε : Matrix n n k} {O : Subring k}

variable (ε) in
/-- The invertible matrices that commute with `ε`: for an idempotent `ε`, the block diagonal group
of the decomposition into the image and the kernel of `ε`. -/
def blockDiagonalGroup : Subgroup (GL n k) where
  carrier := {h : GL n k | Commute h.1 ε}
  one_mem' := Commute.one_left ε
  mul_mem' ha hb := Commute.mul_left ha hb
  inv_mem' ha := Commute.units_inv_left ha

/-- The set `GL_n(O) N`, with `N` the radical of the idempotent `ε`. -/
def iwasawaSet (hε : IsIdempotentElem ε) (O : Subring k) : Set (GL n k) :=
  (intGL n O : Set (GL n k)) * ((radicalHom hε).range : Set (GL n k))

end Levi

/-! ### The Iwasawa decomposition and the projection of a coprime factorisation -/

section ColumnSpace

variable {n k : Type} [Fintype n] [DecidableEq n] [CommRing k] {a b : Matrix n n k}

/-- The matrices whose columns lie in the image of `a`. This set stands for the image of `a`, and
`GL n k` acts on such sets by left multiplication. -/
def columnSpace (a : Matrix n n k) : Set (Matrix n n k) := Set.range fun M : Matrix n n k ↦ a * M

end ColumnSpace

/-! ### Step 1: the block diagonal elements form a slice -/

section Place

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E} (hw : w.IsSplit)

open _root_.GRHReadable.New.TestFunction

/-- The embedding of `GL_n(E_w)` into `Gf E n` at the split place `w`, as a continuous
homomorphism. -/
noncomputable def atSplitContinuous : GL n (LocField w) →ₜ* Gf E n :=
  ⟨ofSplitPlace hw, continuous_ofSplitPlace hw⟩

variable (n) in
/-- The elements of `Gf E n` whose component at `w` has characteristic polynomial `P`. -/
def charpolyLocus (P : (LocField w)[X]) : Set (Gf E n) :=
  {y : Gf E n | (y.atPlace w : Matrix n n (LocField w)).charpoly = P}

variable (n) in
/-- The elements `y` with characteristic polynomial `P` at `w` and `p(y_w) = ε`. If `p(y_w)` is the
projection that belongs to a coprime factorisation of `P` and `ε` is a coordinate projector, these
are the `y` for which `y_w` is block diagonal and the two blocks have the two factors as their
characteristic polynomials, up to scalars. -/
def blockLocus (P p : (LocField w)[X]) (ε : Matrix n n (LocField w)) : Set (Gf E n) :=
  {y ∈ charpolyLocus n P | aeval (y.atPlace w).1 p = ε}

/-! ### Step 3: the choice of the function `Ψ` -/

/-! ### The three steps together -/

end Place

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.CuspidalType
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# An irreducible label in a tuple gives a cuspidal test function

Green's class function of a monic irreducible polynomial is cuspidal: over a finite field, it has
mean zero on the unipotent radical of every proper parabolic subgroup of `GL_n` that is cut out by
coordinates. If the polynomial is a label of degree `n` (so its constant term is nonzero), it
follows that the coefficients of its idempotent have sum zero over each coset of such a radical.
Inflated to the finite adelic group, the idempotent of a tuple of polynomials, one of which is an
irreducible label, gives a test function that is cuspidal at the place of that member.

Notions from other files:
* `labelChar θ c` is the class function of Green that belongs to the polynomial `c` and the
  multiplicative character `θ`, here always the chosen `faithfulChar k`; `labelIdem n c`
  is its idempotent in the group algebra of `GL_n`, and `tupleIdem n c` the tensor product of these.
* `radicalHom` at the projector `p` on a set `T` of coordinates sends `Z` to the element
  `1 + p Z (1-p)` of the unipotent radical of the parabolic subgroup of `T`. Sums over the radical
  are taken over all matrices `Z`, so that every element is counted equally often.
* `levelOf w ⊥` is the kernel of the reduction `stdLevel.reduceFamily w` of `stdLevel E n`, the
  maximal compact subgroup of the finite adelic unitary group `Gf E n`, at the places `w i`;
  `liftResidue` is a section of that reduction.
* `convIndicator _ _ a` is the convolution of `a` with the indicator of an open compact subgroup,
  and `IsCuspidalAt _ φ` says that all translates of `φ` have sum zero over the cosets of the proper
  radicals at a split place.

## Relation to the literature

The finite-field input is part of Green's theory of the characters of `GL_n(F_q)`; see
`Lib.LocalGL.Green.TauFunctions`.
-/

open _root_.NumberField _root_.MonoidAlgebra _root_.GRHReadable.Matrix _root_.Matrix _root_.Multiplicative _root_.GRHReadable.Finset _root_.Finset _root_.Polynomial

namespace New

section FiniteField

variable {n k : Type} [Fintype n] [DecidableEq n] [Field k] [Finite k]

/-- For a set `T` of coordinates, the block of a matrix with rows in `T` and columns outside `T`,
as a linear map. -/
noncomputable def upperRightBlock (T : Finset n) :
    Matrix n n k →+ (({i // i ∉ T} → k) →ₗ[k] ({i // ¬i ∉ T} → k)) :=
  AddMonoidHom.mk' (fun Z : Matrix n n k ↦ toLin' (Z.submatrix Subtype.val Subtype.val))
    fun Y Z : Matrix n n k ↦ by simp [submatrix_add]

end FiniteField

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.LineStabiliser
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.idem_univ _root_.GRHReadable.New.Space.projOn_integrated _root_.GRHReadable.New.Space.projOn_rho _root_.GRHReadable.New.Space.projOn_vacElem _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.artinMap_locIdele _root_.GRHReadable.New.boxIndicator_apply _root_.GRHReadable.New.coe_levelAction_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.evalPlaces_adeleOfLocal _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.star_evalPlaces _root_.GRHReadable.New.star_mem_placesDividing _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Variety end GRHReadable.New.Variety
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The stabiliser of a line at a finite place

Let `w` be a finite place of the number field `E`, with local field `LocField w` (the `E_w` of
`GL_n(E_w)`), valuation `v`, ring of integers `𝒪`, uniformiser `ϖ` and residue field of `q`
elements. In the formulas, `n` also stands for the cardinality of the index type `n`, and the
exponent `n - 2` is an integer. Let `J_line ⊂ GL_n(𝒪)` be the stabiliser of the line of a basis
vector `e_i` modulo `w`. We write `diag (ϖ, 1, …, 1)` for the diagonal matrix with `ϖ` at the index
`i` and `1` elsewhere. Let `T⁺`, `T⁻` be the operators of the double cosets of this matrix and of
its inverse, and let `e_sph` be the mean over chosen lifts to `GL_n(𝒪)` of the elements of `GL_n` of
the residue field, which on vectors fixed by the kernel of the reduction modulo `w` is the mean over
`GL_n(𝒪)`. On the vectors fixed by `J_line`, `T⁻` is the adjoint of `T⁺` in a unitary representation
(`inner_lineRaise`), and `T⁺ T⁻ = q ^ (n - 2) (1 + (q ^ n - 1) e_sph)` (`lineRaise_lineLower`). The
positive powers of `lineHecke`, the element of the group algebra that acts as `T⁺`, are supported on
integral matrices whose characteristic polynomial has the simple root `0` modulo `w`
(`lineHecke_pow_mem_spanOn`).

Notions from other files:
* `localIntGL n w` is `GL_n(𝒪)`, and `reduceGL` is its reduction to `GL_n` of the residue field
  `ResField w`.
* `parabolic lev` is the subgroup of invertible matrices that are block upper triangular for the
  level function `lev`.
* `levelSpace ρ J` is the space of vectors fixed by `J` in the representation `ρ`.
* `heckeCoset ρ J t` is the sum of `ρ g` over chosen representatives `g` of the cosets in
  `J t J / J`.

## Relation to the literature

A relation in the Hecke algebra of a parahoric subgroup of `GL_n`, proved by a direct count of
cosets.
-/

noncomputable section

namespace New

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Valued _root_.MonoidAlgebra _root_.GRHReadable.New.Variety _root_.InnerProductSpace _root_.DoubleCoset

/-! ### Double cosets -/

section DoubleCoset

variable {G W ι : Type} [Group G] {J : Subgroup G} {t : G}

/-- The sum in the group algebra of the chosen representatives of the cosets in `J t J / J`. It is
zero if there are infinitely many of them. -/
def doubleCosetSum (J : Subgroup G) (t : G) : ℂ[G] :=
  ∑ᶠ q : G ⧸ J, .single q.out ((doubleCoset t J J).indicator 1 q.out)

/-- If finitely many cosets of `J` meet `J t J`, the sum of their representatives is a finite
sum. -/
lemma doubleCosetSum_eq_sum
    (h_fin : HasFiniteCosets J ((doubleCoset t J J).indicator (1 : G → ℂ))) :
    doubleCosetSum J t =
      ∑ q ∈ h_fin.toFinset, .single q.out ((doubleCoset t J J).indicator 1 q.out) := by
  refine finsum_eq_sum_of_support_subset _ fun q hq ↦ h_fin.mem_toFinset.2 fun h_zero ↦ hq ?_
  simp only [h_zero, MonoidAlgebra.single_zero]

section Module

variable [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G W} {y : W}

/-- If finitely many cosets of `J` meet `J t J`, the sum of their representatives acts in a
representation `ρ` as the operator `heckeCoset ρ J t` of the double coset. -/
lemma asAlgebraHom_doubleCosetSum
    (h_fin : HasFiniteCosets J ((doubleCoset t J J).indicator (1 : G → ℂ))) :
    ρ.asAlgebraHom (doubleCosetSum J t) = heckeCoset ρ J t := by
  ext y
  simp [doubleCosetSum_eq_sum h_fin, heckeCoset, heckeFun_eq_sum_toFinset h_fin]

lemma apply_of_mem_levelSpace (hy : y ∈ levelSpace ρ J) {g : G} (hg : g ∈ J) : ρ g y = y := by
  simpa using mem_levelSpace.1 hy ⟨g, hg⟩

/-- The translate `ρ g y` of a vector fixed by `J` depends only on the coset `g J`. -/
lemma apply_eq_of_inv_mul_mem (hy : y ∈ levelSpace ρ J) {g h : G} (h_mem : g⁻¹ * h ∈ J) :
    ρ h y = ρ g y := by
  rw [← mul_inv_cancel_left g h, map_mul, Module.End.mul_apply, apply_of_mem_levelSpace hy h_mem]

end Module

end DoubleCoset

section LineStabilizer

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] (w : FinPlace E) (i : n)

attribute [local instance] Prop.linearOrder

/-- The stabiliser `J_line` in `GL_n(𝒪)` of the line of the basis vector `e_i` modulo `w`. -/
def lineStabilizer : Subgroup (GL n (LocField w)) :=
  ((parabolic (· ≠ i)).comap reduceGL).map (localIntGL n w).subtype

/-- The stabiliser in `GL_n(𝒪)` of the hyperplane spanned by the `e_j`, `j ≠ i`, modulo `w`. -/
def hyperplaneStabilizer : Subgroup (GL n (LocField w)) :=
  ((parabolic (· = i)).comap reduceGL).map (localIntGL n w).subtype

/-- The matrix `diag (ϖ, 1, …, 1)`, with the uniformiser `ϖ` of `w` at the index `i` and `1`
elsewhere. -/
def lineElement : GL n (LocField w) := diagGL fun j : n ↦ if j = i then uniformizer w else 1

lemma lineStabilizer_le_localIntGL : lineStabilizer w i ≤ localIntGL n w :=
  Subgroup.map_subtype_le _

variable {w : FinPlace E} {i : n} {g h : GL n (LocField w)} {k l : localIntGL n w}

lemma reduceGL_mul (k l : localIntGL n w) :
    reduceGL (k * l : localIntGL n w) = reduceGL k * reduceGL l := reduceGL.map_mul k l

lemma reduceGL_inv (k : localIntGL n w) : reduceGL (k⁻¹ : localIntGL n w) = (reduceGL k)⁻¹ :=
  reduceGL.map_inv k

/-- An element of `GL_n(𝒪)` stabilises the line of `e_i` modulo `w` exactly when its reduction is
block upper triangular for `(· ≠ i)`. -/
lemma coe_mem_lineStabilizer : k.1 ∈ lineStabilizer w i ↔ reduceGL k ∈ parabolic (· ≠ i) :=
  Subgroup.mem_map_iff_mem (localIntGL n w).subtype_injective

/-- The cosets `k J_line` and `l J_line` agree exactly when `l e_i` lies on the line of `k e_i`
modulo `w`. -/
lemma inv_mul_mem_lineStabilizer : k.1⁻¹ * l.1 ∈ lineStabilizer w i ↔
    ∃ c : ResField w, (reduceGL l).1.col i = c • (reduceGL k).1.col i := by
  rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, coe_mem_lineStabilizer, reduceGL_mul, reduceGL_inv,
    inv_mul_mem_parabolic_ne]

/-- A chosen element of `GL_n(𝒪)` with reduction `M`, for an invertible matrix `M` over the residue
field. -/
def liftMatrix (M : Matrix n n (ResField w)) : localIntGL n w :=
  Function.invFun (fun k : localIntGL n w ↦ (reduceGL k).1) M

/-- For an invertible matrix `M` over the residue field, the chosen lift `liftMatrix M` reduces to
`M`. -/
lemma reduceGL_liftMatrix {M : Matrix n n (ResField w)} (hM_det : M.det ≠ 0) :
    (reduceGL (liftMatrix M)).1 = M := by
  obtain ⟨k, hk⟩ := reduceGL_surjective (GeneralLinearGroup.mkOfDetNeZero M hM_det)
  exact Function.invFun_eq (f := fun k : localIntGL n w ↦ (reduceGL k).1) ⟨k, congrArg Units.val hk⟩

lemma reduceGL_liftMatrix_val (g : GL n (ResField w)) : reduceGL (liftMatrix g.1) = g :=
  Units.ext (reduceGL_liftMatrix g.det_ne_zero)

/-- The representative of the coset in `J_line diag (ϖ, 1, …, 1) J_line / J_line` that corresponds
to the hyperplane on which the linear form `ξ` with `ξ e_i = 1` vanishes. -/
def raiseCosetRep (i : n) (ξ : n → ResField w) : GL n (LocField w) :=
  (liftMatrix (updateRow 1 i ξ)).1⁻¹ * lineElement w i

/-- The representative of the coset in `J_line diag (ϖ, 1, …, 1)⁻¹ J_line / J_line` that corresponds
to the line of a vector `z` with `z i = 1`. -/
def lowerCosetRep (i : n) (z : n → ResField w) : GL n (LocField w) :=
  (lineElement w i)⁻¹ * (liftMatrix (updateCol 1 i z)).1

end LineStabilizer

/-! ### The operators -/

section Operators

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] (w : FinPlace E) (i : n)

/-- The sum in the group algebra of chosen representatives of the cosets in
`J_line diag (ϖ, 1, …, 1) J_line / J_line`. -/
def lineHecke : ℂ[GL n (LocField w)] := doubleCosetSum (lineStabilizer w i) (lineElement w i)

/-- The sum in the group algebra of chosen representatives of the cosets in
`J_line diag (ϖ, 1, …, 1)⁻¹ J_line / J_line`. It acts as `T⁻`. -/
def lineHeckeLower : ℂ[GL n (LocField w)] := doubleCosetSum (lineStabilizer w i) (lineElement w i)⁻¹

variable (n) in
/-- The mean in the group algebra of chosen lifts to `GL_n(𝒪)` of all elements of `GL_n` of the
residue field. -/
def sphericalMeanElement : ℂ[GL n (LocField w)] :=
  (Nat.card (GL n (ResField w)) : ℂ)⁻¹ • ∑ᶠ g : GL n (ResField w), .single (liftMatrix g.1).1 1

variable {w} {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GL n (LocField w)) W)

/-- The operator `T⁺`, the sum over the cosets in `J_line diag (ϖ, 1, …, 1) J_line / J_line`. -/
def lineRaise : Module.End ℂ W := heckeCoset ρ (lineStabilizer w i) (lineElement w i)

/-- The operator `T⁻`, the sum over the cosets in `J_line diag (ϖ, 1, …, 1)⁻¹ J_line / J_line`. -/
def lineLower : Module.End ℂ W := heckeCoset ρ (lineStabilizer w i) (lineElement w i)⁻¹

/-- The operator `e_sph`, the action of the mean of chosen lifts to `GL_n(𝒪)` of the elements of
`GL_n` of the residue field. -/
def sphericalMean : Module.End ℂ W := ρ.asAlgebraHom (sphericalMeanElement n w)

/-- The translate `y[z]` of `y` by a chosen element of `GL_n(𝒪)` that takes `e_i` to `z` modulo
`w`. It is used for `z ≠ 0` and `y` fixed by `J_line`; then it depends only on the line of `z`
(`lineTranslate_eq_apply_of_col_eq_smul`). -/
def lineTranslate (y : W) (z : n → ResField w) : W :=
  ρ (Function.invFun (fun k : localIntGL n w ↦ (reduceGL k).1.col i) z).1 y

lemma asAlgebraHom_sphericalMeanElement :
  ρ.asAlgebraHom (sphericalMeanElement n w) = sphericalMean ρ := rfl

end Operators

section FixedVectors

variable {E n : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E} {i : n}
  {k : localIntGL n w} {z ξ : n → ResField w}

variable {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GL n (LocField w)) W}
  {y : W}

/-- On a vector fixed by `J_line`, the chosen lift of `g` to `GL_n(𝒪)` acts as any other lift
`k`. -/
lemma apply_liftMatrix_eq (hy : y ∈ levelSpace ρ (lineStabilizer w i)) {g : GL n (ResField w)}
    (hk : reduceGL k = g) : ρ (liftMatrix g.1).1 y = ρ k.1 y :=
  apply_eq_of_inv_mul_mem hy <|
    inv_mul_mem_lineStabilizer.2 ⟨1, by rw [reduceGL_liftMatrix_val, hk, one_smul]⟩

/-- The operator `e_sph = sphericalMean ρ` is the mean of the actions of the chosen lifts to
`GL_n(𝒪)` of the elements of `GL_n` of the residue field. -/
lemma sphericalMean_apply [Fintype (GL n (ResField w))] (x : W) : sphericalMean ρ x =
    (Fintype.card (GL n (ResField w)) : ℂ)⁻¹ • ∑ g : GL n (ResField w), ρ (liftMatrix g.1).1 x := by
  simp [sphericalMean, sphericalMeanElement, finsum_eq_sum_of_fintype]

/-- The operator `e_sph = sphericalMean ρ` takes a vector fixed by `J_line` to one fixed by
`GL_n(𝒪) = localIntGL n w`. -/
lemma sphericalMean_mem (hy : y ∈ levelSpace ρ (lineStabilizer w i)) :
    sphericalMean ρ y ∈ levelSpace ρ (localIntGL n w) := by
  have : Fintype (GL n (ResField w)) := Fintype.ofFinite _
  refine mem_levelSpace.2 fun k ↦ ?_
  have h_term (g : GL n (ResField w)) :
      ρ k.1 (ρ (liftMatrix g.1).1 y) = ρ (liftMatrix (reduceGL k * g).1).1 y := by
    have h_reduce : reduceGL (k * liftMatrix g.1) = reduceGL k * g := by
      rw [reduceGL_mul, reduceGL_liftMatrix_val]
    rw [apply_liftMatrix_eq hy h_reduce, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
  -- Left multiplication by the reduction of `k` permutes the terms of the mean.
  rw [sphericalMean_apply, map_smul, map_sum, MonoidHom.one_apply, one_smul,
    Fintype.sum_equiv (Equiv.mulLeft (reduceGL k)) _
      (fun g ↦ ρ (liftMatrix g.1).1 y) h_term]

end FixedVectors

end New

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.Adelic.TraceFormula.Stretch
attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.inv _root_.GRHReadable.New.AutChar.HasWeight.one _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.Space.hasFiniteType_of_isLevel _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.isFiniteMeasure_quotMeasure _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.finite_u1_classGroup _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousSMulGForall𝔸 _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsHermitianInvolutionSignMatrix _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulCommutativeGfUnit _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNonarchimedeanGroupGf _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.stdLattice.isVacuum_finVac _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Rational points that pair short lattice vectors non-trivially

Let `y, y'` be vectors of the lattice of `V.move x` whose lengths have product at most `δ`, and let
`γ` be a rational point such that `x⁻¹ γ x` has finite part in a compact set. If `⟨y', γ y⟩` is not
`0`, then `(c δ)^f` times the product of `‖x⁻¹ γ x‖` over the `f` infinite places is at least `1`,
for a constant `c` that depends only on `V` and the compact set, because a non-zero algebraic
integer has norm at least `1`.

* `New.Space.exists_one_le_pow_mul_prod_norm`: the lower bound.

Notions from other files:
* `Space E n s`: a matrix `V.J` of a hermitian form on `E^n`, for `E` a field with a CM type
  (`CMType E`) whose embedding `Φ w` into `ℂ` gives the infinite place `w`, with an adelic basis
  `V.x` in which the form is `diag s` at infinity and `1` at the finite places; `V.move g` has the
  basis `V.x g`.
* `V.vecAtPoint y` is the adelic vector of coordinates of `y` in the basis `V.x`; `V.archCoords y`
  is its archimedean part, `V.coordsAt w y` its part at the infinite place `w`, and `V.baseLattice`
  is the lattice of the `y` for which its finite part is integral.
* `G E s` is the adelic unitary group, the product of the part at infinity and the finite part
  `Gf E n`; `V.ratEmbed γ` is the element of `G E s` given by a rational point `γ` of `U V.J`, the
  unitary group of the form `V.J` over `E`, in the basis `V.x`.
-/

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Matrix.Norms.L2Operator

namespace New.Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V : Space E n s)

/-- If `⟨y', γ y⟩ ≠ 0` for short lattice vectors `y` and `y'`, then `x⁻¹ γ x` is large at infinity.
Here `x` lies in the adelic unitary group `G E s`, whose two factors are the part at infinity and
the finite part, and `γ` is a rational point of `U V.J`, embedded in `G E s` by `ratEmbed`. For a
compact set `Ω` of finite parts there is `c ≥ 0` with the following property. Let `y` and `y'` lie
in the lattice of `V.move x` (the form of `V` with the basis moved by `x`), let their lengths
`‖archCoords‖` there have product at most `δ`, let the finite part of `x⁻¹ γ x` lie in `Ω`, and
let `⟨y', γ y⟩ ≠ 0`. Then `(c δ)^f` times the product of the operator norms of `x⁻¹ γ x` at the
infinite places is at least `1`, where `f` is the number of these places. -/
theorem exists_one_le_pow_mul_prod_norm {Ω : Set (Gf E n)} (hΩ : IsCompact Ω) :
    ∃ c ≥ (0 : ℝ), ∀ (x : G E s) (γ : U V.J) (y y' : n → E) (δ : ℝ),
      y ∈ (V.move x).baseLattice → y' ∈ (V.move x).baseLattice →
      ‖(V.move x).archCoords y‖ * ‖(V.move x).archCoords y'‖ ≤ δ →
      (x⁻¹ * V.ratEmbed γ * x).2 ∈ Ω → star y' ⬝ᵥ V.J *ᵥ ((γ : Matrix n n E) *ᵥ y) ≠ 0 →
      1 ≤ (c * δ) ^ Core.numInfPlaces E *
        ∏ w : InfinitePlace E, ‖((x⁻¹ * V.ratEmbed γ * x).1 w : Matrix n n ℂ)‖ := by
  -- The integer `c` clears denominators, so `c ⟨y', γ y⟩` is a non-zero algebraic integer, of norm
  -- at least `1`. Cauchy–Schwarz bounds it at each infinite place.
  obtain ⟨c, hc, h_denom⟩ := V.exists_smul_mulVec_mem_latticeBall hΩ
  refine ⟨c, c.cast_nonneg, fun x γ y y' δ hy hy' hδ hγ h_ne ↦ ?_⟩
  set t : G E s := x⁻¹ * V.ratEmbed γ * x
  set γy : n → E := (γ : Matrix n n E) *ᵥ y
  set z : E := star y' ⬝ᵥ V.J *ᵥ γy with hz
  -- `h_denom` needs one bound on the operator norms at all infinite places; take their supremum.
  have h_norm_le (w : InfinitePlace E) :
      ‖(t.1 w : Matrix n n ℂ)‖ ≤ ‖fun v : InfinitePlace E ↦ (t.1 v : Matrix n n ℂ)‖ :=
    norm_le_pi_norm (fun v : InfinitePlace E ↦ (t.1 v : Matrix n n ℂ)) w
  have h_mem : (c : E) • γy ∈ (V.move x).baseLattice := (h_denom hγ h_norm_le y hy).1
  have h_int : IsIntegral ℤ ((c : E) * z) := by
    simpa only [hz, move_J, mulVec_smul, dotProduct_smul, smul_eq_mul] using
      (V.move x).isIntegral_form hy' h_mem
  have h_place (w : InfinitePlace E) :
      ‖Φ w (c * z)‖ ≤ c * δ * ‖(t.1 w : Matrix n n ℂ)‖ :=
    calc ‖Φ w (c * z)‖
        = c * ‖Φ w z‖ := by rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      _ ≤ c * (‖(V.move x).coordsAt w y'‖ * ‖(V.move x).coordsAt w γy‖) := by
          gcongr
          exact (V.move x).norm_form_le w y' γy
      _ ≤ c * (‖(V.move x).archCoords y'‖ *
            (‖(t.1 w : Matrix n n ℂ)‖ * ‖(V.move x).archCoords y‖)) := by
          grw [V.norm_coordsAt_mulVec_le x γ w y, (V.move x).norm_coordsAt_le w y',
            (V.move x).norm_coordsAt_le w y]
      _ = c * (‖(V.move x).archCoords y‖ * ‖(V.move x).archCoords y'‖) *
            ‖(t.1 w : Matrix n n ℂ)‖ := by ring
      _ ≤ c * δ * ‖(t.1 w : Matrix n n ℂ)‖ := by gcongr
  calc 1 ≤ ∏ w : InfinitePlace E, ‖Φ w (c * z)‖ :=
        one_le_prod_norm_Φ h_int (mul_ne_zero (Nat.cast_ne_zero.2 hc) h_ne)
    _ ≤ ∏ w : InfinitePlace E, c * δ * ‖(t.1 w : Matrix n n ℂ)‖ :=
        Finset.prod_le_prod₀ (fun w _ ↦ norm_nonneg _) fun w _ ↦ h_place w
    _ = (c * δ) ^ Core.numInfPlaces E * ∏ w : InfinitePlace E, ‖(t.1 w : Matrix n n ℂ)‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end New.Space
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.Global.CMSplittingCharacters
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instCategory _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.PadicTest.isAdicComplete_prodRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraZModCFlat _root_.GRHReadable.New.Variety.instAlgebraZModOFlat _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsCellOC _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.Variety.perfectRing_locConstAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLocalIntGL _root_.GRHReadable.New.instContinuousSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instContinuousStarLocProd _root_.GRHReadable.New.instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFaithfulSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubmoduleResFieldForall _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsDirectedOrderCoeffRing _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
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

/-- The element `g` if `b` is true, and `(conjGal g)⁻¹ = (c g c)⁻¹` if `b` is false. -/
noncomputable def idOrConjInv (b : Bool) (g : Gal(Ω/E)) : Gal(Ω/E) := cond b g (conjGal g)⁻¹

variable {g}

omit [NumberField.IsCMField E] in
/-- The `ℓ`-adic cyclotomic character is unramified outside `ℓ`: it is `1` at every `g` that lies
in the inertia group of a place of `Ω` above a finite place of `E` not dividing `ℓ`. -/
lemma Selmer.cyclotomicChar_eq_one_of_mem_inertiaAbove
    (hg_inertia : g ∈ inertiaAbove (placesDividing E ℓ)ᶜ) : cyclotomicChar Ω ℓ g = 1 := by
  -- `g` is in the inertia group of a place `B` above a place `u` that does not divide `ℓ`
  obtain ⟨u, hu_not_dvd, B, hB, hg⟩ := hg_inertia
  exact cyclotomicChar_eq_one_of_mem_inertiaGroup ℓ hg
    (hB.valuation_natCast_eq_one_iff.mpr hu_not_dvd)

/-! ### Characters that come from U(1) -/

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.GaloisCohomology.TameSelmerCocycles
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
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

/-- The affine action `u ↦ c g + ρ g • u` of `Gal(Ω/E)` on `B ^ n` given by a cocycle `c` for the
matrix representation `ρ`. -/
noncomputable def affineAction (hc : ∀ g h : Gal(Ω/E), c (g * h) = c g + ρ g • c h) :
    Gal(Ω/E) →* Equiv.Perm (n → B) :=
  MonoidHom.mk' (fun g ↦ Equiv.addLeft (c g) * toPerm (ρ.toHomUnits g))
    (by simp [Equiv.ext_iff, Units.smul_def, hc, mul_smul, add_assoc])

end TameCocycles

end New.Selmer
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.ClassField.LocalDuality.CrystallineDuality
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.AddSubgroup end GRHReadable.AddSubgroup
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.IsLocalGalois end GRHReadable.New.IsLocalGalois
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Lift.GalLattice end GRHReadable.New.Lift.GalLattice
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.New.Period.IsWeilPair end GRHReadable.New.Period.IsWeilPair
namespace GRHReadable.New.Period.crysCocycles end GRHReadable.New.Period.crysCocycles
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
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

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

end

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift.GalLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct _root_.Polynomial _root_.AdjoinRoot _root_.GRHReadable.New.Period.IsWeilPair

end New.Lift

/-!
## Perfect pairings and local duality for crystalline cocycles

`R` is the integer ring of a finite extension of `ℚ_ℓ`, and `Γ` maps by `𝒥.toGp` with open image to
the absolute Galois group of `ℚ_ℓ`. `L` and `L'` are potentially crystalline lattices. `b`
identifies `L'` equivariantly with the `ℤ_[ℓ]`-dual of `L`, twisted by the cyclotomic character `χ`.
-/

section CrystallineDuality

namespace New

open _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift _root_.Module _root_.LE _root_.Submodule _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Period.crysCocycles _root_.NeZero _root_.GRHReadable.AddSubgroup _root_.AddSubgroup _root_.Multiset _root_.Topology _root_.GRHReadable.Nat _root_.Nat _root_.Multiset.Nat _root_.Algebra _root_.LinearMap _root_.IsDiscreteValuationRing _root_.PadicInt _root_.MulAction _root_.Equiv _root_.DFunLike _root_.GRHReadable.New.IsLocalGalois _root_.GRHReadable.New.Selmer

variable {ℓ : ℕ} [ThePrime ℓ] {R Γ : Type} [CommRing R] [PadicIntegerRing R ℓ] [Group Γ]
  {L L' : GalLattice R Γ}

variable [TopologicalSpace Γ] [𝒥 : OverGp Γ ℓ]

/-- `Γ` acts on `Q̄_ℓ` through `𝒥.toGp`. -/
local instance instMulSemiringActionPadicAlgCl : MulSemiringAction Γ (PadicAlgCl ℓ) :=
  MulSemiringAction.compHom (PadicAlgCl ℓ) 𝒥.toGp

end New

end CrystallineDuality

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GLn.SchurModule.GramMatrix
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Fock pairing, Hermitian norm and Cartan products for the Gram matrix of the Weyl kernel

This file uses the Fock pairing `⟨P, Q⟩ = P(∂) Q (0)` (`New.fockPairing`) and Schur's lemma to show
that the Gram matrix `G = New.weylGram` times the matrix of the Fock pairings of the basis
`b_i = New.nablaBasis` (products of minors) of the semi-invariants `New.nablaFamily` is the hook
number `New.hookNumber κ N = ⟨f, f⟩`, the Fock pairing of `f = New.highestPoly` with itself.
It treats weights with one row at each place. It defines the squared
norm `New.weylNormSq ξ = re (ξ* G ξ)` and builds a tight frame of integral vectors. It shows that
this norm is submultiplicative under Cartan multiplication of polynomials of weights `κ` and `κ'`,
and defines the products of determinants `New.pairedDetProd`.

## Main definitions and results

* `New.weylGram_mul_fockPairing`, `New.fockPairing_toPoly_nablaBasis`: by Schur's lemma, `G` times
  the matrix of the Fock pairings `⟨b_i, b_j⟩` is the hook number `New.hookNumber`.
* `New.GL.comulMatrix`: the matrix `C`, in the bases `New.nablaBasis`, of multiplication of
  polynomials of weights `κ` and `κ'` into those of weight `κ + κ'`;
  `New.GL.vecMul_comulMatrix_eq_iff`: acting on row vectors, `C` multiplies polynomials;
  `New.GL.comulMatrix_mulVec_weylEval`: acting on columns, it sends an evaluation vector to a tensor
  product of two.
* `New.GL.comulMatrix_isometry`, `New.GL.comulMatrix_equivariant`, `New.GL.hasLeftInv_comulMatrix`:
  `C` is an isometry for the Gram matrices, intertwines the Schur matrices, and has a left inverse
  over `ℤ`.

Notions from other files:
* `New.WeylIndexFamily n κ`: families that choose, for each place `τ`, a standard filling with rows
  `n τ`; they index the basis `b_i`.
* `New.schur κ z`: the Schur matrix `S_κ(z)` of matrices `z τ` of size `n' τ × n τ`. Row `i`
  holds the coordinates of `b'_i(z y)` in the products `b_j(y) · ∏_τ det(y_τ)^{d_τ}`, where `b'` is
  the basis for the rows `n'` and `d = New.schurDetExp n n' κ`.
* `New.mem_range_scalar_of_commute_schur` (`Lib.GLn.SchurModule.WeylKernel`): Schur's lemma, a
  matrix that commutes with `New.schur κ g` for all unitary `g` is scalar.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.SchurNorm` and `Lib.GLn.Dual` for sources.
-/

/-!
## The Fock form and the Gram matrix

A vector `ξ` pairs with a polynomial `P = ∑ c_k b_k` in two ways, by `ξ(P) = ∑ ξ_k c_k` and by the
Fock pairing `⟨ξ̂, P⟩` with `ξ̂ = New.toPoly n κ ξ`. By Schur's lemma the two are proportional, and
the factor is the hook number.
-/

/-!
## Weights with one row at each place

If only columns of height one occur, with `κ τ 1` of them at `τ`, the basis polynomials are
monomials in the first columns `z_τ` of variables.
-/

section OneRow

namespace New

open _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat

variable {Φ R : Type} [Fintype Φ] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}

/-- The exponent of the monomial `∏ z_τ ^ α_τ`, where `z_τ` is the first column of variables at
`τ`. -/
noncomputable def firstColumnExponent (α : ∀ τ : Φ, n τ → ℕ) : ((τ : Φ) × n τ) × ℕ →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm fun x : (τ : Φ) × n τ ↦ α x.1 x.2).embDomain
    (Function.Embedding.sectL ((τ : Φ) × n τ) 0)

end New

end OneRow

/-!
## The Hermitian norm

* `New.weylNormSq`: the squared norm `re (ξ* G ξ)` of a complex coordinate vector `ξ`.
* `New.GL.weylNormSq_weylEval_permArray`: the evaluation vector `New.weylEval` at the permutation
  array of enumerations of the rows has norm `1`.
* `New.GL.exists_tightFrame`: the hook number times the orthogonal projections of the basis tensors
  to the Weyl module form a tight frame of integral vectors; `New.GL.card_columnFilling_le` bounds
  the number of basis tensors.
-/

/-!
## Cartan multiplication and norms of products

`New.WeylIndexFamily n κ` indexes the basis, and `New.weylEval n κ y` is the vector of values of the
basis at `y`. The tensor product `(p, q) ↦ a p * b q` is written `(vecMulVec b a).vec`, since
`Matrix.vec` swaps the two indices.
-/

/-!
## Products of determinants

* `New.pairedDetProd`: the product of the determinants `det (η τ k * Y τ)`, with one matrix `Y τ`
  for each `τ : Φ`.
-/
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.General.NumberTheory.PadicLimitsValuation
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHReadable.New.Lift.Chart.instNeZeroNatE _root_.GRHReadable.New.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHReadable.New.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHReadable.New.Lift.DiagTensor.instModule _root_.GRHReadable.New.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHReadable.New.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instAlgebraWittFqWittCFlat _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHReadable.New.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHReadable.New.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHReadable.New.Period.finite_hodgeTateMaps _root_.GRHReadable.New.Period.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHReadable.New.Period.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHReadable.New.Period.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.Period.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHReadable.New.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHReadable.New.Lift.Chart.seriesEquiv_symm_z _root_.GRHReadable.New.Lift.DiagTensor.map_mk _root_.GRHReadable.New.Lift.DiagTensor.pair_mk _root_.GRHReadable.New.Lift.DiagTensor.smul_mk _root_.GRHReadable.New.Lift.FrobGroup.snd_inr _root_.GRHReadable.New.Lift.FrobGroup.snd_phi _root_.GRHReadable.New.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHReadable.New.Lift.card_flatFq _root_.GRHReadable.New.Lift.tau_ne_zero _root_.GRHReadable.New.Lift.thetaPhiInv_smul _root_.GRHReadable.New.Lift.thetaPhiInv_succ _root_.GRHReadable.New.Period.algebraMap_mem_hodgeFil_zero _root_.GRHReadable.New.Period.card_algHom_eq_finrank _root_.GRHReadable.New.Period.coeffEnd_tmul _root_.GRHReadable.New.Period.index_pPowMultiples _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Variety.PadicTest.ker_theta _root_.GRHReadable.New.Variety.PerfectLine.charTwist_comp_evalZero _root_.GRHReadable.New.Variety.PerfectLine.evalZero_comp _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.cyclotomicChar_conjGal _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.subst_rescale_eq_subst_smul
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Algebraicity from ℓ-adic bounds, roots of unity as limits, and the ℓ-adic valuation

This file proves three groups of facts. `New.isAlgebraic_of_norm_complexToCp_le` shows that a
complex number that stays ℓ-adically bounded under all isomorphisms ℂ ≅ ℚ̄_ℓ, for one prime ℓ, is
algebraic. The second section approximates the roots of unity ζ in ℂ_p with ζ^{q_p} = ζ by images of
integers of K = ℚ(√−d); the third collects properties of the ℓ-adic valuation and of coefficient
rings.

* `quadInt d` is the ring of integers of K inside ℂ, and a `PadicPlace p` fixes a map ιₚ : ℂ → ℂ_p.
* `primeNorm d p` is the number q_p, equal to p² if the Legendre symbol `chiK d p` = (p/d) is −1 and
  to p otherwise.
* v = `New.ellVal` is the normalised valuation on ℚ̄_ℓ = `PadicAlgCl ℓ`, truncated to 0 on elements
  of norm at least 1, so that its values lie in [0, ∞].
* O denotes a ring in `New.CoeffRing ℓ`: the ring of integers of a finite Galois extension of ℚ_ℓ
  inside ℚ̄_ℓ. `ThePrime ℓ` says that ℓ is prime.

## Main definitions and results

* `New.mem_normPairClosure_of_pow_eq`: an element `ζ` of `ℂ_p` of norm 1 with `ζ ^ q_p = ζ` is a
  limit of images of integers `α` of `K`, in such a way that the image of `α ᾱ` tends to
  `ζ ^ (p + 1)`.
* `New.CoeffRing.normLength`, `New.CoeffRing.normLength_addVal`: the rescaling of lengths of
  O-modules that sends the additive valuation of x to v(x), so that they become comparable for
  different O.
* `New.CoeffRing.eventually_exists_isPrimitiveRoot`: all large O hold a primitive k-th root of
  unity.

## Relation to the literature

Known result: Teichmüller representatives as limits of powers. Source: Serre, Local Fields, Chapter
II.
-/

/-!
## An ℓ-adic criterion for algebraicity of complex numbers

A transcendental number can be sent to any transcendental element of `PadicAlgCl ℓ` by
`New.exists_ringEquiv_extend`, and these elements have unbounded norm.
-/

namespace New

/-!
## Roots of unity as limits of integers of `K`

Proof idea: lift the residue of `ζ` to an integer `a` of `K` and take the powers `a ^ q_p ^ n`.
-/

/-!
## The normalised ℓ-adic valuation and normalised lengths

We have v(x) = −log_ℓ |x| for |x| ≤ 1, with v(ℓ) = 1 and v(0) = ∞, and v(x) = 0 for |x| ≥ 1.
By this truncation, v is in general only subadditive on products (`New.ellVal_mul_le`). Each O is an
instance of `New.PadicIntegerRing`; in particular O/x is finite for x ≠ 0.
-/

section Valuation

open _root_.IsDiscreteValuationRing _root_.Real _root_.ENNReal _root_.NeZero

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {x y : PadicAlgCl ℓ} {c : NNReal}

/-! ### The valuation on ℚ̄_ℓ -/

/-- For `x`, `y` in ℚ̄_ℓ with `‖y‖ ≤ 1` and a real `c ≥ 0`, the inequality v(x) ≤ c + v(y) means
`ℓ ^ (-c) * ‖y‖ ≤ ‖x‖`, where v = `ellVal` is the normalised valuation. -/
lemma ellVal_le_add_iff (hy : ‖y‖ ≤ 1) :
    ellVal x ≤ c + ellVal y ↔ ℓ ^ (-c.toReal) * ‖y‖ ≤ ‖x‖ := by
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  -- the cases `y = 0` and `x = 0` are immediate
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp [ellVal]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
  obtain rfl | hx_ne := eq_or_ne x 0
  · simpa [ellVal, hy_ne] using (by positivity : 0 < (ℓ : ℝ) ^ (-c.toReal) * ‖y‖)
  -- away from `0`, take logarithms in base `ℓ`
  have hy_log : 0 ≤ -logb ℓ ‖y‖ := neg_nonneg.2 (logb_nonpos hℓ hy_pos.le hy)
  have h_val : ellVal x ≤ c + ellVal y ↔ -logb ℓ ‖x‖ ≤ c.toReal + -logb ℓ ‖y‖ := by
    simp [ellVal, hx_ne, hy_ne, ofReal_le_iff_le_toReal, toReal_add, toReal_ofReal hy_log]
  rw [h_val, ← le_div_iff₀ hy_pos, ← le_logb_iff_rpow_le hℓ (by positivity),
    logb_div (by simpa) hy_pos.ne']
  grind

/-- For `x`, `y` in `intQpBar ℓ`, the valuation ring of ℚ̄_ℓ, `x` divides `y` exactly if
v(x) ≤ v(y), where v = `ellVal` is the normalised valuation. -/
lemma Selmer.dvd_iff_ellVal_le {x y : intQpBar ℓ} : x ∣ y ↔ ellVal x.val ≤ ellVal y.val :=
  calc x ∣ y ↔ ‖y.val‖ ≤ ‖x.val‖ := (Valuation.integer.integers _).dvd_iff_le
    _ ↔ _ := by simpa using (ellVal_le_add_iff (x := x.val) (c := 0) y.prop).symm

end Valuation

end New
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.LocalGL.Iwahori.SortedExponents
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Sorted exponents at pro-p Iwahori level

Let `ρ` be a smooth representation of `GL_N(F)`, where `F` has compact ring of integers and a
uniformiser `ϖ` with `v ϖ = exp (-1)`. An exponent is sorted when the absolute values `‖θ i ϖ‖` of
its characters do not increase. This file shows that the characters of an exponent that is nonzero
on a suitable pro-p Iwahori fixed vector (see `New.IsExponent.exists_sorted`) can be reordered so
that it is sorted, and that for unitary `ρ` an eigenvector in a span of translates with
finite-dimensional pro-p Iwahori fixed part gives an exponent. Let `ρ` be unitary, and let the
vectors fixed by `New.proIwahori` in the span of the translates of any vector form a
finite-dimensional space. For such `ρ`, this file constructs eigenvectors with sorted characters. It
does so from a vector of parahoric type and from a vector with a nonzero projection along characters
of determinants.

## Main definitions and results

* `New.IsExponent.exists_sorted`: the characters of an exponent nonzero on a pro-p Iwahori fixed
  `τ`-eigenvector `x` of the integral torus, which permutations preserving `τ` scale, can be
  reordered so that the absolute values `‖θ i ϖ‖` do not increase.
* `New.IsIwahoriEigen.exists_isExponent`: in the unitary case an eigenvector in a span of translates
  with finite-dimensional pro-p Iwahori fixed part gives an exponent.
* `New.exists_sorted_isIwahoriEigen_of_diagGL_smul`, `New.exists_sorted_of_detChar`: eigenvectors
  with sorted characters, from a vector of parahoric type and from a vector with a nonzero
  projection along characters of determinants.

Notions from other files:
* `New.proIwahori`: The pro-p Iwahori subgroup I₁ of GL_n(𝒪): matrices that are upper triangular
  with ones on the diagonal modulo the maximal ideal.
* `New.dominantTorus`: Dominant elements of the diagonal torus: the `t` with `v (t i) ≤ v (t j)` for
  `i ≤ j`.
* `New.IsExponent`: `l (ρ(t) (mean of x over proIwahori)) = ξ(t) l(x)` for all dominant diagonal `t`
  and all `x`.
* `New.IsIwahoriEigen`: x is a nonzero vector fixed by the pro-p Iwahori subgroup I₁ with
  `U_t x = ξ(t) x` for all dominant t, where `U_t` is `ρ(t)` followed by the mean over I₁.
* `New.torusChar`: For characters θ_i of Fˣ, the character t ↦ ∏ θ_i(t_i) |t_i|^(N-1-i) of the
  diagonal torus.

## Relation to the literature

Known; see `Lib.LocalGL.Iwahori.SphericalExponents` for sources.
-/

/-!
## Sorting exponents, and sorted exponents from a parahoric type

The vector `x` is fixed by `New.proIwahori`, and the integral torus acts on it by `τ`. Every
permutation matrix whose permutation preserves the values of `τ` on units at each index acts on `x`
by a scalar. By the roots of an exponent for `torusChar θ` we mean the values `θ i ϖ`.

* `New.IsExponent.exists_sorted`: an exponent that is nonzero at `x` can be moved, along a
  permutation, to one whose roots `θ i ϖ` do not increase in absolute value.
* `New.IsIwahoriEigen.exists_isExponent`: for unitary `ρ`, an eigenvector of the operators
  `iwahoriHeckeHom ρ t` gives an exponent.
* `New.exists_sorted_isIwahoriEigen_of_diagGL_smul`: let `ρ` be unitary, and let the
  `New.proIwahori`-invariants in the span of the translates of `x` have finite dimension. Then a
  nonzero such `x` gives an exponent, and an eigenvector for a reordering of its characters sorted
  by the absolute values `‖θ i ϖ‖`.
-/

section SortedExponents

open _root_.GRHReadable.Matrix _root_.Matrix _root_.WithZero _root_.Valued _root_.Equiv _root_.Module _root_.Matrix.Module _root_.Units _root_.Pi _root_.Submodule _root_.ComplexOrder _root_.Submonoid.LocalizationMap _root_.Filter.Germ

namespace New

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ}
  {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ]
  {ϖ : Fˣ} {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} {x : ρ} {τ : (Fin N → Fˣ) → ℂ}

/-- The torus element with `ϖ` at the indices before `j` and `1` from `j` on. -/
def stepTorus (ϖ : Fˣ) (j : Fin N) : Fin N → Fˣ := fun a ↦ if a < j then ϖ else 1

attribute [local simp] WithZero.exp_neg

end New

end SortedExponents

/-!
## Sorted exponents from distinct characters of determinants

Let `x` be a vector of a smooth unitary representation of `GL_N(F)` that is fixed by the principal
congruence subgroup, so that `GL_N` of the residue field acts on the span of its translates by
`GL_N` of the valuation ring. If `x` has a nonzero projection along a product, in the sense of
parabolic induction (`New.Hall`), of distinct characters of determinants (`New.detChar`), then the
span of its translates contains a sorted eigenvector for the pro-`p` Iwahori operators, provided
that the pro-`p` Iwahori invariants of every cyclic subrepresentation have finite dimension
(`New.exists_sorted_of_detChar`). The proof passes to a vector on which a parahoric subgroup acts by
a character and applies `New.exists_sorted_isIwahoriEigen_of_diagGL_smul`.
-/

section ExponentOfLabel

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Valued _root_.IsLocalRing _root_.MulChar _root_.Fintype _root_.Submodule _root_.Pi _root_.GRHReadable.Function _root_.Function _root_.Pi.Function _root_.Polynomial
open scoped _root_.WithZero

attribute [local instance low] Fintype.ofFinite

/-- Reading a matrix of `GL (Fin N)` of the valuation ring along `e : n ≃ Fin N` gives a matrix of
`GL n` of the valuation ring. -/
lemma New.reindexGL_symm_mem_intGL {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] (e : n ≃ Fin N) {g : GL (Fin N) F}
    (hg : g ∈ intGL (Fin N) 𝒪[F]) : (reindexGL e).symm g ∈ intGL n 𝒪[F] := by
  obtain ⟨k, rfl⟩ := hg
  exact ⟨(reindexGL e).symm k, rfl⟩

end ExponentOfLabel
end GRHReadable
end


