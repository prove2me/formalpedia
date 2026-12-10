-- Prove2me | Definitions.hex_4b.hex_42.Def_GRHReadableT082
-- name    : GRHReadableT082
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T00:26:46.308225+00:00
-- url     : https://prove2.me/theorems/4b42c8ff-42b2-50e9-aa0a-757ea3463c87
-- title:
--   Definitions bundle GRHReadableT082 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 112 declarations of that development: 14 definitions, 2 inductive types or structures, 2 instances and 94 theorems. The definitions and types are `GRHReadable.New.Floors.Gauge.IsShell`, `GRHReadable.New.Floors.Gauge.climbConst`, `GRHReadable.New.Floors.Gauge.closeBelow`, `GRHReadable.New.Floors.Gauge.floorConst`, `GRHReadable.New.Floors.Gauge.floorsConst`, `GRHReadable.New.Floors.Gauge.weightedSquareProduct`, `GRHReadable.New.Floors.PlaceData.FloorMassLe`, `GRHReadable.New.Floors.PlaceData.HasDeepVector`, `GRHReadable.New.Floors.PlaceData.IsActive`, `GRHReadable.New.Floors.PlaceData.headDensity`, `GRHReadable.New.Floors.PlaceData.pairingNormSq`, `GRHReadable.New.Floors.PlaceData.shellNormalization`, `GRHReadable.New.Floors.PlaceData.weightedSquareIntegral`, `GRHReadable.New.Floors.dualColumnGaussian`, `GRHReadable.New.Floors.sectionMeasure`, `GRHReadable.New.OddPart.galUnitsRep`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.DiscreteSeries.Bruhat.ComplexPlace`, `Lib.DiscreteSeries.Bruhat.FloorFibre`, `Lib.DiscreteSeries.Bruhat.FloorMeasures`, `Lib.GaloisRep.Main.SelmerModules`, `New.Spanning.Frames.Correlations`, `New.Spanning.Frames.Densities`, `New.Spanning.Frames.Depth`, `New.Spanning.Frames.Levels`, `New.Spanning.Frames.OneFrame`, `New.Spanning.Frames.QuadricPlancherel`, `New.Spanning.Frames.QuadricVolumes`, `New.Spanning.Frames.RealPlaceGauge`, `New.Spanning.Frames.Shells`.
--
--   **Imports.** It imports the bundles `GRHReadableT061`, `GRHReadableT065` and `GRHReadableT067` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT096`, `GRHReadableT097`, `GRHReadableT103` and `GRHReadableT106`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_b1.hex_73.Def_GRHReadableT061
import Definitions.hex_36.hex_f4.Def_GRHReadableT065
import Definitions.hex_f9.hex_6b.Def_GRHReadableT067

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorMeasures
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Heisenberg elements, measures of the floors, hyperbolic bases and Plancherel at a place

Algebra and measure theory on the unitary group `G` of the form `New.Shape.Form.splitGram T`, first
over a ring with involution and a `τ` of trace one, then over a place `A` (`New.Floors.Place`),
along its floors. The basis is `e_a`, a middle block, `e*_a` (`a < ϱ`). `V_l` is spanned by the
basis vectors of floor at least `l`: for `l ≤ ϱ`, the middle block and the pairs with `l ≤ a`. `h`
is the form. The frame `f_0, …, f_ϱ` (`New.Shape.besselFrame`) is `e_0, …, e_(ϱ-1)` followed by
the last vector `z` of the middle block.

In `New.Floors.FloorGroups`, the groups `floorGroup`, `unipotentBelow`, `floorUnipotent` and
`partialUnitriangularGroup` are `G_l = U(V_l)`, `N_(<l)`, `N_l = G_l ∩ N_(<l+1)` and `Q_l`. The
group `Q_l` consists of the elements unitriangular on the first `l` frame vectors, for `l ≤ ϱ + 1`.

`∗ₘ` is convolution of measures, so `μ ∗ₘ dirac s` is the right translate of `μ` by `s`.

* `New.Floors.TraceOne.heisenbergElem`, `New.Floors.FloorGroups.exists_eq_heisenbergElem_of_mem`:
  `N_a` is a Heisenberg group, given by Eichler maps.
* `New.Floors.FloorGroups.bijOn_mulVec_eStar`: `u ↦ u e*_a` maps `N_a` bijectively onto the
  isotropic vectors `y` of `V_a` with `h(e_a, y) = 1`.
* `New.Floors.FloorGroups.existsUnique_prod_of_mem_besselU`: an element of `N_(<ϱ)` is a product in
  `N_0 ⋯ N_(ϱ-1)` with unique factors.
* `New.Floors.Place.heisenbergMeasure`, `New.Floors.ascConv`: invariant measures on `N_l` and, by
  convolution, on `N_(<j)`.
* `New.Floors.HyperbolicBasis`, `New.Floors.HyperbolicBasis.floorQuadricMeasure`: hyperbolic bases
  of `V_ϱ` and `V_b`, and measures on quadrics in `V_b`, which disintegrate the Haar measure
  (`New.Floors.HyperbolicBasis.isDisintegration_floorVolume`).
* `New.Floors.Place.plancherel_inequality`: Plancherel's inequality on `A ^ ι`.

Notions from other files:
* `New.SplitIndex`: The index set made of ϱ indices, a middle set μ, and ϱ further indices, as a
  disjoint union.
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.
* `New.Floors.FloorGroups.floorOf`: The floor of a basis index: `a` for `e_a` and `e*_a`, `ϱ` for
  `z`, `ϱ + 1` for the other middle indices.
* `New.inclMatrix`: For a map u: m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Sum _root_.GRHReadable.Function _root_.Function _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.Filter _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.U _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {l : ℕ}

variable [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] (T : 𝔰.Form A) (m : ℕ)
  {n k Z : Type} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### The Haar measure of `V_l` -/

/-! ### Hyperbolic bases, Weyl elements and changes of coordinates -/

variable {ι T m} (F : HyperbolicBasis ι T m) (b : Fin 𝔰.n) [MeasurableSpace Z] {ζ : Measure Z}

variable {μ ν : Measure T.G} [SFinite μ] [SFinite ν]
  (σ : ℕ → Measure T.G) [∀ l, SFinite (σ l)]
  {i j : ℕ} {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}

/-! ### Convolutions along the floors, quadric measures and Plancherel -/

variable {σ}

/-- A descending convolution of `i + j` terms splits after the first `i` indices. -/
lemma descConv_add (i j a : ℕ) :
    descConv σ a (i + j) = descConv σ (a + i) j ∗ₘ descConv σ a i := by
  fun_induction descConv σ a i with
  | case1 a => simp
  | case2 a i ih =>
    rw [show i + 1 + j = i + j + 1 by ring, descConv, ih, mconv_assoc,
      show a + 1 + i = a + (i + 1) by ring]

/-- A descending convolution starting at `0` gains its next term `σ i` on the left. -/
lemma descConv_succ (i : ℕ) : descConv σ 0 (i + 1) = σ i ∗ₘ descConv σ 0 i := by
  simp [↓descConv_add, descConv]

variable [H : IsHermitianUnit T.splitGram]

/-- η_{<j+1} = η_j ∗ η_{<j}: the last factor may be moved to the front, as η_j is carried by G_j. -/
lemma ascConv_heisenbergMeasure_succ :
    (ascConv heisenbergMeasure (j + 1) : Measure T.G) =
      heisenbergMeasure j ∗ₘ ascConv heisenbergMeasure j :=
  (mconv_comm_of_ae
    (ae_mem_floorUnipotent.mono fun x hx ↦ ascConv_heisenbergMeasure_dirac_comm x hx.1)).symm

/-- Let `A` be a place and `T` a middle Gram matrix whose split Gram matrix `T.splitGram` is
hermitian and invertible. In the unitary group of `T.splitGram`, let η_{<j} = η₀ ∗ ⋯ ∗ η_{j−1} be
the ascending convolution of the Heisenberg measures. Here η_l is the image of Haar measure on
V_(l+1) times the skew measure under the parametrisation of N_l for l < ϱ, and the unit mass at 1
otherwise. Then η_{<j} ∗ δ_s = η_{<j} and δ_s ∗ η_{<j} = η_{<j} for every s in N_(<j), the group of
elements that are unitriangular when basis vectors of floor below j keep their level and all others
get the middle level. -/
lemma ascConv_heisenbergMeasure_invariant (hs : s ∈ unipotentBelow j) :
    ascConv heisenbergMeasure j ∗ₘ dirac s = ascConv heisenbergMeasure j ∧
    dirac s ∗ₘ ascConv heisenbergMeasure j = ascConv heisenbergMeasure j := by
  refine unipotentBelow_induction
    (C := fun (i : ℕ) (x : T.G) ↦
      ascConv heisenbergMeasure i ∗ₘ dirac x = ascConv heisenbergMeasure i ∧
      dirac x ∗ₘ ascConv heisenbergMeasure i = ascConv heisenbergMeasure i)
    ?_ ?_ j s hs
  · simp
  · -- `heisenbergMeasure j` absorbs `γ` and `ascConv heisenbergMeasure j` absorbs `ν`; the two
    -- measures commute
    intro j γ hγ ν ⟨asc_ν, ν_asc⟩
    obtain ⟨η_γ, γ_η⟩ := heisenbergMeasure_mconv_dirac hγ
    rw [← dirac_mconv_dirac]
    constructor
    · rw [← mconv_assoc, ascConv, mconv_assoc _ (heisenbergMeasure j), η_γ, ← ascConv,
        ascConv_heisenbergMeasure_succ, mconv_assoc, asc_ν]
    · rw [mconv_assoc, ascConv, ← mconv_assoc (dirac ν), ν_asc, ← ascConv,
        ascConv_heisenbergMeasure_succ, ← mconv_assoc, γ_η]

/-- The measure η_{<j} = η₀ ∗ ⋯ ∗ η_{j−1} is carried by `N_(<j)`. -/
lemma ae_ascConv_mem_unipotentBelow :
    ∀ᵐ x : T.G ∂ascConv heisenbergMeasure j, x ∈ T.unipotentBelow j := by
  induction j with
  | zero => simp [ascConv]
  | succ j ih =>
    exact ae_mem_mconv (ih.mono (by grind)) (ae_mem_floorUnipotent.mono fun _ hx ↦ hx.2)
      (isClosed_of_entries_eq_one mem_unipotentBelow).measurableSet

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.ComplexPlace
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The place ℂ: polar coordinates, Cartan decomposition and the measure of the hyperboloid

The archimedean instance of the local theory: the place `ℂ` and the top floor `ϱ` of the group
`New.Shape.G₁`, the unitary group of `ϱ` hyperbolic planes plus `V_ϱ = X₀ ⊕ ℂ z`, where `X₀ = ℂ^κ`
is standard and `h(z, z) = -1`. `New.RealPlace.embedH` embeds `U(X₀)` (written `U 1`) in it.
`floorGroup l` is the subgroup that fixes the basis vectors of the floors below `l`.

* `New.Floors.complexPlace`, `New.Floors.complexBasis`: `ℂ` is a place (`New.Floors.Place`); a
  hyperbolic basis of `V_ϱ`.
* `New.Floors.lintegral_eq_polar`: polar coordinates on `ℂ^κ` by the unitary group.
* `New.Floors.cellChart`, `New.Floors.cellDensity`, `New.Floors.cellLaw`: for each floor a chart
  `ℂ → G₁` (a boost at the top for `c ≠ 0`, a Weyl element otherwise), its density, and the law of
  its inverse.
* `New.Floors.cartan_decomposition`: the Cartan decomposition `U(X₀) · boost · U(X₀)` of an element
  of the top floor group whose corner entry `h(z, σ z)` has absolute value above 1.
* `New.Floors.map_orbitPoint_cellLaw_top`: polar coordinates for the measure of the hyperboloid
  `h(v, v) = -1`.

Notions from other files:
* `New.Shape.middleGram`: for a scalar N, the diagonal matrix on κ plus one point, with entries 1 on
  κ and −N at the extra point.
* `New.Floors.FloorGroups.orbitPoint`: for b ≤ ϱ and an isometry g, the vector g⁻¹f_b, where
  f = (e_0, …, e_{ϱ-1}, z) is the frame; `𝔰.top` is the position ϱ of z.
* `New.Floors.HyperbolicBasis.floorQuadricMeasure`: the measure on a quadric in V_b, a level set of
  v ↦ h(v, v) (by default h(f_b, f_b)): the image of `New.Floors.Place.quadricMeasure` under the
  basis `F.floorBasis b`.
* `New.realFrameGram`: for y in G₁, the (ϱ+1)×(ϱ+1) complex matrix Z(y) of products h(f_j, y f_l) of
  the frame with its translate.

## Relation to the literature

Known results: polar coordinates on ℂ^κ, the Cartan decomposition of a unitary group of rank one,
and the invariant measure of the hyperboloid h(v, v) = −1, here written in the coordinates of the
top floor. Source: Knapp, Lie Groups Beyond an Introduction; Helgason, Groups and Geometric
Analysis, Ch. I §5.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.Matrix _root_.Matrix _root_.Real _root_.Fintype _root_.GRHReadable.Set _root_.Set _root_.Complex _root_.ComplexConjugate _root_.GRHReadable.New.RealPlace _root_.Sum _root_.Set.Sum _root_.GRHReadable.New.Floors.FloorGroups _root_.GaussianFourier _root_.ComplexOrder _root_.GRHReadable.Function _root_.Function

variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {𝔰 : Shape}

/-! ### The top floor: Cartan decomposition and the hyperboloid -/

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Cartan decomposition of `U(V_ϱ)`, the isometry group of the form `middleGram 1` (diagonal: 1 on
X₀, indexed by κ, and −1 at z). Let `σ` fix the basis vectors of the floors below the top
(`σ ∈ floorGroup ϱ`) and let `c = h(z, σ z)`, the last diagonal entry of `realFrameGram σ`, have
`|c| > 1`. Then `σ = k w_ϱ(c) k'` for some `k`, `k'` in `U(X₀)`, embedded by `embedH` (identity off
X₀), where `w_ϱ(c)` is the boost `cellChart 𝔰 ϱ c`. -/
lemma cartan_decomposition {c : ℂ} {σ : (𝔰.middleGram (1 : ℂ)).G} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hZ : realFrameGram σ 𝔰.top 𝔰.top = c) (hc : 1 < ‖c‖) :
    ∃ k k' : U 1, σ = embedH k * cellChart 𝔰 𝔰.ϱ c * embedH k' := by
  -- The column of `σ` at `z` has `h(·,·) = -1` and entry `-c` at `z`, so its part `v` in `X₀` has
  -- `‖v‖² = ‖c‖² - 1`.
  let v (i : 𝔰.κ) : ℂ := σ.1.1 (inr (inl (inl i))) 𝔰.z
  have h_entry : σ.1.1 𝔰.z 𝔰.z = -c := by
    simp [apply_eq_one_apply_of_mem_floorGroup hσ, ← hZ, middleGram, frameGram, splitGram,
      Matrix.mul_apply]
  have h_gram : (σ.1.1ᴴ * (𝔰.middleGram (1 : ℂ)).splitGram * σ.1.1) 𝔰.z 𝔰.z =
      (𝔰.middleGram (1 : ℂ)).splitGram 𝔰.z 𝔰.z := congr_fun₂ σ.2 𝔰.z 𝔰.z
  have h_col : ∑ i : 𝔰.κ, (‖v i‖ : ℂ) ^ 2 = ‖c‖ ^ 2 - 1 := by
    simpa [apply_eq_one_apply_of_mem_floorGroup hσ, h_entry, add_neg_eq_iff_eq_add, middleGram,
      splitGram,
      Matrix.mul_apply, Matrix.one_apply, conj_mul', neg_add_eq_sub] using h_gram
  obtain ⟨u, hu⟩ : ∃ u : U 1, u.val.val *ᵥ (√(‖c‖ ^ 2 - 1) • Pi.single 𝔰.k₀ 1) = v :=
    exists_unitary_mulVec_eq _
      (by simp [← ofReal_mul, hc, h_col, dotProduct, Pi.single_apply, le_of_lt, conj_mul'])
  -- `embedH u * cellChart 𝔰 ϱ c` and `σ` take `z` to the same vector
  have h_eq : orbitPoint 𝔰.top (embedH u * cellChart 𝔰 𝔰.ϱ c)⁻¹ = orbitPoint 𝔰.top σ⁻¹ := by
    simpa [cellChart_top_of_one_le hc.le, cellBoost, h_entry,
      apply_eq_one_apply_of_mem_floorGroup hσ, orbitPoint, val_toBesselH_apply_coe,
        fromBlocks_multiply, funext_iff,
      Matrix.mul_apply, Pi.single_apply, mulVec_smul] using hu
  -- both lie in `floorGroup ϱ` and their quotient fixes `z`, so it comes from `U(X₀)`
  have h_mem := inv_mul_mem_of_orbitPoint_eq
    (mul_mem (embedH_mem_floorGroup u) cellChart_mem_floorGroup) hσ h_eq
  obtain ⟨k', hk' : (embedH u * cellChart 𝔰 𝔰.ϱ c)⁻¹ * σ = embedH k'⟩ :=
    exists_eq_toBesselH (partialUnitriangularGroup_inf_floorGroup_last.le h_mem) isUnit_one
  exact ⟨u, k', eq_mul_of_inv_mul_eq hk'⟩

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.DiscreteSeries.Bruhat.FloorFibre
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Measures of a floor below fibre measures, at the place ℂ

The group `New.Shape.G₁` is the unitary group of the complex form `h` (Gram matrix `𝔰.J₁`) with
basis `e_a`, `x_i` (`i : κ`), `z`, `e*_a`: `ϱ` hyperbolic pairs `e_a, e*_a`, the `x_i` orthonormal
and `h(z, z) = -1`. The pair of index `a` has floor `a`, `z` has floor `ϱ` and the `x_i` have floor
`ϱ + 1` (`New.Floors.FloorGroups.floorOf`); `V_b`, for a floor `b : Fin 𝔰.n` (so `b ≤ ϱ`), is
spanned by the basis vectors of floor at least `b`; `oppositeIndex` exchanges the indices of `e_a`
and `e*_a`.

A vector `y` is chosen with given products with earlier basis vectors and with a given norm
`h(y, y)`. Here `New.LeFibreMeasure μ ν π b l` says that the measure `l` is at most the fibre
measure `dμ / dν` of the map `π` over the point `b`.

## Main definitions and results

* `New.Floors.leFibreMeasure_frameVector`: for the frame vector of a floor, half the quadric measure
  of the floor is at most the fibre measure.
* `New.Floors.leFibreMeasure_dualVector`: for the dual vector, half the measure of the Heisenberg
  group of the floor is at most the fibre measure.

The factor one half arises because these measures are quotients by `d(h(y, y) / 2)`. The last
section proves that the measures of the Heisenberg groups are invariant under inversion, as is the
Haar measure of the unitary group of the span of the `x_i`, carried into `G₁`.

Notions from other files:
* `New.Floors.HyperbolicBasis.floorQuadricMeasure`: The measure on a quadric in V_b: the image of
  `New.Floors.Place.quadricMeasure` with parameter β under the basis `F.floorBasis b`.
* `New.Floors.Place.heisenbergMeasure`: The measure on the Heisenberg group of floor `a`: the image
  of `dv` times the skew measure under the map that sends `(v, β)` to the isometry with
  `e*_a ↦ e*_a + v + (β - h(v, v) / 2) e_a`. For `a ≥ ϱ` it is the unit mass at `1`.
* `New.Shape.besselFrame`: The frame `(e_0, …, e_(ϱ-1), z)`, with one vector on each floor up to
  `ϱ`.
* `New.Floors.complexPlace`: The place `ℂ`: `τ = 1/2`, `δ = i/2`, `ν` the image of Lebesgue measure
  under `r ↦ r i`, modulus `‖x‖ ^ 2`, character `x ↦ exp (x - x̄)` and constant `c = π ^ 2`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.RealPlace _root_.GRHReadable.New.Floors.FloorGroups

variable {𝔰 : Shape}

/-! ### Linear conditions and quadrics -/

/-- The map `t ↦ i t / 2` carries `dt / 2` to the measure of the place `ℂ` on the skew elements. -/
lemma measurePreserving_skewOfLevel :
    MeasurePreserving skewOfLevel ((2 : ENNReal)⁻¹ • volume) complexPlace.skewMeasure := by
  have h_half : MeasurePreserving (fun t : ℝ ↦ t / 2) ((2 : ENNReal)⁻¹ • volume) volume := by
    refine ⟨by fun_prop, ?_⟩
    simp (disch := fun_prop) only [Measure.map_smul]
    simp [div_eq_inv_mul, Real.map_volume_mul_left, smul_smul, ENNReal.inv_mul_cancel]
  have h_embed : MeasurePreserving
      (fun r : ℝ ↦ (⟨r * .I, by simp [skewAdjoint.mem_iff]⟩ : skewAdjoint ℂ))
      volume complexPlace.skewMeasure :=
    ⟨by fun_prop, rfl⟩
  exact h_embed.comp h_half

/-- Multiplication of a real number `Γ` by the skew unit `δ = i / 2` of the place `ℂ` gives
`skewOfLevel Γ = i Γ / 2`. -/
lemma skewUnitMul_eq_skewOfLevel (Γ : ℂ) (hΓ : star Γ = Γ) :
    Place.skewUnitMul Γ hΓ = skewOfLevel Γ.re := by
  have h_real : (Γ.re : ℂ) = Γ := Complex.conj_eq_iff_re.1 hΓ
  ext
  simp [skewOfLevel, h_real, field]

/-- A complex number is `t / 2 + β` with `t` real and `β` skew, and Lebesgue measure is
`dt dν(β) / 2` for the measure `ν` on the skew elements. -/
lemma measurePreserving_half_add :
    MeasurePreserving (fun p : ℝ × skewAdjoint ℂ ↦ (p.1 / 2 + p.2 : ℂ))
      (((2 : ENNReal)⁻¹ • volume).prod complexPlace.skewMeasure) volume := by
  have h_half (t : ℝ) :
      (t / 2 : ℂ) = TraceOne.element * complexPlace.skewUnit⁻¹.val * (skewOfLevel t).val := by
    simp [skewOfLevel, field]
  simp only [h_half]
  exact complexPlace.measurePreserving_split.comp (measurePreserving_skewOfLevel.prod (.id _))

/-- Let `h` be the orthogonal sum of a hyperbolic plane and a hermitian form `T` (its Gram matrix is
`planeSumGram T`). Half the measure `quadricMeasure` of the quadric `h(v, v) = t₀`, which is indexed
by `skewOfLevel t₀ = i t₀ / 2`, is at most the fibre measure `dv / dh(v, v)` (`LeFibreMeasure`)
over `t₀`. -/
lemma leFibreMeasure_quadricMeasure {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ}
    (hT : Tᴴ = T) (t₀ : ℝ) :
    LeFibreMeasure volume volume (fun v : Fin 2 ⊕ ι → ℂ ↦ (star v ⬝ᵥ planeSumGram T *ᵥ v).re) t₀
      ((2 : ENNReal)⁻¹ • Place.quadricMeasure T (skewOfLevel t₀)) := by
  have h_unit : ∀ᵐ p : (ℂ × (ι → ℂ)) × skewAdjoint ℂ ∂volume.prod complexPlace.skewMeasure,
      IsUnit p.1.1 :=
    quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_fst.ae Place.ae_isUnit)
  -- The flat charts of the quadrics `h(v, v) = t` are coordinates in which the form is `t`.
  let ψ (t : ℝ) : (ℂ × (ι → ℂ)) × skewAdjoint ℂ → Fin 2 ⊕ ι → ℂ :=
    Place.flatChart T (skewOfLevel t)
  have h_form (t : ℝ) (p : (ℂ × (ι → ℂ)) × skewAdjoint ℂ) (hp : IsUnit p.1.1) :
      (star (ψ t p) ⬝ᵥ planeSumGram T *ᵥ ψ t p).re = t := by
    rw [Place.form_flatChart hT hp]
    simp [skewOfLevel, field]
  have h_cont (p : (ℂ × (ι → ℂ)) × skewAdjoint ℂ) : Continuous fun t : ℝ ↦ ψ t p := by
    simp only [ψ, Place.flatChart, continuous_pi_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun _ ↦ by fun_prop, fun _ ↦ continuous_const⟩
  have h_integral (K : (Fin 2 ⊕ ι → ℂ) → ENNReal) (hK : Measurable K) :
      ∫⁻ t in Set.univ, ∫⁻ p, 2⁻¹ * K (ψ t p) ∂volume.prod complexPlace.skewMeasure =
        ∫⁻ v, K v := by
    have h_inner : Measurable fun β ↦ ∫⁻ v, K v ∂Place.quadricMeasure T β := by
      simp (disch := fun_prop) only [lintegral_map]
      fun_prop
    calc ∫⁻ t in Set.univ, ∫⁻ p, 2⁻¹ * K (ψ t p) ∂volume.prod complexPlace.skewMeasure
        = ∫⁻ t, ∫⁻ v, K v ∂Place.quadricMeasure T (skewOfLevel t) ∂(2 : ENNReal)⁻¹ • volume := by
          simp (disch := first | fun_prop | finiteness) only [ψ, restrict_univ,
            lintegral_const_mul', lintegral_map, lintegral_smul_measure, smul_eq_mul]
      _ = ∫⁻ β, ∫⁻ v, K v ∂Place.quadricMeasure T β ∂complexPlace.skewMeasure :=
          measurePreserving_skewOfLevel.lintegral_comp h_inner
      _ = ∫⁻ v, K v :=
          ((Place.isDisintegration_quadricMeasure hT).lintegral_eq (K ·.2) (by fun_prop)).symm
  have h_meas : Measurable ψ.uncurry := by fun_prop
  have h_form_ae (t : ℝ) : ∀ᵐ p ∂volume.prod complexPlace.skewMeasure,
      (2 : ENNReal)⁻¹ ≠ 0 → (star (ψ t p) ⬝ᵥ planeSumGram T *ᵥ ψ t p).re = t :=
    h_unit.mono fun p hp _ ↦ h_form t p hp
  simp (disch := fun_prop) only [← Measure.map_smul]
  rw [← withDensity_const]
  exact .of_coordinates (ψ := ψ) (w := fun _ _ ↦ 2⁻¹) (by fun_prop) h_meas measurable_const
    Filter.univ_mem (fun t _ ↦ h_form_ae t)
    (.of_forall fun p ↦ ⟨(h_cont p).continuousAt, continuousAt_const⟩)
    fun K hK ↦ (h_integral K hK).le

/-- Let `h` be the form with Gram matrix `J₁` and `V_b` the span of the basis vectors of floor at
least `b`, with Lebesgue measure `floorVolume b`. Half the measure `floorQuadricMeasure` of the
quadric `h(y, y) = t₀` in `V_b`, indexed by `skewOfLevel t₀ = i t₀ / 2` and taken in the
hyperbolic basis `complexBasis 𝔰`, is at most the fibre measure `dy / dh(y, y)` (`LeFibreMeasure`)
on `V_b`. -/
lemma leFibreMeasure_floorQuadric (b : Fin 𝔰.n) (t₀ : ℝ) :
    LeFibreMeasure (floorVolume b) volume
      (fun y : 𝔰.BesselIndex → ℂ ↦ (star y ⬝ᵥ 𝔰.J₁ *ᵥ y).re) t₀
      ((2 : ENNReal)⁻¹ • (complexBasis 𝔰).floorQuadricMeasure b (skewOfLevel t₀)) := by
  have h_herm : (hyperbolicGram (FloorPairs b 0) (1 : Matrix {i // i ≠ 𝔰.k₀} {i // i ≠ 𝔰.k₀} ℂ))ᴴ =
      hyperbolicGram (FloorPairs b 0) 1 := by
    simp [fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromCols_eq_fromRows_conjTranspose]
  have h_smul (μ : Measure _) : ((2 : ENNReal)⁻¹ • μ).map ((complexBasis 𝔰).floorBasis b *ᵥ ·) =
      (2 : ENNReal)⁻¹ • μ.map ((complexBasis 𝔰).floorBasis b *ᵥ ·) := by
    simp (disch := fun_prop) only [Measure.map_smul]
  rw [← (complexBasis 𝔰).map_floorBasis_volume b, ← h_smul]
  -- The floor basis pulls the form of `J₁` back to a plane plus the hyperbolic form.
  have h_form (v : Fin 2 ⊕ FloorPairs b 0 ⊕ {i // i ≠ 𝔰.k₀} ⊕ FloorPairs b 0 → ℂ) :
      (star v ⬝ᵥ planeSumGram (hyperbolicGram (FloorPairs b 0) 1) *ᵥ v).re =
        (star ((complexBasis 𝔰).floorBasis b *ᵥ v) ⬝ᵥ
          𝔰.J₁ *ᵥ (complexBasis 𝔰).floorBasis b *ᵥ v).re := by
    simp [← (complexBasis 𝔰).gram_floorBasis b, star_mulVec_dotProduct, ← Matrix.mul_assoc]
  exact .map ((leFibreMeasure_quadricMeasure h_herm t₀).congr (.of_forall h_form))
    (by fun_prop) (by fun_prop) (by fun_prop)

/-- The product `(J₁ *ᵥ y) i` of `y` with the basis vector of an index `i` of a floor below `ϱ` is
the coordinate of `y` at the opposite index. -/
lemma J₁_mulVec_apply_eq_oppositeIndex {i : 𝔰.BesselIndex} (hi : floorOf i < 𝔰.ϱ)
    (y : 𝔰.BesselIndex → ℂ) : (𝔰.J₁ *ᵥ y) i = y (oppositeIndex i) :=
  splitGram_mulVec_apply i hi

/-- The frame vector `f_b` of floor `b`, the basis vector of index `besselFrame b`. The vectors
`y` orthogonal for the form `h` of matrix `J₁` to the basis vectors of lower floors (`floorOf`)
form `V_b`. Half the measure of the quadric `h(y, y) = h(f_b, f_b)` in `V_b`, which is the default
level of `floorQuadricMeasure b`, is at most the fibre measure (`LeFibreMeasure`) of the products of
`y` with these vectors and with itself. -/
lemma leFibreMeasure_frameVector (b : Fin 𝔰.n) :
    LeFibreMeasure volume volume
      (fun y : 𝔰.BesselIndex → ℂ ↦
        (fun i : {i : 𝔰.BesselIndex // floorOf i < b} ↦ (𝔰.J₁ *ᵥ y) i, (star y ⬝ᵥ 𝔰.J₁ *ᵥ y).re))
      (fun i : {i : 𝔰.BesselIndex // floorOf i < b} ↦ 𝔰.J₁ i.1 (𝔰.besselFrame b),
        (𝔰.J₁ (𝔰.besselFrame b) (𝔰.besselFrame b)).re)
      ((2 : ENNReal)⁻¹ • (complexBasis 𝔰).floorQuadricMeasure b) := by
  have h_low (i : {i : 𝔰.BesselIndex // floorOf i < b}) : floorOf i.1 < 𝔰.ϱ := i.2.trans_le b.is_le
  have h_linear : LeFibreMeasure volume volume
      (fun (y : 𝔰.BesselIndex → ℂ) (i : {i : 𝔰.BesselIndex // floorOf i < b}) ↦ (𝔰.J₁ *ᵥ y) i) 0
      (floorVolume b) := by
    have h_compl : Set.range (Subtype.val : {i : 𝔰.BesselIndex // b ≤ floorOf i} → 𝔰.BesselIndex) =
        (Set.range fun i : {i : 𝔰.BesselIndex // floorOf i < b} ↦ oppositeIndex i)ᶜ := by
      rw [range_oppositeIndex_val, Subtype.range_coe_subtype]
      ext i
      simp [floorOf_oppositeIndex]
    have h_coords : LeFibreMeasure volume volume
        (fun (y : 𝔰.BesselIndex → ℂ) (i : {i : 𝔰.BesselIndex // floorOf i < b}) ↦
          y (oppositeIndex i)) 0 (floorVolume b) := by
      simpa [Function.comp_def] using leFibreMeasure_coords
        (involutive_oppositeIndex.injective.comp Subtype.val_injective) Subtype.val_injective
        h_compl 0
    -- The product of `y` with a basis vector of a lower floor is the opposite coordinate of `y`.
    exact h_coords.congr
      (.of_forall fun y ↦ funext fun i ↦ (J₁_mulVec_apply_eq_oppositeIndex (h_low i) y).symm)
  have h_orth :
      (fun i : {i : 𝔰.BesselIndex // floorOf i < b} ↦ 𝔰.J₁ i.1 (𝔰.besselFrame b)) = 0 := by
    funext i
    have h_floor : floorOf (oppositeIndex i.1) < b := by simp [floorOf_oppositeIndex, i.2]
    have h_ne : oppositeIndex i.1 ≠ 𝔰.besselFrame b := by grind
    simp [h_low, h_ne]
  have h_level : Place.skewUnitMul (𝔰.J₁ (𝔰.besselFrame b) (𝔰.besselFrame b)) =
      skewOfLevel (𝔰.J₁ (𝔰.besselFrame b) (𝔰.besselFrame b)).re :=
    skewUnitMul_eq_skewOfLevel _ _
  rw [h_orth, h_level]
  exact h_linear.trans (leFibreMeasure_floorQuadric b _) (by fun_prop)

/-- The norm of `dualPoint a (μ, v) = e*_a + v + μ e_a` for the form `h` of matrix `J₁` is
`2 Re μ + h(v, v)`. Here `v` lives on the indices of floor (`floorOf`) greater than `a`, and
`inclMatrix` extends it by zero. -/
lemma re_form_dualPoint (a : Fin 𝔰.ϱ) (μ : ℂ) (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) :
    (star (dualPoint a (μ, v)) ⬝ᵥ 𝔰.J₁ *ᵥ dualPoint a (μ, v)).re = 2 * μ.re +
      (star (inclMatrix ℂ Subtype.val *ᵥ v) ⬝ᵥ 𝔰.J₁ *ᵥ inclMatrix ℂ Subtype.val *ᵥ v).re := by
  -- In the expansion only the products of `e_a` with `e*_a` and of `v` with itself are nonzero.
  have h_expand : (star (dualPoint a (μ, v)) ⬝ᵥ 𝔰.J₁ *ᵥ dualPoint a (μ, v)).re = μ.re +
      (star (inclMatrix ℂ Subtype.val *ᵥ v) ⬝ᵥ 𝔰.J₁ *ᵥ inclMatrix ℂ Subtype.val *ᵥ v).re +
        μ.re := by
    simp [dualPoint, mulVec_add, mulVec_smul, inclMatrix_val_mulVec, -mulVec_mulVec]
  linarith

/-- For the form `h` of matrix `J₁`, consider the products of `y` with `e_a` and with the basis
vectors of lower floors (`floorOf`). Over their values at `e*_a` (index `eStar a`), the image of
`dμ dv` under `dualPoint a (μ, v) = e*_a + v + μ e_a` is at most the fibre measure
(`LeFibreMeasure`). -/
lemma leFibreMeasure_dualPoint (a : Fin 𝔰.ϱ) :
    LeFibreMeasure volume volume
      (fun (y : 𝔰.BesselIndex → ℂ) (i : {i : 𝔰.BesselIndex // floorOf i < a ∨ i = .inl a}) ↦
        (𝔰.J₁ *ᵥ y) i)
      (fun i : {i : 𝔰.BesselIndex // floorOf i < a ∨ i = .inl a} ↦ 𝔰.J₁ i.1 (eStar a))
      (volume.map (dualPoint a)) := by
  let I : Type := {i : 𝔰.BesselIndex // floorOf i < a ∨ i = .inl a}
  let S : Type := {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}
  let f (i : I) : 𝔰.BesselIndex := oppositeIndex i.1
  let g : Unit ⊕ S → 𝔰.BesselIndex := Sum.elim (fun _ ↦ .inl a) Subtype.val
  let c (i : I) : ℂ := 𝔰.J₁ i.1 (eStar a)
  have h_low (i : I) : floorOf i.1 < 𝔰.ϱ := by
    rcases i.2 with h | h
    · exact h.trans a.2
    · simp [h, floorOf]
  have hf : f.Injective := involutive_oppositeIndex.injective.comp Subtype.val_injective
  have h_ne (i : S) : (.inl a : 𝔰.BesselIndex) ≠ i.1 := fun h ↦ by simpa [← h] using i.2
  have hg : g.Injective :=
    (Function.injective_of_subsingleton _).sumElim Subtype.val_injective fun _ ↦ h_ne
  have h_compl : Set.range g = (Set.range f)ᶜ := by
    rw [range_oppositeIndex_val, Set.Sum.elim_range, Subtype.range_coe_subtype]
    -- For each of the four kinds of index both sides are the same inequality of floors.
    ext (i | (i | i) | i) <;> simp <;> lia
  have h_param : MeasurePreserving fun p : ℂ × (S → ℂ) ↦ Sum.elim (fun _ : Unit ↦ p.1) p.2 :=
    measurePreserving_sumElim.comp ((volume_preserving_funUnique Unit ℂ).symm.prod (.id _))
  have h_base : inclMatrix ℂ f *ᵥ c = Pi.single (eStar a) 1 := by
    have hc : c = Pi.single ⟨.inl a, .inr rfl⟩ 1 := by
      funext i
      simp [c, I, h_low, Pi.single_apply, Subtype.ext_iff, involutive_oppositeIndex.eq_iff]
    rw [hc, mulVec_single_one]
    ext i
    simp [inclMatrix, f, one_apply, Pi.single_apply]
  have h_point : dualPoint a = (fun v ↦ inclMatrix ℂ f *ᵥ c + inclMatrix ℂ g *ᵥ v) ∘
      fun p : ℂ × (S → ℂ) ↦ Sum.elim (fun _ : Unit ↦ p.1) p.2 := by
    funext p
    have h_single : inclMatrix ℂ (fun _ : Unit ↦ (.inl a : 𝔰.BesselIndex)) *ᵥ (fun _ ↦ p.1) =
        p.1 • Pi.single (.inl a) 1 := by
      ext i
      simp [inclMatrix, mulVec, dotProduct, one_apply, Pi.single_apply]
    rw [Function.comp_apply, h_base, inclMatrix_sumElim_mulVec, h_single, dualPoint, add_assoc,
      add_comm (p.1 • _)]
  rw [h_point, ← Measure.map_map (by fun_prop) h_param.measurable, h_param.map_eq]
  exact (leFibreMeasure_coords hf hg h_compl c).congr
    (.of_forall fun y ↦ funext fun i ↦ (J₁_mulVec_apply_eq_oppositeIndex (h_low i) y).symm)

/-- The real part of a skew element of `ℂ` is zero. -/
lemma re_skewAdjoint_complex (β : skewAdjoint ℂ) : (β : ℂ).re = 0 := by
  have h_neg : star (β : ℂ) = -β := skewAdjoint.mem_iff.1 β.2
  have h_re_neg : (β : ℂ).re = -(β : ℂ).re := congrArg Complex.re h_neg
  exact self_eq_neg.1 h_re_neg

/-- The integral against the image of `dμ dv` under `dualPoint a`, in the coordinates `(v, t, β)`
with `μ = t / 2 + β - q v`, for a continuous shift `q`, `t` real and `β` skew. -/
lemma lintegral_map_dualPoint (a : Fin 𝔰.ϱ)
    {q : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) → ℂ} (_hq : Continuous q)
    {K : (𝔰.BesselIndex → ℂ) → ENNReal} (hK : Measurable K) :
    ∫⁻ y : 𝔰.BesselIndex → ℂ, K y ∂volume.map (dualPoint a) =
      ∫⁻ v : { i : 𝔰.BesselIndex // a + 1 ≤ floorOf i } → ℂ,
        ∫⁻ p : ℝ × skewAdjoint ℂ, K (dualPoint a (p.1 / 2 + p.2 - q v, v))
        ∂((2 : ENNReal)⁻¹ • volume).prod complexPlace.skewMeasure := by
  symm
  calc ∫⁻ v, ∫⁻ p : ℝ × skewAdjoint ℂ, K (dualPoint a (p.1 / 2 + p.2 - q v, v))
          ∂((2 : ENNReal)⁻¹ • volume).prod complexPlace.skewMeasure
      = ∫⁻ v, ∫⁻ μ, K (dualPoint a (μ - q v, v)) :=
        lintegral_congr fun v ↦ measurePreserving_half_add.lintegral_comp
          (f := fun μ ↦ K (dualPoint a (μ - q v, v))) (by fun_prop)
    _ = ∫⁻ v, ∫⁻ μ, K (dualPoint a (μ, v)) :=
        lintegral_congr fun v ↦ lintegral_sub_right_eq_self (fun μ ↦ K (dualPoint a (μ, v))) (q v)
    _ = ∫⁻ y, K y ∂volume.map (dualPoint a) := by
        rw [lintegral_map hK (by fun_prop), volume_eq_prod, lintegral_prod_symm' _ (by fun_prop)]

/-- On the image under `dualPoint a (μ, v) = e*_a + v + μ e_a` of `dμ dv`, half the image of the
measure of the Heisenberg group of floor `a` under `u ↦ u e*_a` is at most the fibre measure
`dμ dv / dh(y, y)` (`LeFibreMeasure`) over the value `0`, for the form `h` of matrix `J₁`. Here
`eStar a` is the index of `e*_a`. -/
lemma leFibreMeasure_heisenbergMeasure (a : Fin 𝔰.ϱ) :
    LeFibreMeasure (volume.map (dualPoint a)) volume
      (fun y : 𝔰.BesselIndex → ℂ ↦ (star y ⬝ᵥ 𝔰.J₁ *ᵥ y).re) 0
      ((2 : ENNReal)⁻¹ • (complexPlace.heisenbergMeasure a).map
        fun u : 𝔰.G₁ ↦ (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ Pi.single (eStar a) 1) := by
  -- The norm is `2 Re μ + h(v, v)`; it is `t` when `μ = t / 2 + β - h(v, v) / 2` with `β` skew.
  let S : Type := {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}
  let q (v : S → ℂ) : ℂ :=
    2⁻¹ * star (inclMatrix ℂ Subtype.val *ᵥ v) ⬝ᵥ 𝔰.J₁ *ᵥ inclMatrix ℂ Subtype.val *ᵥ v
  let ψ (t : ℝ) (p : (S → ℂ) × skewAdjoint ℂ) : 𝔰.BesselIndex → ℂ :=
    dualPoint a (t / 2 + p.2 - q p.1, p.1)
  have hq : Continuous q := by fun_prop
  have hψ : Continuous ψ.uncurry := by fun_prop
  have h_zero : ψ 0 = (fun u : 𝔰.G₁ ↦ u.val.val *ᵥ Pi.single (eStar a) 1) ∘
      TraceOne.heisenbergElem a := by
    funext p
    have h_orth : star (inclMatrix ℂ Subtype.val *ᵥ p.1) ⬝ᵥ 𝔰.J₁ *ᵥ Pi.single (eStar a) 1 = 0 := by
      simp [inclMatrix_val_mulVec]
    rw [Function.comp_apply, heisenbergElem_mulVec, h_orth]
    simp [ψ, q, dualPoint]
  have h_norm (t : ℝ) (p : (S → ℂ) × skewAdjoint ℂ) : (star (ψ t p) ⬝ᵥ 𝔰.J₁ *ᵥ ψ t p).re = t := by

    have h_re : (t / 2 + p.2 - q p.1 : ℂ).re = t / 2 -
        (star (inclMatrix ℂ Subtype.val *ᵥ p.1) ⬝ᵥ
          𝔰.J₁ *ᵥ inclMatrix ℂ Subtype.val *ᵥ p.1).re / 2 := by
      simp [q, re_skewAdjoint_complex, div_eq_inv_mul, -mulVec_mulVec]
    rw [re_form_dualPoint, h_re]
    ring
  rw [Place.heisenbergMeasure, dite_eq_left a.2, Measure.map_map (by fun_prop) (by fun_prop),
    ← h_zero]
  simp (disch := fun_prop) only [← Measure.map_smul]
  rw [← withDensity_const]
  refine .of_coordinates (w := fun _ _ ↦ 2⁻¹) (by fun_prop) hψ.measurable measurable_const
    Filter.univ_mem (fun t _ ↦ .of_forall fun p _ ↦ h_norm t p)
    (.of_forall fun p ↦ ⟨(hψ.uncurry_right p).continuousAt, continuousAt_const⟩)
    fun K hK ↦ le_of_eq ?_
  calc ∫⁻ t : ℝ in Set.univ, ∫⁻ p, 2⁻¹ * K (ψ t p) ∂volume.prod complexPlace.skewMeasure
      = 2⁻¹ * ∫⁻ t : ℝ, ∫⁻ v : S → ℂ, ∫⁻ β, K (ψ t (v, β)) ∂complexPlace.skewMeasure := by
        simp (disch := first | fun_prop | finiteness) only [restrict_univ, lintegral_const_mul',
          lintegral_prod]
    _ = 2⁻¹ * ∫⁻ v : S → ℂ, ∫⁻ t : ℝ, ∫⁻ β, K (ψ t (v, β)) ∂complexPlace.skewMeasure := by
        rw [lintegral_lintegral_swap (by fun_prop)]
    _ = ∫⁻ v, ∫⁻ p : ℝ × skewAdjoint ℂ, K (ψ p.1 (v, p.2))
          ∂((2 : ENNReal)⁻¹ • volume).prod complexPlace.skewMeasure := by
        simp (disch := first | fun_prop | finiteness) only [prod_smul_left,
          lintegral_const_mul', lintegral_prod, lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ y, K y ∂volume.map (dualPoint a) := (lintegral_map_dualPoint a hq hK).symm

/-- The dual vector `e*_a` of floor `a`, of index `eStar a`. For the form `h` of matrix `J₁`, on the
isotropic vectors `y` with `h(e_a, y) = 1` that are orthogonal to the basis vectors of lower floors
(`floorOf`), half the image of the measure of the Heisenberg group under `u ↦ u e*_a` is at most the
fibre measure (`LeFibreMeasure`) of the products of `y` with these vectors, with `e_a` and with
itself. -/
lemma leFibreMeasure_dualVector (a : Fin 𝔰.ϱ) :
    LeFibreMeasure volume volume
      (fun y : 𝔰.BesselIndex → ℂ ↦
        (fun i : {i : 𝔰.BesselIndex // floorOf i < a ∨ i = .inl a} ↦ (𝔰.J₁ *ᵥ y) i,
          (star y ⬝ᵥ 𝔰.J₁ *ᵥ y).re))
      (fun i : {i : 𝔰.BesselIndex // floorOf i < a ∨ i = .inl a} ↦ 𝔰.J₁ i.1 (eStar a), 0)
      ((2 : ENNReal)⁻¹ • (complexPlace.heisenbergMeasure a).map
        fun u : 𝔰.G₁ ↦ (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ Pi.single (eStar a) 1) :=
  (leFibreMeasure_dualPoint a).trans (leFibreMeasure_heisenbergMeasure a) (by fun_prop)

/-! ### Inversion -/

/-- The image under inversion of the convolution `μ ∗ₘ ν` of two s-finite measures is the
convolution of their images in the opposite order. -/
lemma inv_mconv {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μ ν : Measure G) [SFinite μ] [SFinite ν] : (μ ∗ₘ ν).inv = ν.inv ∗ₘ μ.inv := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [Measure.inv, lintegral_map hf measurable_inv, lintegral_mconv (by fun_prop),
    lintegral_lintegral_swap (by fun_prop), lintegral_mconv hf]
  -- Both sides are now double integrals; unfold the two inverted measures.
  simp (disch := fun_prop) only [Measure.inv, lintegral_map, _root_.mul_inv_rev]
  rw [lintegral_map (by fun_prop) measurable_inv]

/-- The Haar measure of the unitary group of the span of the vectors `x_i`, carried into `G₁` by
`embedH`, is invariant under inversion. -/
instance instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume : (volume.map (embedH (𝔰 := 𝔰))).IsInvInvariant where
  inv_eq_self := by
    have h_comm : Inv.inv ∘ embedH (𝔰 := 𝔰) = embedH ∘ Inv.inv :=
      funext fun h ↦ (map_inv (toBesselH 𝔰 1) h).symm
    rw [Measure.inv, Measure.map_map measurable_inv (by fun_prop), h_comm,
      ← Measure.map_map (by fun_prop) measurable_inv, map_inv_eq_self]

/-- The measure of the Heisenberg group of floor `l` in `G₁` (the unit mass at `1` for `l ≥ ϱ`) is
invariant under inversion. -/
instance instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure (l : ℕ) : (complexPlace.heisenbergMeasure l : Measure 𝔰.G₁).IsInvInvariant := by
  refine ⟨?_⟩
  by_cases hl : l < 𝔰.ϱ
  swap
  · simp [Place.heisenbergMeasure, hl, Measure.inv]
  · rw [Place.heisenbergMeasure, dite_eq_left hl]
    -- Inversion sends the parameters `(v, β)` to `(-v, c - β)`, with `c` independent of `β`.
    refine ext_of_lintegral _ fun f hf ↦ ?_
    have h_meas : Measurable (TraceOne.heisenbergElem (T := 𝔰.middleGram (1 : ℂ)) ⟨l, hl⟩) :=
      continuous_heisenbergElem.measurable
    simp (disch := fun_prop) only [Measure.inv, lintegral_map]
    rw [lintegral_prod _ (Measurable.aemeasurable (by fun_prop)),
      lintegral_prod _ (Measurable.aemeasurable (by fun_prop)), ← lintegral_neg_eq_self]
    refine lintegral_congr fun v ↦ ?_
    simp only [heisenbergElem_inv, neg_neg]
    exact lintegral_sub_left_eq_self (fun β ↦ f (TraceOne.heisenbergElem ⟨l, hl⟩ (v, β))) _

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.Lib.GaloisRep.Main.SelmerModules
attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Selmer modules, Tate twists, components of cocycles and places above a prime

`E` is a CM field and `Ω ⊇ E` is an algebraic closure of `ℚ`. The class `New.CMFieldWithRoot5040`
bundles these hypotheses on `E` with a primitive root of unity of order `5040`. Linear conditions on
functions `Gal(Ω/E) → n → B` are sets of relations, and `New.obeying R B` is the module of functions
that obey all of `R`. Over `ℚ` we define modules of cocycles for the inverses of characters
`Υ = cyc ^ e * ψ`, into which Selmer groups over cyclotomic fields decompose, and we prove basic
facts on places of `Ω` above a rational prime for use with Gauss sums.

## Main definitions and results

* `New.IsFromU1`: Galois characters that come from idele class characters through `x ↦ x / x̄`.
* `New.selmerModule`: locally constant cocycles, unramified outside `S`, that obey the relations
  `L`.
* `New.Selmer.tateTwist`, `New.Selmer.shaOdd`: the Tate twist `Λ(-e)` and a module of cocycles that
  for `e ≠ 0` describes the odd part of `Ш¹`.
* `New.cyclotomicPowDirichlet l e ψ`: the character of `Gal(Ω/ℚ)` with values in `Oˣ` that is the
  `e`-th power of the `l`-adic cyclotomic character times the Dirichlet character `ψ` modulo `N`.
  The latter is read through the action on `N`-th roots of unity.
* `New.OddPart.component l e ψ ν`: the component for `Υ = cyc ^ e * ψ`, with values in `O / l ^ ν`.

Notions from other files:
* `New.cyclotomicChar`, `New.cyclotomicCharIn Λ`: the `ℓ`-adic cyclotomic character `cyc`, with
  values in `ℤ_[ℓ]ˣ` and in `Λˣ`.
* `New.cycloGalGroup`: The subgroup of Gal(ℚ̄/ℚ) fixing all N-th roots of unity: the absolute Galois
  group of ℚ(ζ_N).
* `New.IsPlaceOver`: The valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `Set.conjClosure`: The set S ∪ S̄ of the finite places in S and their complex conjugates.

## Relation to the literature

Known; see `Lib.Cyclotomic.OddSha`, `Lib.ClassField.Global.CMSplittingCharacters`,
`Lib.Cyclotomic.Kolyvagin.ReciprocityComponentBounds`,
`Lib.ClassField.GaloisCohomology.KummerCyclicClasses` and `Lib.ClassField.Places.LocalFields` for
sources.
-/

noncomputable section

/-!
## Selmer modules, Tate twists and the odd part of Ш

* `New.cmConj`, `New.conjGal`: a chosen complex conjugation `c` and the map `g ↦ c g c`.
-/

namespace New.OddPart

/-!
## Locally constant cocycles and the components for `Υ = cyc ^ e * ψ`

* `New.OddPart.inertiaOff N l T`: inertia over `ℚ(μ_N)` at the places above neither `l` nor a prime
  of `T`.
-/

/-!
## Places of ℚ̄ above a rational prime

Places are valuation subrings `B`, and `B.valuation q < 1` says that `B` lies above `q`.
-/

section LocalBasics

/-- The action of `Gal(Ω/ℚ)` on `Ω^×`, written additively. -/
noncomputable abbrev galUnitsRep : Representation ℤ Gal(Ω/ℚ) (DiscreteUnits Ω) := unitsRep

end LocalBasics

end New.OddPart

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Levels
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Place data, floor measures and depth

A place datum `F` fixes a unit M, a compact set K and a basis adapted to the frame. The group
measure is built floor by floor: floor `l ≤ ϱ` chooses the frame vector f_l on its quadric and an
element of the Heisenberg group along it, and floor ϱ + 1 carries the measure of H. The letters
Y^(l), K and M are those of the head of `New.Spanning.Frames.Lengths`.

Notions from other files:
* G = `T.G` is the unitary group of `T.splitGram`, a hermitian form with ϱ = `𝔰.ϱ` hyperbolic pairs
  e_a, e*_a; its basis vectors are indexed by `𝔰.BesselIndex`, and n = `𝔰.n` is ϱ + 1.
* G^(l) = `floorGroup l` is the group of isometries that fix the basis vectors of floor below l;
  H = `besselH` is G^(ϱ+1).
* R^(l) = `partialUnitriangularGroup l` is the group of isometries that are unitriangular on the
  first l frame vectors, and U = `besselU` is the Bessel unipotent group.
* `orbitPoint b g` is the vector g⁻¹ f_b, where f_b is the frame vector of floor b, and
  `F.floorQuadricMeasure b` is the measure on the quadric through f_b.
* η_l = `heisenbergMeasure l` is the measure of the Heisenberg group of floor l, and `weylLaw l` is
  a measure carried by the inverse Weyl elements of floor l.

## Main definitions and results

* `New.Floors.PlaceData`, `New.Floors.PlaceData.floorMeasure`, `New.Floors.PlaceData.groupMeasure`:
  the data and the measures.
* `New.Floors.PlaceData.IsNear`, `New.Floors.PlaceData.IsStable`,
  `New.Floors.PlaceData.stableProducts`, `New.Floors.PlaceData.depth`,
  `New.Floors.PlaceData.depthWeight`: points near K, stable vectors, their products with e_a, depth
  and the weight.
* `New.Floors.PlaceData.measurePreserving_orbitPoint`: a floor measure maps to the measure of the
  quadric.
* `New.Floors.PlaceData.partialGroupMeasure_mconv_dirac`,
  `New.Floors.PlaceData.lintegral_partialGroupMeasure_weylElem_inv_mul`: invariance on the right,
  and invariance under a Weyl element on the left for the lower floors, for integrals of functions
  fixed on the left by G^(j), when the group measure is Haar.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

section LevelGauge

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.BesselIndex _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.Function _root_.Function _root_.Filter

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] {𝔰 : Shape} (T : 𝔰.Form A) (m : ℕ)
  [IsHermitianUnit T.splitGram] {l i j : ℕ}

/-!
## Place data, floor measures and their invariance

`New.Floors.descConv σ a i` is the convolution `σ (a + i - 1) ∗ ⋯ ∗ σ a`, and `η_l` is
`New.Floors.Place.heisenbergMeasure l`.
-/

variable {ι T m} {ν ρ : Measure T.G} [SFinite ν] [SFinite ρ]
  {s : T.G} {S : Subgroup T.G} {f Φ : T.G → ℝ≥0∞} (F : PlaceData ι T m) (b : Fin 𝔰.n)

namespace PlaceData

variable {F}

/-- The convolution θ_{ϱ+1} ∗ ⋯ ∗ θ_l of the floor measures from floor `l` on is the convolution
from floor `l + 1` on, convolved with θ_l = `F.floorMeasure l`. -/
lemma quotientMeasureFrom_eq_succ_mconv :
    F.quotientMeasureFrom l = F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l := by
  obtain hl | hl : l < 𝔰.ϱ + 2 ∨ 𝔰.ϱ + 2 ≤ l := lt_or_ge l (𝔰.ϱ + 2)
  · rw [quotientMeasureFrom, show 𝔰.ϱ + 2 - l = 𝔰.ϱ + 2 - (l + 1) + 1 by lia, descConv]
  · -- all three measures are the Dirac measure at 1
    have h_dirac : F.floorMeasure l = dirac 1 := by grind [floorMeasure]
    rw [h_dirac, mconv_dirac_one, quotientMeasureFrom, quotientMeasureFrom,
      Nat.sub_eq_zero_of_le hl,
      Nat.sub_eq_zero_of_le (hl.trans l.le_succ), descConv, descConv]

/-- Let l < ϱ = `𝔰.ϱ`, the number of hyperbolic pairs, and let θ_a = `F.floorMeasure a`. Then
θ_{l+i} ∗ ⋯ ∗ θ_l equals `weylLaw l` ∗ (θ_{l+i} ∗ ⋯ ∗ θ_{l+1}) ∗ η_l. Here `weylLaw l` is carried by
the inverses of the elements `floorWeyl l c` that swap the lines of e_l and e*_l, and
η_l = `heisenbergMeasure l` is the Haar measure of the Heisenberg group attached to e_l. -/
lemma descConv_floorMeasure_succ {F : PlaceData ι T m} (h : l < 𝔰.ϱ) :
    descConv F.floorMeasure l (i + 1) =
      (weylLaw l ∗ₘ descConv F.floorMeasure (l + 1) i) ∗ₘ heisenbergMeasure l := by
  -- `weylLaw l` commutes with the higher floors, which are carried by `G^(l+1)`
  have h_comm :
      descConv F.floorMeasure (l + 1) i ∗ₘ weylLaw l =
        weylLaw l ∗ₘ descConv F.floorMeasure (l + 1) i := by
    refine mconv_comm_of_ae ((ae_descConv_mem ae_floorMeasure_mem).mono fun s hs ↦ ?_)
    have h_commute (c : A) : (floorWeyl l c : T.G)⁻¹ * s = s * (floorWeyl l c)⁻¹ :=
      (commute_weylOn (by lia) hs).inv_left.eq
    simp (disch := fun_prop) [dirac_mconv, mconv_dirac, Measure.map_map, comp_def, h_commute]
  rw [descConv, floorMeasure, ite_eq_left h, ← mconv_assoc, h_comm]

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- Let j < ϱ and let w_j(c) = `floorWeyl j c` be the Weyl element of floor j with unit parameter
c. The diagonal elements `weylRatio (j + 1) p q` and `weylRatio j p q`, with entries p_a / q_a at
the e_a, differ by a factor that takes w_j((p_j / q_j) c)⁻¹ to w_j(c)⁻¹. -/
lemma weylRatio_succ_mul_floorWeyl_inv (hj : j < 𝔰.ϱ) (p q : ℕ → Aˣ) (c : Aˣ) :
    weylRatio (j + 1) p q * (floorWeyl j ((p j / q j).val * c : A))⁻¹ =
      (weylRatio j p q * (floorWeyl j (c : A))⁻¹ : T.G) := by
  -- Compare the entries: both sides are a diagonal matrix times a monomial matrix. The `simp` call
  -- writes the entries as case distinctions on the floor and level of the two indices.
  ext a b
  simp [coe_weylRatio, floorWeyl, weylOn, division_def, Ring.mul_inverse_rev]
  grind [Units.inv_mul, =_ star_mul, oppositeIndex_involutive_and_floorOf_level]

/-- Let j ≤ ϱ = `𝔰.ϱ`, the number of hyperbolic pairs e_a, e*_a, and let `weylRatio j p q` be the
diagonal isometry that scales e_a by p_a / q_a for a < j. Left translation by it multiplies the
integral of a measurable Φ ≥ 0 for `F.quotientMeasureFrom 0`, the convolution of all the measures
`F.floorMeasure a`, by the product over a < j of |p_a / q_a| ^ (k + 2 (ϱ - a)). Here k = `𝔰.k` and
|·| is the `modulus` of the ring `A`, the factor by which a unit scales its volume. -/
lemma lintegral_weylRatio_mul {Φ : T.G → ℝ≥0∞} {F : PlaceData ι T m} {p q : ℕ → Aˣ} (hj : j ≤ 𝔰.ϱ)
    (hΦ : Measurable Φ) :
    ∫⁻ x : T.G, Φ (weylRatio j p q * x) ∂F.quotientMeasureFrom 0 =
      (∏ a ∈ Finset.range j, modulus (p a / q a).val ^ (𝔰.k + 2 * (𝔰.ϱ - a))) *
        ∫⁻ x : T.G, Φ x ∂F.quotientMeasureFrom 0 := by
  induction j with
  | zero => simp [weylRatio]
  | succ j ih =>
    -- split off the Weyl element of floor `j`; `μ` is the rest of the convolution
    let μ : Measure T.G :=
      descConv F.floorMeasure (j + 1) (𝔰.ϱ - j + 1) ∗ₘ heisenbergMeasure j ∗ₘ
        descConv F.floorMeasure 0 j
    have hμ : F.quotientMeasureFrom 0 = weylLaw j ∗ₘ μ := by
      rw [quotientMeasureFrom, show 𝔰.ϱ + 2 - 0 = j + (𝔰.ϱ - j + 1 + 1) by lia,
        descConv_add, zero_add, descConv_floorMeasure_succ hj, mconv_assoc, mconv_assoc]
    -- integrate first over the parameter `c` of that Weyl element
    have h_split (Ψ : T.G → ℝ≥0∞) (hΨ : Measurable Ψ) :
        ∫⁻ x : T.G, Ψ x ∂F.quotientMeasureFrom 0 =
          ∫⁻ c : A, P.modulus c ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (j + 1))) *
            ∫⁻ y : T.G, Ψ ((floorWeyl j c)⁻¹ * y) ∂μ := by
      rw [hμ, lintegral_mconv hΨ, lintegral_map (by fun_prop) (by fun_prop),
        lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
      simp only [Pi.mul_apply]
    -- rescaling the parameter of the Weyl element by `r` absorbs the new factor
    set r : Aˣ := p j / q j with hr
    have h_shift (c : Aˣ) :
        weylRatio (j + 1) p q * (floorWeyl j (r * c : A))⁻¹ =
          (weylRatio j p q * (floorWeyl j (c : A))⁻¹ : T.G) :=
      weylRatio_succ_mul_floorWeyl_inv hj p q c
    have h_exp : 𝔰.k + 2 * (𝔰.ϱ - j) = 𝔰.k + 1 + 2 * (𝔰.ϱ - (j + 1)) + 1 := by lia
    have hΦ_shift (n : ℕ) : Measurable fun x : T.G ↦ Φ (weylRatio n p q * x) := by fun_prop
    -- by induction it suffices to compare the translations by the elements of length `j + 1`, `j`
    rw [Finset.prod_range_succ_comm, ← hr, mul_assoc, ← ih (by lia), h_split _ (hΦ_shift (j + 1)),
      h_split _ (hΦ_shift j)]
    -- substitute `r * c` for `c` on the left, which costs the factor `modulus r`
    rw [lintegral_eq_mul_lintegral_map (map_mul_volume r) (modulus_ne_zero r) (modulus_ne_top r),
      lintegral_map (by fun_prop) (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    -- almost every parameter is a unit, where `h_shift` applies
    refine lintegral_congr_ae (ae_isUnit.mono ?_)
    rintro _ ⟨c, rfl⟩
    simp [h_exp, h_shift, mul_pow, ← mul_assoc, pow_succ']

/-- The convolution `F.partialGroupMeasure l i` of the Heisenberg and floor measures of the `i`
floors from `l` on is carried by G^(l) = `floorGroup l`, the isometries fixing the basis vectors of
floor below `l`. -/
lemma ae_partialGroupMeasure_mem {F : PlaceData ι T m} :
    ∀ᵐ x : T.G ∂F.partialGroupMeasure l i, x ∈ floorGroup l := by
  have h_heisenberg {a : ℕ} : ∀ᵐ x : T.G ∂heisenbergMeasure a, x ∈ floorGroup a :=
    ae_mem_floorUnipotent.mono fun x hx ↦ hx.1
  exact ae_descConv_mem (ae_mem_mconv h_heisenberg ae_floorMeasure_mem)

/-- Let η_a = `heisenbergMeasure a` and θ_a = `F.floorMeasure a`. The measure
`F.partialGroupMeasure 0 j` = (η_{j−1}∗θ_{j−1}) ∗ ⋯ ∗ (η₀∗θ₀) equals the ascending convolution η₀ ∗
⋯ ∗ η_{j−1} convolved with the descending convolution θ_{j−1} ∗ ⋯ ∗ θ₀. -/
lemma partialGroupMeasure_zero_eq {F : PlaceData ι T m} :
    F.partialGroupMeasure 0 j = ascConv heisenbergMeasure j ∗ₘ descConv F.floorMeasure 0 j := by
  induction j with
  | zero => simp [descConv, ascConv]
  | succ j ih =>
    -- `F.floorMeasure j` is carried by `floorGroup j`, so it commutes with the lower
    -- `heisenbergMeasure`.
    have h_comm :
        F.floorMeasure j ∗ₘ ascConv heisenbergMeasure j =
          ascConv heisenbergMeasure j ∗ₘ F.floorMeasure j :=
      mconv_comm_of_ae (F.ae_floorMeasure_mem.mono ascConv_heisenbergMeasure_dirac_comm)
    calc F.partialGroupMeasure 0 (j + 1)
        = (heisenbergMeasure j ∗ₘ F.floorMeasure j) ∗ₘ F.partialGroupMeasure 0 j := by
          simp only [partialGroupMeasure, descConv_succ]
      _ = heisenbergMeasure j ∗ₘ ((F.floorMeasure j ∗ₘ ascConv heisenbergMeasure j) ∗ₘ
            descConv F.floorMeasure 0 j) := by
          simp only [ih, mconv_assoc]
      _ = ascConv heisenbergMeasure (j + 1) ∗ₘ descConv F.floorMeasure 0 (j + 1) := by
          simp only [h_comm, descConv_succ, ascConv_heisenbergMeasure_succ, mconv_assoc]

end PlaceData

end LevelGauge

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Correlations
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.HyperbolicBasis end GRHReadable.New.Floors.HyperbolicBasis
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The scale, near points and partial correlations

The structure `New.Floors.Gauge` collects the few facts about a place that the estimates use. A
correlation is a kernel on pairs of points with a character law; integrating it over the floors from
`l` on gives the partial correlations. The letters G^(l), R^(l), U_(<l) are those of the head of
`New.Spanning.Frames.Lengths`, and K, M those of `New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.Gauge`, `New.Floors.Gauge.positionsOfSize`: a scale with its constant Λ =
  `Γ.loss`, and the close positions.
* `New.Floors.PlaceData.IsPairingKernel`, `New.Floors.PlaceData.partialCorrelation`: kernels and
  partial correlations.
* `New.Floors.PlaceData.weightedSquare`, `New.Floors.PlaceData.weightedSquareIntegral`: the second
  moments of one frame.
* `New.Floors.Gauge.isBalanced_of_isNear`: near points are balanced.

Notions from other files:
* `New.Floors.PlaceData`: the data of a place, among them the level M = `F.levelUnit`, the compact
  set K = `F.boxSet` of the unitary group G = `T.G`, and the set `F.positions` of the elements by
  which the second point of a pair differs from the first.
* `New.Floors.PlaceData.IsNear`: g is near at j if R^(j) g meets K, for R^(j) =
  `partialUnitriangularGroup j`.
* `New.Floors.PlaceData.floorMeasure`, `New.Floors.PlaceData.quotientMeasureFrom`: the measure of
  floor l on G^(l) = `floorGroup l`, and the convolution of the measures of the floors from l on.
* `New.Floors.Size`: a filtration `ofSize i` of the numbers by size; a vector or a matrix has size i
  if all its entries have.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

section LevelGauge

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.BesselIndex _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.Function _root_.Function _root_.Filter

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {𝔰 : Shape} {T : 𝔰.Form A} {m : ℕ}
  [IsHermitianUnit T.splitGram] (F : PlaceData ι T m)

namespace PlaceData

variable (j : ℕ) (k : T.G → T.G → ℂ) (w x g y : T.G) (K : ℝ≥0∞)

/-- For every g, the integral of c(σ g) for the measure of floor j, over the σ with σ g near at
j + 1 (`IsNear`), is at most the bound `K` (a number, not the compact set `F.boxSet`). -/
def FloorMassLe (c : T.G → ℝ≥0∞) : Prop :=
  ∀ g : T.G,
    ∫⁻ σ : T.G in {σ : T.G | F.IsNear (j + 1) (σ * g)}, c (σ * g) ∂F.floorMeasure j ≤ K

/-- The integral of `F.weightedSquareSum k x j`, the sum of the weighted squared correlations from
floor j on, over the floors below j. -/
def weightedSquareIntegral : ℝ≥0∞ := ∫⁻ g : T.G,
  F.weightedSquareSum k x j g ∂descConv F.floorMeasure 0 j

end PlaceData

end LevelGauge

end New.Floors

end

section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.HyperbolicBasis _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m i j : ℕ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {b : Fin 𝔰.n} {g x σ ξ : T.G}

/-- Coordinates of a Heisenberg element. Let n = `heisenbergElem a t` have the parameters
t = (ω, β) on floor a, so that (n - 1) e*_a = ω + (β - τ ⟨ω, ω⟩) e_a, where τ = `element` has trace
one and ω is extended by zero. If v differs from (n - 1) e*_a only in the coordinates e_b, b < a
(`CongrBelow`), and v / u has size i, then ω / u and (β - τ ⟨ω, ω⟩) / u have size i. -/
lemma Size.mem_vecsOfSize_of_congrBelow_heisenbergElem {S : Size T} {u : Aˣ}
    {t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A} {v : 𝔰.BesselIndex → A}
    (h_congr : CongrBelow a
      (((heisenbergElem (T := T) a t).val.val - 1) *ᵥ Pi.single (eStar a) 1) v)
    (h_short : u⁻¹.val • v ∈ S.vecsOfSize i) :
    u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1 ∈ S.vecsOfSize i ∧
    u⁻¹ * (t.2.val - element * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ
      T.splitGram *ᵥ inclMatrix A Subtype.val *ᵥ t.1) ∈ S.ofSize i := by
  set ω : 𝔰.BesselIndex → A := inclMatrix A Subtype.val *ᵥ t.1 with hω
  have hω_low (k : 𝔰.BesselIndex) (hk : floorOf k ≤ a) : ω k = 0 := by
    simp [hω, inclMatrix_val_mulVec, hk.not_gt]
  have h_column : ((heisenbergElem (T := T) a t).val.val - 1) *ᵥ Pi.single (eStar a) 1 =
      ω + (t.2.val - element * star ω ⬝ᵥ T.splitGram *ᵥ ω) • Pi.single (inl a) 1 := by
    rw [sub_mulVec, one_mulVec, heisenbergElem_mulVec, ← hω]
    simp [splitGram_col, hω_low, add_assoc]
  rw [h_column] at h_congr
  have h_inl : v (inl a) = t.2.val - element * star ω ⬝ᵥ T.splitGram *ᵥ ω := by
    simp [h_congr (inl a) le_rfl, hω_low]
  refine ⟨fun k ↦ ?_, by simpa [h_inl] using h_short (inl a)⟩
  by_cases hk : floorOf k ≤ a
  · simp [hω_low k hk, S.zero_one_mem_ofSize]
  · have h_ne : k ≠ inl a := fun h ↦ hk (by simp [h])
    have h_level : a ≤ BesselIndex.level k := by grind [floorOf_level_cases k]
    have hv : v k = ω k := by simp [h_congr k h_level, h_ne]
    simpa [hv] using h_short k

omit [StarRing A] [TopologicalSpace A] [MeasureSpace A] [Place A] in
/-- The vector e*_a is orthogonal to the e_b with b < a. -/
lemma isOrthogonalBelow_single_eStar (a : Fin 𝔰.ϱ) :
    IsOrthogonalBelow a (Pi.single (eStar a) (1 : A) : 𝔰.BesselIndex → A) :=
  fun b hb ↦ Pi.single_eq_of_ne (by grind) 1

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- For n in G^(a) = `floorGroup a` and ν in U_(<a) = `unipotentBelow a`, the vector (ν n - 1) e*_a
differs from (n - 1) e*_a only in the coordinates e_b, b < a. -/
lemma congrBelow_sub_one_mulVec {n ν : T.G} (hn : n ∈ floorGroup a) (hν : ν ∈ unipotentBelow a) :
    CongrBelow a ((n.val.val - 1) *ᵥ Pi.single (eStar a) 1)
      (((ν * n).val.val - 1) *ᵥ Pi.single (eStar a) 1) := by
  have h_orth : IsOrthogonalBelow a (n.val.val *ᵥ Pi.single (eStar a) (1 : A)) :=
    (isOrthogonalBelow_single_eStar a).mulVec (mem_partialUnitriangularGroup_of_mem_floorGroup hn)
      le_rfl
  intro k hk
  have h_fix : ((ν * n).val.val *ᵥ Pi.single (eStar a) (1 : A)) k =
      (n.val.val *ᵥ Pi.single (eStar a) (1 : A)) k := by
    rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec]
    exact h_orth.congrBelow_mulVec hν k hk
  rw [sub_mulVec, sub_mulVec, Pi.sub_apply, Pi.sub_apply, h_fix]

namespace Gauge

/-- The set of vectors all of whose entries have size `j` for the gauge `Γ` is measurable. -/
lemma measurableSet_vecsOfSize {n : Type} [Fintype n] : MeasurableSet (Γ.vecsOfSize (n := n) j) :=
  .univ_pi' fun _ ↦ (Γ.isCompact_ofSize j).measurableSet

/-- If the isometry g is near at j for the place datum `F`, each vector e_a (`a : Fin 𝔰.ϱ`) with
a < j is balanced at g for the gauge `Γ` of `F` with exponent 5: some lift of e_a and some dual of
e_a are moved by g⁻¹ to vectors of size 5. -/
lemma isBalanced_of_isNear (h_near : F.IsNear j g) (ha : a < j) : Γ.IsBalanced g a 5 := by
  -- If `ξ g` lies in the box, take the lift `ξ⁻¹ e_a` and the dual `ξ⁻¹ e*_a`; read at `g`, they
  -- are columns of `(ξ g)⁻¹`.
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ partialUnitriangularGroup j, ξ * g ∈ F.boxSet := h_near
  have h_size : Γ.HasMatrixSize 5 (ξ * g)⁻¹.val.val := (Γ.hasMatrixSize_boxSet h_box).inv
  have h_col (k : 𝔰.BesselIndex) : Γ.LengthLeAt g 5 (ξ⁻¹.val.val *ᵥ Pi.single k 1) := by
    intro i
    rw [mulVec_mulVec]
    simpa using h_size i k
  have h_orth : IsOrthogonalBelow a (Pi.single (eStar a) (1 : A) : 𝔰.BesselIndex → A) :=
    isOrthogonalBelow_single_eStar a
  have h_lift : CongrBelow a (Pi.single (inl a) 1) (ξ⁻¹.val.val *ᵥ Pi.single (inl a) 1) := by
    intro k hk
    simpa [Matrix.one_apply, Pi.single_apply] using
      mem_partialUnitriangularGroup.1 (inv_mem hξ) k (inl a) hk (.inl ⟨ha, ha⟩)
  have h_dual : (ξ⁻¹.val.val *ᵥ Pi.single (eStar a) (1 : A)) (eStar a) = 1 := by
    simpa using partialUnitriangularGroup_mulVec_eStar (inv_mem hξ) ha h_orth
  exact ⟨⟨_, h_lift, h_col (inl a)⟩, _, h_orth.mulVec (inv_mem hξ) ha.le, h_dual, h_col (eStar a)⟩

/-- Coordinates of a frame vector. Let g have size i for the gauge `Γ` of the place datum `F`, let σ
lie in G^(b) = `floorGroup b`, and let σ g be near at b + 1. Then `orbitPoint b σ`, the image under
σ⁻¹ of the frame vector number b, has size i + 6. Size i means that all entries lie in
`Γ.ofSize i`. -/
lemma orbitPoint_mem_vecsOfSize (hσ : σ ∈ floorGroup b) (hg : Γ.HasMatrixSize i g.val.val)
    (h_near : F.IsNear (b + 1) (σ * g)) : orbitPoint b σ ∈ Γ.vecsOfSize (i + 6) := by
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ partialUnitriangularGroup (b + 1), ξ * (σ * g) ∈ F.boxSet := h_near
  intro k
  -- The vector is cut from a column of `σ⁻¹ * ξ⁻¹ = g * (ξ * (σ * g))⁻¹`, of size `i + 5 + 1`.
  have h_size : Γ.HasMatrixSize (i + 6) (σ⁻¹ * ξ⁻¹).val.val := by
    have h_eq : σ⁻¹ * ξ⁻¹ = g * (ξ * (σ * g))⁻¹ := by group
    rw [h_eq, Subgroup.coe_mul, Units.val_mul]
    exact hg.mul (Γ.hasMatrixSize_boxSet h_box).inv
  have h_col : orbitPoint b σ k =
      if floorOf k < b then 0 else (σ⁻¹ * ξ⁻¹).val.val k (𝔰.besselFrame b) := by
    rw [orbitPoint, mulVec_single_one]
    exact floorGroup_apply_besselFrame (inv_mem hσ) (inv_mem hξ) k
  rw [h_col]
  split_ifs
  · simp [zero_one_mem_ofSize]
  · exact h_size k (𝔰.besselFrame b)

end Gauge

end New.Floors

namespace New.Floors.PlaceData

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ProbabilityTheory _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Set _root_.Set

variable {R ι : Type} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R]
  [Place R] [Fintype ι] [DecidableEq ι] {m j l : ℕ} {T : 𝔰.Form R} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} {g y : T.G} {s : T.G} {k : T.G → T.G → ℂ} {d : T.G}

namespace IsPairingKernel

/-! ### The averaged kernel -/

/-- If `k` is a pairing kernel at floor `j`, it is one at every floor `l ≥ j`, with the same `d`. -/
lemma mono (hk : F.IsPairingKernel j k d) (h : j ≤ l) : F.IsPairingKernel l k d :=
  { hk with conj_eq_self := fun s hs ↦ hk.conj_eq_self s (floorGroup_anti h hs) }

/-- For a pairing kernel `k`, the integral over the floors from `l` on that defines
`F.partialCorrelation l k g y` converges absolutely. -/
lemma integrable_quotientMeasureFrom (hk : F.IsPairingKernel j k d) (l : ℕ) (g y : T.G) :
    Integrable (fun x : T.G ↦ k (x * g) (x * y)) (F.quotientMeasureFrom l) := by
  obtain ⟨c, hc, h_bound⟩ :
      ∃ c < ⊤, ∀ g y : T.G, ∫⁻ x : T.G, ‖k (x * g) (x * y)‖ₑ ∂F.quotientMeasureFrom l ≤ c :=
    hk.exists_lintegral_le l
  have h_meas : Measurable ↿k := hk.measurable
  exact ⟨Measurable.aestronglyMeasurable (by fun_prop), (h_bound g y).trans_lt hc⟩

/-- For a pairing kernel `k`, the function x ↦ k(x g, x y) is integrable for the convolution of the
measure of the floors from `l + 1` on with the measure of floor `l`. -/
lemma integrable_quotientMeasureFrom_mconv_floorMeasure (hk : F.IsPairingKernel j k d) (l : ℕ)
    (g y : T.G) :
    Integrable (fun x : T.G ↦ k (x * g) (x * y))
      (F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l) := by
  rw [← F.quotientMeasureFrom_eq_succ_mconv]
  exact hk.integrable_quotientMeasureFrom l g y

/-- For a pairing kernel `k`, the correlation `F.partialCorrelation (l + 1) k (σ * g) (σ * y)` from
floor `l + 1` on is integrable in σ for the measure `F.floorMeasure l` of floor `l`. -/
lemma integrable_partialCorrelation_succ (hk : F.IsPairingKernel j k d) :
    Integrable (fun σ : T.G ↦ F.partialCorrelation (l + 1) k (σ * g) (σ * y))
      (F.floorMeasure l) := by
  have h_prod : Integrable (fun p : T.G × T.G ↦ k (p.1 * p.2 * g) (p.1 * p.2 * y))
      ((F.quotientMeasureFrom (l + 1)).prod (F.floorMeasure l)) :=
    (hk.integrable_quotientMeasureFrom_mconv_floorMeasure l g y).comp_measurable measurable_mul
  simp only [partialCorrelation, ← mul_assoc]
  exact h_prod.integral_prod_right

/-- For a pairing kernel `k`, the correlation `F.partialCorrelation l k g y` from floor `l` on is
the integral of `F.partialCorrelation (l + 1) k (σ * g) (σ * y)` in σ for the measure
`F.floorMeasure l` of floor `l`. -/
lemma partialCorrelation_eq_integral_floorMeasure (hk : F.IsPairingKernel j k d) :
    F.partialCorrelation l k g y =
      ∫ σ : T.G, F.partialCorrelation (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l := by
  -- `F.quotientMeasureFrom l` is `F.quotientMeasureFrom (l + 1)` convolved with `F.floorMeasure l`;
  -- the claim is Fubini's theorem on the product of the two.
  have h_int : Integrable (fun x : T.G ↦ k (x * g) (x * y))
      (F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l) :=
    hk.integrable_quotientMeasureFrom_mconv_floorMeasure l g y
  calc F.partialCorrelation l k g y
    _ = ∫ x : T.G, k (x * g) (x * y) ∂(F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l) := by
      rw [partialCorrelation, F.quotientMeasureFrom_eq_succ_mconv (l := l)]
    _ = ∫ x : T.G, ∫ σ : T.G, k (x * σ * g) (x * σ * y)
          ∂F.floorMeasure l ∂F.quotientMeasureFrom (l + 1) := integral_mconv h_int
    _ = ∫ σ : T.G, ∫ x : T.G, k (x * σ * g) (x * σ * y)
          ∂F.quotientMeasureFrom (l + 1) ∂F.floorMeasure l :=
      integral_integral_swap (h_int.comp_measurable measurable_mul)
    _ = ∫ σ : T.G, F.partialCorrelation (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l := by
      simp only [partialCorrelation, mul_assoc]

end IsPairingKernel

end New.Floors.PlaceData

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.QuadricVolumes
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.HyperbolicBasis end GRHReadable.New.Floors.HyperbolicBasis
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Volumes on quadrics and on sections

The equation of a quadric is solved in a block of orthonormal coordinates: the other coordinates
are free, and the points of size j of the fibres have mass bounded in terms of j. A section
⟨e_a, y⟩ = c of an isotropic cone, for a unit c, is an orbit of a Heisenberg group. The letters
G^(l), U_(<l) and Y^(l) are those of the head of `New.Spanning.Frames.Lengths`.

## Main definitions and results

* `New.Floors.Gauge.exists_isSolvedIn`: the quadric of a floor is solved in a block.
* `New.Floors.Gauge.setLIntegral_orthonormalPart_le`: integrals of functions of the orthonormal
  coordinates.
* `New.Floors.Gauge.lintegral_heisenbergMeasure_le`: integrals over a Heisenberg group.
* `New.Floors.sectionPoint`, `New.Floors.PlaceData.lintegral_floorQuadricMeasure_eq`,
  `New.Floors.Gauge.setLIntegral_sectionMeasure_le`: sections and their measures.

Notions from other files:

* `Γ.ofSize j`, `Γ.vecsOfSize j`: the numbers of size j and the vectors whose entries have size j.
  The powers of the number `Γ.loss` bound moduli |u| = `modulus u` and volumes.
* `F.floorBasis b`: a basis of V_b, the span of the basis vectors of floor at least b (a space of
  representatives of Y^(b)), made of hyperbolic pairs and orthonormal vectors indexed by ι. The
  orthonormal vectors whose index lies in the range of `F.freeIndex : F.FreeIndex → ι` span X'.
* `IsSolvedIn blk ρ S B`: the measure ρ is the volume in the coordinates off the block `blk` times
  measures in the block, each of mass at most B on the vectors with coordinates in S.
* `heisenbergElem a (ω, β)`: the element of the Heisenberg group of floor a with vector part ω and
  skew part β.
* `CongrBelow l ω ω'`: the vectors ω and ω' differ by a combination of the e_b with b < l.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.HyperbolicBasis _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {C B I : ℝ≥0∞} {m j : ℕ} {p : ℕ → Aˣ} {a : Fin 𝔰.ϱ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {b : Fin 𝔰.n}

namespace Gauge

/-- If the vector with coordinates x in the basis `F.floorBasis b` of V_b has size j (all its
entries do), then x has size j + 4. -/
lemma mem_vecsOfSize_of_floorBasis_mulVec {x : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A}
    (h : F.floorBasis b *ᵥ x ∈ Γ.vecsOfSize j) :
    x ∈ Γ.vecsOfSize (j + 4) := by
  -- Each entry of the basis is zero, one or an entry of `F.basisMatrix`, and so has size 1.
  have h_entry (k : 𝔰.BesselIndex) (i : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) :
      F.floorBasis b k i ∈ Γ.ofSize 1 := by
    revert k i
    -- `sum_boole_mul` evaluates the products with `inclMatrix`; `ite_mul` would hide its pattern.
    simp [floorBasis, mul_apply, inclMatrix, Matrix.one_apply, -ite_mul, sum_boole_mul,
      Γ.hasMatrixSize_basisMatrix _, zero_one_mem_ofSize, ite_mem]
  have h_basis : Γ.HasMatrixSize 1 (F.floorBasis b)ᴴ := fun i k ↦ by
    simpa [neg_mem_iff_and_star_mem_iff] using h_entry k i
  have h_dual : Γ.HasMatrixSize 3 ((F.floorBasis b)ᴴ * T.splitGram) :=
    h_basis.mul Γ.splitGram_and_inv_mem.1
  have h_pair : planeSumGram (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) *ᵥ x ∈
      Γ.vecsOfSize (j + 4) := by
    rw [← gram_floorBasis, ← mulVec_mulVec, show j + 4 = 3 + j + 1 by lia]
    exact h_dual.mulVec h
  -- The Gram matrix of the basis swaps the two entries of each pair and fixes the others.
  rintro (i | i | i | i)
  · fin_cases i
    · simpa [fromBlocks_mulVec, dotProduct] using h_pair (inl 1)
    · simpa [fromBlocks_mulVec, dotProduct] using h_pair (inl 0)
  · simpa [fromBlocks_mulVec] using h_pair (inr (inr (inr i)))
  · simpa [fromBlocks_mulVec] using h_pair (inr (inr (inl i)))
  · simpa [fromBlocks_mulVec] using h_pair (inr (inl i))

/-- The orthonormal basis vectors, indexed by ι, contain two blocks `blk₁`, `blk₂` of `F.blockRank`
distinct vectors each, disjoint from each other and from the basis of X', which `F.freeIndex`
indexes: the three index maps together form an injective map. -/
lemma exists_blocks (Γ : Gauge F) :
    ∃ blk₁ blk₂ : Fin F.blockRank → ι,
      Function.Injective (F.freeIndex ⊕ᵥ (blk₁ ⊕ᵥ blk₂)) := by
  have h_room : 2 * F.blockRank ≤ Fintype.card ι := Γ.two_mul_blockRank_le
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨fun i ↦ e ⟨Fintype.card ι - 2 * F.blockRank + i, by lia⟩,
    fun i ↦ e ⟨Fintype.card ι - F.blockRank + i, by lia⟩, ?_⟩
  -- The indices of X' come first and the two blocks fill the last `2 * F.blockRank` places.
  rintro (i | i | i) (k | k | k) h <;> simp [PlaceData.freeIndex, e, Fin.ext_iff] at h ⊢ <;> lia

/-- Let ρ be the volume `FloorGroups.floorVolume b` of V_b or the measure `F.floorQuadricMeasure b`
of a quadric in V_b. In the coordinates of the basis `F.floorBasis b`, ρ is solved in every block of
`F.blockRank` distinct orthonormal basis vectors. That is, the other coordinates are free, and over
each of their values the points of the block with all coordinates in `Γ.ofSize j` have mass at most
Λ^(`F.blockRank` (j+1)), where Λ = `Γ.loss` is the constant of the gauge Γ. -/
lemma exists_isSolvedIn {ρ : Measure (𝔰.BesselIndex → A)}
    (hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b) :
    ∃ ρ₀ : Measure (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A),
      ρ = ρ₀.map (F.floorBasis b *ᵥ ·) ∧
      ∀ blk : Fin F.blockRank → ι, Function.Injective blk → ∀ j : ℕ,
        IsSolvedIn (inr ∘ inr ∘ inl ∘ blk) ρ₀ (Γ.ofSize j) (Γ.loss ^ (F.blockRank * (j + 1))) := by
  obtain rfl | rfl := hρ
  · refine ⟨volume, (F.map_floorBasis_volume b).symm, fun blk h_inj j ↦ ?_⟩
    have h_box : volume (Γ.ofSize j) ^ Fintype.card (Fin F.blockRank) ≤
        Γ.loss ^ (F.blockRank * (j + 1)) := by
      grw [volume_ofSize_le, ← pow_mul, Fintype.card_fin, mul_comm]
    exact isSolvedIn_volume
      (inr_injective.comp (inr_injective.comp (inl_injective.comp h_inj))) h_box
  · obtain ⟨l, hl_finite, hl, h_mass⟩ :
        ∃ l : ProbabilityTheory.Kernel (skewAdjoint A) (Fin F.blockRank → A),
          ProbabilityTheory.IsSFiniteKernel l ∧ IsDisintegration volume 1 l ∧
            ∀ (β : skewAdjoint A) (j : ℕ),
              l β (Γ.vecsOfSize j) ≤ Γ.loss ^ (F.blockRank * (j + 1)) := Γ.exists_blockKernel
    refine ⟨quadricMeasure (hyperbolicGram (FloorPairs b m) 1) _, rfl, fun blk h_inj j ↦ ?_⟩
    refine hl.isSolvedIn_quadricMeasure (fun β ↦ h_mass β j) ?_
      (inr_injective.comp (inl_injective.comp h_inj)) ?_ _
    · -- the Gram matrix off the first pair is hermitian
      simp [fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
        conjTranspose_fromCols_eq_fromRows_conjTranspose]
    · -- the vectors of the block are orthonormal and orthogonal to the other basis vectors
      rintro i (k | k | k) <;> simp [Matrix.one_apply]

/-- The volume of `Γ.ofSize j` is raised to the number of coordinates of V_b lying outside X' and
outside one block of `F.blockRank` vectors. This power, times the bound Λ^(`F.blockRank` (j+1)) for
the mass in that block, is at most Λ^(99 n (j+2)), where Λ = `Γ.loss` and n = `𝔰.n`. -/
lemma volume_pow_mul_le :
    volume (Γ.ofSize j) ^ (Fintype.card (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) -
        Fintype.card F.FreeIndex - Fintype.card (Fin F.blockRank)) *
      Γ.loss ^ (F.blockRank * (j + 1)) ≤ Γ.loss ^ (99 * 𝔰.n * (j + 2)) := by
  -- There are at most `99 n` coordinates off X', and each costs at most `Λ ^ (j + 1)`.
  have h_pairs : Fintype.card (FloorPairs b m) ≤ m + 𝔰.ϱ := by
    simp [card_finset_fin_le, Fintype.card_subtype]
  have h_card : Fintype.card (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) -
      Fintype.card F.FreeIndex - Fintype.card (Fin F.blockRank) + F.blockRank ≤ 99 * 𝔰.n := by
    have h_le : m ≤ 9 * 𝔰.n := Γ.pairs_le
    simp only [Fintype.card_sum (α := Fin 2), Fintype.card_sum (α := FloorPairs b m),
      Fintype.card_sum (α := ι), Fintype.card_fin]
    lia
  set d : ℕ := Fintype.card (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) -
    Fintype.card F.FreeIndex - Fintype.card (Fin F.blockRank)
  calc volume (Γ.ofSize j) ^ d * Γ.loss ^ (F.blockRank * (j + 1))
      ≤ (Γ.loss ^ (j + 1)) ^ d * Γ.loss ^ (F.blockRank * (j + 1)) := by grw [volume_ofSize_le]
    _ = Γ.loss ^ ((d + F.blockRank) * (j + 1)) := by ring
    _ ≤ Γ.loss ^ (99 * 𝔰.n * (j + 2)) :=
        pow_le_pow_right₀ Γ.one_le_loss (Nat.mul_le_mul h_card (by lia))

/-- Passage to coordinates in the basis `F.floorBasis b` of V_b: the integral of `Φ` over
`Γ.vecsOfSize j` against the image of `ρ` under x ↦ `F.floorBasis b *ᵥ x` is at most the integral of
`Φ (F.floorBasis b *ᵥ x)` over x in `Γ.vecsOfSize (j + 4)` against `ρ`. -/
lemma setLIntegral_map_floorBasis_le
    {ρ : Measure (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A)}
    (Φ : (𝔰.BesselIndex → A) → ℝ≥0∞) :
    ∫⁻ v : 𝔰.BesselIndex → A in Γ.vecsOfSize j, Φ v ∂ρ.map (F.floorBasis b *ᵥ ·) ≤
      ∫⁻ x : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A in Γ.vecsOfSize (j + 4),
        Φ (F.floorBasis b *ᵥ x) ∂ρ := by
  simp only [← lintegral_indicator measurableSet_vecsOfSize]
  refine (lintegral_map_le _ _).trans (lintegral_mono fun x ↦ ?_)
  by_cases hx : F.floorBasis b *ᵥ x ∈ Γ.vecsOfSize j
  · rw [indicator_of_mem hx, indicator_of_mem (mem_vecsOfSize_of_floorBasis_mulVec hx)]
  · simp [indicator_of_notMem hx]

/-- Let ρ be the volume of V_b, the span of the basis vectors of floor at least b, or the measure
`F.floorQuadricMeasure b` of a quadric in V_b. Let Λ = `Γ.loss`, n = `𝔰.n`, and let X' be the span
of the columns of `F.orthonormalPart`. If φ is measurable and has integral at most B over the
vectors of size j + 4 of X', then φ(y_X) has ρ-integral at most Λ^(99 n (j+6)) B over the vectors y
of size j. Here y_X = `F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y` is the vector of the products of the
basis vectors of X' with y. -/
lemma setLIntegral_orthonormalPart_le {ρ : Measure (𝔰.BesselIndex → A)}
    {φ : (F.FreeIndex → A) → ℝ≥0∞}
    (hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b)
    (hB : ∫⁻ w : F.FreeIndex → A in Γ.vecsOfSize (j + 4), φ w ≤ B)
    (hφ : Measurable φ := by fun_prop) :
    ∫⁻ y : 𝔰.BesselIndex → A in Γ.vecsOfSize j,
      φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y) ∂ρ ≤ Γ.loss ^ (99 * 𝔰.n * (j + 6)) * B := by
  -- Pairing with the basis of X' reads off coordinates. Solve in a block disjoint from X'.
  have h_cols : F.orthonormalPart =
      (F.floorBasis b).submatrix id (inr ∘ inr ∘ inl ∘ F.freeIndex) := by
    simp [← ext_iff, Matrix.mul_apply, floorBasis, inclMatrix, Matrix.one_apply]
  have h_coord (x : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A) :
      F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ F.floorBasis b *ᵥ x =
        x ∘ inr ∘ inr ∘ inl ∘ F.freeIndex :=
    calc _ = ((F.floorBasis b)ᴴ *ᵥ T.splitGram *ᵥ F.floorBasis b *ᵥ x) ∘
            inr ∘ inr ∘ inl ∘ F.freeIndex := by
          rw [h_cols]
          rfl
      _ = (planeSumGram (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) *ᵥ x) ∘
            inr ∘ inr ∘ inl ∘ F.freeIndex := by
          rw [← F.gram_floorBasis b, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = _ := by simp [funext_iff, fromBlocks_mulVec]
  obtain ⟨ρ₀, rfl, h_solved⟩ := Γ.exists_isSolvedIn hρ
  obtain ⟨_, blk, h_inj⟩ := Γ.exists_blocks
  have h_blk : Function.Injective blk := h_inj.comp (inr_injective.comp inr_injective)
  have h_disjoint : Function.Injective (F.freeIndex ⊕ᵥ blk) := by
    simpa only [elim_comp_map, Function.comp_id, elim_comp_inr] using
      h_inj.comp (map_injective.2 ⟨Function.injective_id, inr_injective⟩)
  grw [setLIntegral_map_floorBasis_le, ← Γ.volume_pow_mul_le (b := b) (j := j + 4), ← hB]
  simp only [h_coord]
  refine (h_solved blk h_blk (j + 4)).setLIntegral_le (Γ.isCompact_ofSize _).measurableSet ?_ hφ
  simpa only [Function.comp_assoc, comp_elim] using
    inr_injective.comp (inr_injective.comp (inl_injective.comp h_disjoint))

/-- Let S be a set of skew elements and u a unit such that (β - β') / u has size j + 1 for all β, β'
in S. Then S has Haar measure at most |u|^(1/2) Λ^(j+2), where |u| is the modulus of u and
Λ = `Γ.loss`. -/
lemma skewMeasure_le_of_sub_mem_ofSize {S : Set (skewAdjoint A)} (u : Aˣ)
    (h_diff : ∀ β ∈ S, ∀ β' ∈ S, u⁻¹ * (β - β').val ∈ Γ.ofSize (j + 1)) :
    skewMeasure S ≤ Place.modulus u.val ^ (2⁻¹ : ℝ) * Γ.loss ^ (j + 2) := by
  -- For such differences `d₁, d₂` the number `(τ δ⁻¹ d₁ + d₂) / u` has size `j + 3`, where `τ` has
  -- trace one and `δ` is the skew unit. Hence the squared mass of `S` is at most `modulus u`
  -- times the volume of the numbers of size `j + 3`.
  refine skewMeasure_le_of_sub_mem u⁻¹ (C := Γ.ofSize (1 + (j + 1) + 1)) ?_ ?_
  · rintro ⟨β₁, β₂⟩ ⟨hβ₁, hβ₂⟩ ⟨β₁', β₂'⟩ ⟨hβ₁', hβ₂'⟩
    have h_eq : u⁻¹ * (element * skewUnit⁻¹.val * (β₁ - β₁').val + (β₂ - β₂').val) =
        element * skewUnit⁻¹.val * (u⁻¹ * (β₁ - β₁').val) - u⁻¹ * (β₂' - β₂).val := by
      push_cast
      ring
    rw [Prod.mk_sub_mk, h_eq]
    exact sub_mem_ofSize (Γ.mul_mem_ofSize Γ.traceOne_div_mem_ofSize (h_diff β₁ hβ₁ β₁' hβ₁'))
      (mem_ofSize_mono (h_diff β₂' hβ₂' β₂ hβ₂))
  · calc (Place.modulus u⁻¹.val)⁻¹ * volume (Γ.ofSize (1 + (j + 1) + 1))
        ≤ Place.modulus u.val * Γ.loss ^ (1 + (j + 1) + 1 + 1) := by
          grw [volume_ofSize_le]
          simp
      _ ≤ Place.modulus u.val * Γ.loss ^ ((j + 2) * 2) := by
          gcongr
          · exact Γ.one_le_loss
          · lia
      _ = (Place.modulus u.val ^ (2⁻¹ : ℝ) * Γ.loss ^ (j + 2)) ^ 2 := by
          simp [mul_pow, ← rpow_mul_natCast, ← pow_mul]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- The integral over the skew variable in the Heisenberg group of floor a, with points
n = `heisenbergElem a (ω, β)`; a vector part such as ω is extended by zero to the floors at most a
(`inclMatrix`). Suppose that at each n with Φ(n) ≠ 0, w / u has size j for some w congruent to
(n⁻¹ - 1) e*_a modulo the e_b with b < a, and Φ(n) ≤ C Ψ(ω / u). Then for ω = u v the integral of Φ
over β is at most |u|^(1/2) `Γ.loss`^(j+2) C Ψ(v), and it vanishes unless v has size j. -/
lemma lintegral_heisenbergElem_skewMeasure_le {Φ : T.G → ℝ≥0∞} {Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞}
    (u : Aˣ)
    (hΦ : ∀ t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A,
      Φ (heisenbergElem a t) ≠ 0 →
        (∃ w : 𝔰.BesselIndex → A,
          CongrBelow a
            (((heisenbergElem (T := T) a t)⁻¹.val.val - 1) *ᵥ Pi.single (eStar a) 1) w ∧
          u⁻¹.val • w ∈ Γ.vecsOfSize j) ∧
        Φ (heisenbergElem a t) ≤ C * Ψ (u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1))
    (v : {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) :
    ∫⁻ β : skewAdjoint A, Φ (heisenbergElem a (u.val • v, β)) ∂skewMeasure ≤
      Place.modulus u.val ^ (2⁻¹ : ℝ) * (Γ.loss ^ (j + 2) *
        (Γ.vecsOfSize j).indicator (C * Ψ ·) (inclMatrix A Subtype.val *ᵥ v)) := by
  let S : Set (skewAdjoint A) := support fun β ↦ Φ (heisenbergElem a (u.val • v, β))
  -- On the support `S` the vector `v` has size `j`, and so has `(c - β) / u`, where `c`
  -- does not depend on `β`.
  let Q (w : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) : A :=
    element * star (inclMatrix A Subtype.val *ᵥ w) ⬝ᵥ T.splitGram *ᵥ inclMatrix A Subtype.val *ᵥ w
  let c : A := skewPart (Q (u.val • v)) - Q (-(u.val • v))
  have h_supp (β : skewAdjoint A) (hβ : β ∈ S) :
      inclMatrix A Subtype.val *ᵥ v ∈ Γ.vecsOfSize j ∧
      u⁻¹ * (c - β) ∈ Γ.ofSize j ∧
      Φ (heisenbergElem a (u.val • v, β)) ≤ C * Ψ (inclMatrix A Subtype.val *ᵥ v) := by
    obtain ⟨⟨w, h_congr, h_short⟩, h_le⟩ := hΦ (u.val • v, β) hβ
    rw [heisenbergElem_inv] at h_congr
    obtain ⟨h_vec, h_skew⟩ :
        u⁻¹.val • inclMatrix A Subtype.val *ᵥ (-(u.val • v)) ∈ Γ.vecsOfSize j ∧
        u⁻¹ * ((skewPart (Q (u.val • v)) - β).val - Q (-(u.val • v))) ∈ Γ.ofSize j :=
      mem_vecsOfSize_of_congrBelow_heisenbergElem h_congr h_short
    refine ⟨?_, ?_, ?_⟩
    · simpa [mulVec_neg, vecsOfSize, mulVec_smul, neg_mem_iff_and_star_mem_iff] using h_vec
    · rwa [sub_right_comm]
    · simpa [smul_smul, mulVec_smul] using h_le
  have h_diff (β : skewAdjoint A) (hβ : β ∈ S) (β' : skewAdjoint A) (hβ' : β' ∈ S) :
      u⁻¹ * (β - β').val ∈ Γ.ofSize (j + 1) := by
    obtain ⟨-, h_near, -⟩ := h_supp β hβ
    obtain ⟨-, h_near', -⟩ := h_supp β' hβ'
    simpa [mul_sub] using sub_mem_ofSize h_near' h_near
  grw [← setLIntegral_eq_of_support_subset .rfl, ← mul_assoc, mul_comm,
    ← skewMeasure_le_of_sub_mem_ofSize u h_diff, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun β hβ ↦ ?_
  obtain ⟨h_size, -, h_le⟩ := h_supp β hβ
  rwa [indicator_of_mem h_size]

/-- The integral over the Heisenberg group of floor a, with points n = `heisenbergElem a (ω, β)`,
where ω is extended by zero to the floors at most a (`inclMatrix`). Suppose that at each n with
Φ(n) ≠ 0, v / u has size j for some v congruent to (n⁻¹ - 1) e*_a modulo the e_b with b < a, and
Φ(n) ≤ C Ψ(ω / u). Let Ψ be measurable, with integral at most I over the vectors of size j for the
volume of V_(a+1). Then the integral of Φ for `heisenbergMeasure a` is at most C B for any
B ≥ |u|^(r + 1/2) Λ^(j+2) I. Here Λ = `Γ.loss`, r is the number of coordinates of ω, and
|u|^(r + 1/2) is `F.floorModulus a u`. -/
lemma lintegral_heisenbergMeasure_le {Φ : T.G → ℝ≥0∞} {Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞} (u : Aˣ)
    (hI : ∫⁻ x : 𝔰.BesselIndex → A in Γ.vecsOfSize j, Ψ x ∂FloorGroups.floorVolume a.succ ≤ I)
    (hΦ : ∀ t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A,
      Φ (heisenbergElem a t) ≠ 0 →
        (∃ v : 𝔰.BesselIndex → A,
          CongrBelow a
            (((heisenbergElem (T := T) a t)⁻¹.val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
          u⁻¹.val • v ∈ Γ.vecsOfSize j) ∧
        Φ (heisenbergElem a t) ≤ C * Ψ (u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1))
    (hB : F.floorModulus a u * (Γ.loss ^ (j + 2) * I) ≤ B := by
      simp [floorModulus]
      ring_nf
      gcongr <;> simp)
    (hΨ : Measurable Ψ := by fun_prop) :
    ∫⁻ n : T.G, Φ n ∂heisenbergMeasure a ≤ C * B := by
  -- Scale the coordinates `ω` of `V_(a+1)` by `u`, and integrate first over the skew variable.
  let D : Matrix {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k}
    A := u.val • 1
  have hD : IsUnit D.det := by simp [D, IsUnit.pow]
  set r : ℕ := 𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))
  have h_jacobian : Place.modulus D.det = Place.modulus u.val ^ r := by
    rw [det_smul, det_one, mul_one, card_subtype_succ_le_floorOf_eq, map_pow]
  let χ : (𝔰.BesselIndex → A) → ℝ≥0∞ := (Γ.vecsOfSize j).indicator (C * Ψ ·)
  have hχ : Measurable χ := .indicator (by fun_prop) measurableSet_vecsOfSize
  have h_integral : ∫⁻ v : {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A,
      χ (inclMatrix A Subtype.val *ᵥ v) ≤ C * I :=
    calc _ = ∫⁻ x, χ x ∂FloorGroups.floorVolume a.succ := (lintegral_map hχ (by fun_prop)).symm
      _ ≤ C * I := by grw [lintegral_indicator_le, lintegral_const_mul C hΨ, hI]
  calc ∫⁻ n : T.G, Φ n ∂heisenbergMeasure a
      ≤ ∫⁻ ω, ∫⁻ β, Φ (heisenbergElem a (ω, β)) ∂skewMeasure := by
        rw [heisenbergMeasure, dite_eq_left a.isLt]
        grw [lintegral_map_le _ _, lintegral_prod_le]
    _ ≤ Place.modulus u.val ^ r * ∫⁻ v, ∫⁻ β, Φ (heisenbergElem a (D *ᵥ v, β)) ∂skewMeasure := by
        grw [lintegral_eq_mul_lintegral_map (map_mulVec_volume _ D hD) (by simp [h_jacobian])
          (by simp [h_jacobian]), lintegral_map_le _ _, h_jacobian]
    _ ≤ Place.modulus u.val ^ r * ∫⁻ v : {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A,
          Place.modulus u.val ^ (2⁻¹ : ℝ) *
            (Γ.loss ^ (j + 2) * χ (inclMatrix A Subtype.val *ᵥ v)) := by
        gcongr with v
        simpa [D, smul_mulVec] using lintegral_heisenbergElem_skewMeasure_le u hΦ v
    _ ≤ F.floorModulus a u * (Γ.loss ^ (j + 2) * (C * I)) := by
        grw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp [loss_ne_top]),
          h_integral, floorModulus, mul_assoc]
    _ ≤ C * B := by grw [← hB, mul_left_comm C, mul_left_comm C]

end Gauge

/-! ### Sections of the isotropic cones -/

/-- The measure dy / dc = |c|^r dn of the section ⟨e_a, y⟩ = c, where r is the rank of Y^(a+1),
|c| = `modulus c`, and dn is `heisenbergMeasure a` carried over by `sectionPoint a c`. -/
noncomputable def sectionMeasure (T : 𝔰.Form A) [IsHermitianUnit T.splitGram] (a : Fin 𝔰.ϱ)
    (c : A) : Measure (𝔰.BesselIndex → A) :=
  modulus c ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))) •
    (heisenbergMeasure a).map (sectionPoint (T := T) a c)

/-- The coordinates of a point of a section: for the Heisenberg element n = `heisenbergElem a t`
with t = (ω, β), the point c n⁻¹ e*_a is c (e*_a - ω) plus a multiple of c e_a. Here ω is extended
by zero to the floors at most a. -/
lemma exists_sectionPoint_heisenbergElem_eq (c : A)
    (t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A) :
    ∃ μ : A, sectionPoint a c (heisenbergElem (T := T) a t) =
      c • (Pi.single (eStar a) 1 - inclMatrix A Subtype.val *ᵥ t.1 + μ • Pi.single (inl a) 1) := by
  rw [sectionPoint, heisenbergElem_inv, heisenbergElem_mulVec, Pi.single_eq_same, one_smul,
    mulVec_neg, ← sub_eq_add_neg]
  exact ⟨_, rfl⟩

section

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram]

/-- If n fixes the basis vectors of floor below a, the coordinates of floor below a of the vector
c n⁻¹ e*_a = `sectionPoint a c n` vanish. -/
lemma sectionPoint_apply_eq_zero_of_floorOf_lt {c : A} {n : T.G} {k : 𝔰.BesselIndex}
    (hn : n ∈ floorGroup a) (hk : floorOf k < a) : sectionPoint a c n k = 0 := by
  have h_ne : k ≠ eStar a := fun h ↦ by simp [h] at hk
  have h_entry : n⁻¹.val.val k (eStar a) = 0 := by
    rw [apply_eq_one_apply_of_mem_floorGroup (inv_mem hn) k _ (.inl ⟨hk, hk.trans a.isLt⟩),
      one_apply_ne h_ne]
  rw [sectionPoint, mulVec_single_one, Pi.smul_apply, col_apply, h_entry, smul_zero]

/-- Let the isometry n of the form `T` fix the basis vectors of floor below a (`floorGroup a`), and
let z be congruent to the point c n⁻¹ e*_a = `sectionPoint a c n` modulo the e_b with b < a
(`CongrBelow a`). If all entries of z have size j for the scale `S` (`S.vecsOfSize j`), then so
have those of the point, whose coordinates of floor below a vanish. -/
lemma Size.sectionPoint_mem_vecsOfSize {S : Size T} {c : A} {n : T.G} {z : 𝔰.BesselIndex → A}
    (hn : n ∈ floorGroup a) (hz : CongrBelow a (sectionPoint a c n) z)
    (h_size : z ∈ S.vecsOfSize j) : sectionPoint a c n ∈ S.vecsOfSize j := by
  intro k
  by_cases hk : a.val ≤ BesselIndex.level k
  · rw [← hz k hk]
    exact h_size k
  · have h_floor : floorOf k < a := by grind [floorOf_level_cases k]
    simp [sectionPoint_apply_eq_zero_of_floorOf_lt hn h_floor, S.zero_one_mem_ofSize]

open _root_.GRHReadable.New.BesselIndex in
/-- Let p be a sequence of units and a < l. The Weyl element w_p = `weylElem l p` sends e_a to
p_a e*_a, so the coordinate of w_p v at e*_a (index `eStar a`) is p_a times the coordinate of v at
e_a (index `inl a`). -/
lemma weylElem_mulVec_eStar {l : ℕ} (ha : a < l) (v : 𝔰.BesselIndex → A) :
    ((weylElem l p : T.G).val.val *ᵥ v) (eStar a) = p a * v (inl a) := by
  -- The row of `w_p` at `e*_a` has its only nonzero entry in the column of `e_a`.
  have h_zero (k : 𝔰.BesselIndex) (hk : k ≠ inl a) :
      (weylElem l p : T.G).val.val (eStar a) k = 0 := by
    have h_ne : eStar a ≠ if floorOf k < l ∧ floorOf k < 𝔰.ϱ then oppositeIndex k else k := by
      split_ifs with h_swap
      · intro h
        have h_opp : oppositeIndex (oppositeIndex k) = oppositeIndex (eStar a) := by rw [← h]
        exact hk (by simpa [oppositeIndex_involutive_and_floorOf_level] using h_opp)
      · exact fun h ↦ h_swap (by simp [← h, ha])
    simp [weylElem, weylOn, h_ne]
  have h_entry : (weylElem l p : T.G).val.val (eStar a) (inl a) = p a := by
    simp [weylElem, weylOn, level, ha]
  rw [mulVec_apply_eq_sum, Fintype.sum_eq_single (inl a) fun k hk ↦ by rw [h_zero k hk, zero_mul],
    h_entry]

open _root_.GRHReadable.New.BesselIndex in
/-- For the Weyl element w_p = `weylElem (a + 1) p` of the first a + 1 hyperbolic pairs and an
isometry σ, the point (w_p σ)⁻¹ e_a of the orbit of e_a is (star p_a) σ⁻¹ e*_a. -/
lemma orbitPoint_weylElem_mul (σ : T.G) :
    orbitPoint a.castSucc (weylElem (a + 1) p * σ) =
      star (p a).val • σ⁻¹.val.val *ᵥ Pi.single (eStar a) 1 := by
  have h_weyl : (weylElem (a + 1) p : T.G)⁻¹.val.val *ᵥ Pi.single (inl a) 1 =
      star (p a).val • Pi.single (eStar a) 1 := by
    ext k
    simp [weylElem, weylOn, level, Pi.single_apply]
  simp [orbitPoint, ← mulVec_mulVec, -mulVec_single, mulVec_smul, -Subgroup.coe_inv,
    -InvMemClass.coe_inv, h_weyl]

/-- For n in G^(a) = `floorGroup a`, ν in U_(<a) = `unipotentBelow a` and the Weyl element
w_p = `weylElem (a + 1) p`, the vector (w_p n ν)⁻¹ e_a is congruent to
(star p_a) n⁻¹ e*_a = `sectionPoint a (star p_a) n` modulo the e_b with b < a. -/
lemma congrBelow_sectionPoint_orbitPoint {n ν : T.G} (hn : n ∈ floorGroup a)
    (hν : ν ∈ unipotentBelow a) :
    CongrBelow a (sectionPoint a (star (p a).val) n)
      (orbitPoint a.castSucc (weylElem (a + 1) p * (n * ν))) := by
  have h_lift : orbitPoint a.castSucc (weylElem (a + 1) p * (n * ν)) =
      ν⁻¹.val.val *ᵥ sectionPoint a (star (p a).val) n := by
    simp [orbitPoint_weylElem_mul, sectionPoint, ← mulVec_mulVec, -mulVec_single, mulVec_smul]
  rw [h_lift]
  have h_orth (b : Fin 𝔰.ϱ) (hb : b.val < a.val) :
      sectionPoint a (star (p a).val) n (eStar b) = 0 :=
    sectionPoint_apply_eq_zero_of_floorOf_lt hn (by simpa using hb)
  exact IsOrthogonalBelow.congrBelow_mulVec h_orth (inv_mem hν)

end

open _root_.GRHReadable.New.BesselIndex in
/-- If ω and ω' are congruent modulo the e_b with b < l, where l ≤ ϱ, then they have the same
products with the basis vectors of X', the columns of `F.orthonormalPart`. -/
lemma CongrBelow.orthonormalPart_conjTranspose_mulVec_eq {l : ℕ} {ω ω' : 𝔰.BesselIndex → A}
    (h : CongrBelow l ω ω') (hl : l ≤ 𝔰.ϱ) :
    F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ ω' = F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ ω := by
  have h_middle (k : 𝔰.MiddleIndex) : ω' (inr (inl k)) = ω (inr (inl k)) :=
    h (inr (inl k)) (by simpa [level] using hl)
  ext i
  simp [-mulVec_mulVec, Shape.Form.splitGram, hyperbolicGram, fromBlocks_mulVec,
    mulVec_apply_eq_sum, h_middle]

/-- Let the head p of length a + 1 be adapted to the scale. Let y be in the box `F.boxSet`, n in the
Heisenberg group `floorUnipotent a` of floor a, and ν in U_(<a) = `unipotentBelow a`. Suppose w_p n
ν y is near at a + 1 (`F.IsNear`), that is, R^(a+1) w_p n ν y meets the box. Then the point (star
p_a) n⁻¹ e*_a, which lies in the section of the vectors v with ⟨e_a, v⟩ = star p_a, has size
`20 * 𝔰.n`: all its entries lie in `Γ.ofSize (20 * 𝔰.n)`. Here w_p = `weylElem (a + 1) p`,
R^(a+1) = `partialUnitriangularGroup (a + 1)`, and the point is `sectionPoint a (star p_a) n`. -/
lemma Gauge.sectionPoint_mem_vecsOfSize_of_isNear {y n ν : T.G} (hp : Γ.IsHead (a + 1) p)
    (hy : y ∈ F.boxSet) (hn : n ∈ floorUnipotent a) (hν : ν ∈ unipotentBelow a)
    (h_near : F.IsNear (a + 1) (weylElem (a + 1) p * (n * ν) * y)) :
    sectionPoint a (star (p a).val) n ∈ Γ.vecsOfSize (20 * 𝔰.n) := by
  obtain ⟨hn_floor, hn_unip⟩ : n ∈ floorGroup a ∧ n ∈ unipotentBelow (a + 1) := hn
  -- For the head `star p`, the entry `star (p a)` and `(n ν)⁻¹ e*_a` have size `10 * 𝔰.n`.
  have h_mem : n * ν ∈ partialUnitriangularGroup (a + 1) :=
    mul_mem (unipotentBelow_le_partialUnitriangularGroup hn_unip)
      (unipotentBelow_le_partialUnitriangularGroup hν)
  have h_box : (n * ν)⁻¹ * (n * ν * y) ∈ F.boxSet := by rwa [inv_mul_cancel_left]
  obtain ⟨h_unit, -, h_col⟩ :
      (star p a).val ∈ Γ.ofSize (10 * 𝔰.n) ∧ (star p a)⁻¹.val ∈ Γ.ofSize (10 * 𝔰.n) ∧
        ∀ i : 𝔰.BesselIndex, (n * ν)⁻¹.val.val i (eStar a) ∈ Γ.ofSize (10 * 𝔰.n) :=
    head_entries_mem_ofSize Γ.hasMatrixSize_boxSet a.isLt
      (by simpa [IsNear, mul_assoc] using h_near)
      ⟨inv_mem h_mem, h_box⟩ hp.star_head .refl
  refine sectionPoint_mem_vecsOfSize hn_floor (congrBelow_sectionPoint_orbitPoint hn_floor hν)
    fun k ↦ ?_
  rw [orbitPoint_weylElem_mul, mulVec_single_one]
  exact mem_ofSize_mono (Γ.mul_mem_ofSize h_unit (h_col k))

/-- Integration over a section. If φ is measurable and has integral at most B over the vectors of
size j + 5 of X', then φ(y_X) has integral at most |c|^(-1/2) Λ^(j+3) Λ^(99 n (j+7)) B over the
points y of size j of the section ⟨e_a, y⟩ = c, for a unit c. Here
y_X = `F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y` is the vector of the products of the basis vectors
of X', which are indexed by `F.FreeIndex`, with y; the section carries `sectionMeasure T a c`;
|c| = `modulus c`, Λ = `Γ.loss` and n = `𝔰.n`. -/
lemma Gauge.setLIntegral_sectionMeasure_le {φ : (F.FreeIndex → A) → ℝ≥0∞} (c : Aˣ)
    (hB : ∫⁻ w : F.FreeIndex → A in Γ.vecsOfSize (j + 5), φ w ≤ B)
    (hφ : Measurable φ := by fun_prop) :
    ∫⁻ y : 𝔰.BesselIndex → A in Γ.vecsOfSize j,
        φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y) ∂sectionMeasure T a c ≤
      modulus c⁻¹.val ^ (2⁻¹ : ℝ) * (Γ.loss ^ (j + 3) * (Γ.loss ^ (99 * 𝔰.n * (j + 7)) * B)) := by
  -- Integrate over the Heisenberg group at the scale `-1 / c`. The power of `|c|` in
  -- `sectionMeasure` cancels against that in `F.floorModulus a c⁻¹`, leaving `|c|^(-1/2)`.
  have h_heisenberg : ∫⁻ n : T.G, (Γ.vecsOfSize j).indicator
      (fun y ↦ φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y)) (sectionPoint a c.val n)
        ∂heisenbergMeasure a ≤
      1 * (F.floorModulus a c⁻¹ * (Γ.loss ^ (j + 3) * (Γ.loss ^ (99 * 𝔰.n * (j + 7)) * B))) := by
    refine lintegral_heisenbergMeasure_le (j := j + 1) (-c)⁻¹
      (setLIntegral_orthonormalPart_le (.inl rfl) hB) (fun t h_ne ↦ ?_) (by simp [floorModulus])
    obtain ⟨μ, hμ⟩ := exists_sectionPoint_heisenbergElem_eq (T := T) c.val t
    have h_size : sectionPoint a c.val (heisenbergElem (T := T) a t) ∈ Γ.vecsOfSize j :=
      mem_of_indicator_ne_zero h_ne
    have hc : c.val ∈ Γ.ofSize j := by simpa [hμ, inclMatrix_val_mulVec] using h_size (eStar a)
    have h_coord :
        F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ sectionPoint a c.val (heisenbergElem (T := T) a t) =
          F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ (-c).val • inclMatrix A Subtype.val *ᵥ t.1 := by
      simp [hμ, mulVec_add, mulVec_sub, mulVec_smul, -mulVec_mulVec, mulVec_neg, splitGram_col,
        funext_iff]
    have h_short : (-c)⁻¹⁻¹.val • ((heisenbergElem (T := T) a t)⁻¹.val.val - 1) *ᵥ
        Pi.single (eStar a) 1 ∈ Γ.vecsOfSize (j + 1) := fun k ↦ by
      simpa [sectionPoint, mul_sub, neg_add_eq_sub] using sub_mem_ofSize
        (Γ.mul_mem_ofSize hc (HasMatrixSize.one (i := 0) k (eStar a))) (h_size k)
    refine ⟨⟨_, .refl _ _, h_short⟩, ?_⟩
    rw [indicator_of_mem h_size, h_coord, one_mul, inv_inv]
  rw [← lintegral_indicator measurableSet_vecsOfSize, sectionMeasure, lintegral_smul_measure,
    lintegral_map (.indicator (by fun_prop) measurableSet_vecsOfSize) (by fun_prop)]
  grw [h_heisenberg]
  simp [floorModulus, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel]

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.QuadricPlancherel
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Plancherel's formula on quadrics

Cauchy–Schwarz in the fibres and Plancherel's formula in the orthonormal coordinates bound a Fourier
kernel between two quadrics. Along a Heisenberg group a partial correlation is a Fourier transform
in the next frame vector. The letters G^(l), R^(l), U_(<l), Y^(l) are those of the head of
`New.Spanning.Frames.Lengths`, and K, M those of `New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.Gauge.fourierSqNormLe_floorQuadricMeasure`: the kernel from the quadric of a floor to
  the same quadric or to the whole floor, by solving in two disjoint blocks.
* `New.Floors.Gauge.partialCorrelation_heisenbergElem_eq_integral`: the correlation along a
  Heisenberg group.
* `New.Floors.Gauge.parseval_heisenbergMeasure_le`: Parseval's inequality along a Heisenberg group.

Notions from other files:
* `F.partialCorrelation l k g y`: the correlation from floor l on, an integral of k(σ g, σ y).
* `F.IsPairingKernel l k d`: the rules obeyed by an orbital integral twisted by d.
* `orbitPoint b σ`: the vector σ⁻¹ f_b, for the b-th frame vector f_b; its law on floor b is
  `F.floorQuadricMeasure b`.
* `Γ.vecsOfSize i`, `Γ.HasMatrixSize i`: vectors and matrices all of whose entries have size i.
* `FourierSqNormLe`: a bound for the kernel ψ(ξ ⟨v, y⟩) on square norms.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Floors.Gauge

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.BesselIndex _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ProbabilityTheory _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.U _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m j : ℕ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (Γ : Gauge F) {x t q : T.G} {b : Fin 𝔰.n} (a : Fin 𝔰.ϱ) {k : T.G → T.G → ℂ}
  {d : T.G} {p : ℕ → Aˣ}

/-! ### Masses on the floors and Fourier kernels -/

/-- Let ρ be the volume `floorVolume b` of Y^(b) or the measure of the quadric of floor b. The
kernel ψ(ξ ⟨v, y⟩), from the vectors y of size j on the quadric to the vectors v of size i with the
measure ρ, multiplies square norms by at most Λ^(99 n (i+6)) Λ^(99 n (j+6)) (c / |ξ|)^(rank X').
Here Λ = `Γ.loss` is the constant of the gauge, n = `𝔰.n`, c = `P.kernelBound`, |ξ| = `P.modulus ξ`
and rank X' = `card F.FreeIndex`. -/
lemma fourierSqNormLe_floorQuadricMeasure (ξ : Aˣ) {ρ : Measure (𝔰.BesselIndex → A)} {i : ℕ}
    (hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b) :
    FourierSqNormLe T.splitGram ξ ρ (F.floorQuadricMeasure b) (Γ.vecsOfSize i) (Γ.vecsOfSize j)
      (Γ.loss ^ (99 * 𝔰.n * (i + 6)) * Γ.loss ^ (99 * 𝔰.n * (j + 6)) *
        (P.kernelBound / P.modulus ξ) ^ Fintype.card F.FreeIndex) := by
  -- In the coordinates of the basis `F.floorBasis b`, solve for `v` and `y` in different blocks.
  have h_solve {μ : Measure (𝔰.BesselIndex → A)}
      (hμ : μ = FloorGroups.floorVolume b ∨ μ = F.floorQuadricMeasure b) :
      ∃ μ₀ : Measure (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A),
        μ = μ₀.map (F.floorBasis b *ᵥ ·) ∧
        ∀ blk : Fin F.blockRank → ι, Function.Injective blk → ∀ l : ℕ,
          IsSolvedIn (.inr ∘ .inr ∘ .inl ∘ blk) μ₀ (Γ.ofSize l)
            (Γ.loss ^ (F.blockRank * (l + 1))) :=
    Γ.exists_isSolvedIn hμ
  obtain ⟨ρ', rfl, h_solved'⟩ := h_solve hρ
  obtain ⟨ρ₀, h_eq, h_solved⟩ := h_solve (.inr rfl)
  obtain ⟨blk', blk, h_inj⟩ : ∃ blk' blk : Fin F.blockRank → ι,
      Function.Injective (F.freeIndex ⊕ᵥ (blk' ⊕ᵥ blk)) := Γ.exists_blocks
  have h_inj' : Function.Injective blk' := h_inj.comp (Sum.inr_injective.comp Sum.inl_injective)
  have h_inj₀ : Function.Injective blk := h_inj.comp (Sum.inr_injective.comp Sum.inr_injective)
  have h_phase (v y : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A) :
      ξ * star (F.floorBasis b *ᵥ v) ⬝ᵥ T.splitGram *ᵥ F.floorBasis b *ᵥ y =
        ξ * star v ⬝ᵥ planeSumGram (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) *ᵥ y := by
    rw [← F.gram_floorBasis b, star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec]
  rw [h_eq]
  refine FourierSqNormLe.map ?_ (by fun_prop) (by fun_prop) h_phase measurableSet_vecsOfSize
    (fun _ ↦ mem_vecsOfSize_of_floorBasis_mulVec) fun _ ↦ mem_vecsOfSize_of_floorBasis_mulVec
  refine (IsSolvedIn.fourierSqNormLe (inner := .inr ∘ .inr ∘ .inl ∘ F.freeIndex)
    (h_solved' blk' h_inj' (i + 4)) (h_solved blk h_inj₀ (j + 4))
    (Γ.isCompact_ofSize (i + 4)).measurableSet ?_ ?_ ξ).mono ?_
  · have h_incl : Function.Injective
        (.inr ∘ .inr ∘ .inl : ι → Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) :=
      Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inl_injective)
    simpa only [Sum.comp_elim, Function.comp_assoc] using h_incl.comp h_inj
  · -- the rows of the Gram matrix at the orthonormal vectors are those of the identity
    rintro (i | i) (k | k | k | k) <;> simp [Matrix.one_apply]
  · -- the outer coordinates and one block cost `Λ ^ (99 n (l + 6))` at size `l + 4`
    grw [volume_pow_mul_le (j := i + 4), volume_pow_mul_le (j := j + 4)]

/-- The support of a correlation. Let k be a pairing kernel for the element d (`IsPairingKernel`),
let t lie in `floorGroup b`, let t⁻¹ q lie in `unipotentBelow b`, and let the matrix q x have
entries of size j. For almost every σ on floor b at which the correlation from floor b + 1 on at (σ
x, σ y) is not zero, the vector t σ⁻¹ f_b has size j + 6. -/
lemma correlation_support (ht : t ∈ floorGroup b)
    (h_size : Γ.HasMatrixSize j ((q * x : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    (hk : F.IsPairingKernel b k d) (y : T.G) (hq : t⁻¹ * q ∈ unipotentBelow b := by simp) :
    ∀ᵐ σ : T.G ∂F.floorMeasure b, F.partialCorrelation (b + 1) k (σ * x) (σ * y) ≠ 0 →
      (t : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ orbitPoint b σ ∈ Γ.vecsOfSize (j + 6) := by
  filter_upwards [ae_floorMeasure_mem] with σ hσ h_ne
  have h_conj : σ * (t⁻¹ * q) * σ⁻¹ ∈ partialUnitriangularGroup (b + 1) :=
    unipotentBelow_le_partialUnitriangularGroup (conj_mem_unipotentBelow hσ hq)
  have h_near : F.IsNear (b + 1) (σ * t⁻¹ * (q * x)) := by
    simpa [mul_assoc] using (isNear_mul_iff h_conj).2 (hk.isNear_of_partialCorrelation_ne_zero h_ne)
  have h_orbit : (t : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ orbitPoint b σ =
      orbitPoint b (σ * t⁻¹) := by
    rw [orbitPoint, orbitPoint, mulVec_mulVec]
    simp
  rw [h_orbit]
  exact orbitPoint_mem_vecsOfSize (mul_mem hσ (inv_mem ht)) h_size h_near

/-! ### Correlations along a Heisenberg group -/

/-- Let k be a pairing kernel (`IsPairingKernel`) from floor a + 1 on for the element d, and let
n = `P.heisenbergElem a t` with t = (ω, β). Suppose that (σ₀(d s d⁻¹) - σ₀(s^ε)) / M = ξ σ₀(s) for s
in the Heisenberg group `floorUnipotent a`, where σ₀ = `simpleRootSum` and M = `F.levelUnit` is the
level. Then the correlation `F.partialCorrelation` from floor a + 1 on at (n^ε x, n y) is the
integral over σ on floor a + 1 of ψ(-ξ ⟨ω, σ⁻¹ f_(a+1)⟩), with f the frame, times the correlation
from floor a + 2 on at (σ x, σ y). -/
lemma partialCorrelation_heisenbergElem_eq_integral {ξ : A} {ε : ℕ}
    (hk : F.IsPairingKernel (a + 1) k d)
    (h_twist : ∀ s ∈ floorUnipotent a,
      F.levelUnit⁻¹.val * (simpleRootSum (d * s * d⁻¹) - simpleRootSum (s ^ ε)) = ξ * simpleRootSum
        s)
    (t : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) (x y : T.G) :
    F.partialCorrelation (a + 1) k (P.heisenbergElem a t ^ ε * x) (P.heisenbergElem a t * y) =
      ∫ σ : T.G,
        ψ (-ξ * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ T.splitGram *ᵥ orbitPoint a.succ σ) *
          F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) ∂F.floorMeasure (a + 1) := by
  rw [hk.partialCorrelation_eq_integral_floorMeasure]
  refine integral_congr_ae (ae_floorMeasure_mem.mono fun σ hσ ↦ ?_)
  -- move `n` to the left of `σ` and apply the equivariance of the correlation to `s = σ n σ⁻¹`
  set s : T.G := σ * P.heisenbergElem a t * σ⁻¹ with hs_eq
  have hs : s ∈ floorUnipotent a :=
    conj_mem_floorUnipotent (heisenbergElem_mem_floorUnipotent a t) σ hσ
  have hs_unip : s ∈ unipotentBelow (a + 1) := (Subgroup.mem_inf.1 hs).right
  have h_law : F.partialCorrelation (a + 1 + 1) k (s ^ ε * (σ * x)) (s * (σ * y)) =
      ψ (F.levelUnit⁻¹.val * (simpleRootSum (d * s * d⁻¹) - simpleRootSum (s ^ ε))) *
        F.partialCorrelation (a + 1 + 1) k (σ * x) (σ * y) :=
    hk.equivariance (pow_mem hs_unip ε) hs_unip (σ * x) (σ * y)
  rw [h_twist s hs, hs_eq, simpleRootSum_conj_heisenbergElem hσ, mul_neg, ← neg_mul,
    conj_pow] at h_law
  simpa only [mul_assoc, inv_mul_cancel_left] using h_law

end New.Floors.Gauge
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Depth
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.FrobGal.smulCommClass_gal _root_.GRHReadable.New.Period.instSMulCommClassFrobGalPadicBmax _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.RealPlace.instIsHermitianUnitComplexBesselIndexJ₁ _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.measureSpaceU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.IsFreeEntry₀ _root_.GRHReadable.New.RealPlace.frameMatrix_liftUnitriangular _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.U.norm_det _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.sphereDensity _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.BesselIndex end GRHReadable.New.BesselIndex
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.HyperbolicBasis end GRHReadable.New.Floors.HyperbolicBasis
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.New.Floors.Size end GRHReadable.New.Floors.Size
namespace GRHReadable.New.Floors.TraceOne end GRHReadable.New.Floors.TraceOne
namespace GRHReadable.New.U end GRHReadable.New.U
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Depth

For a fixed position few frame vectors are deep, and for a fixed frame vector few translates of the
position leave it shallow. Both are read on vectors that look the same from the two points. A
position far from 1 has a deep vector, and a head keeps the first vectors shallow. The letters
G^(l), R^(l), U_(<l), Y^(l) are those of the head of `New.Spanning.Frames.Lengths`, and K, M those
of `New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.PlaceData.IsCommonBound.depth_le`, `New.Floors.Gauge.floorMassLe_depth_pow`,
  `New.Floors.Gauge.lintegral_depth_pow_section_le`: deep vectors are rare, also on a section.
* `New.Floors.Gauge.exists_lift_of_mem_closeBelow`,
  `New.Floors.Gauge.lintegral_heisenbergMeasure_inv_depth_le`: long coordinates force depth.
* `New.Floors.Gauge.lintegral_invDepthWeight_le`, `New.Floors.Gauge.lintegral_depthWeight_le`: the
  two halves of the weight over all floors of a head.
* `New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts`,
  `New.Floors.Gauge.exists_unit_mem_stableProducts_of_isHead`: bounded depths bound the position;
  under a head, each 𝔡_a with a < j contains a unit with bounded inverse.

Notions from other files:
* `F.IsStable l g g' ω`: ω is orthogonal to the e_b, b < l, and (g⁻¹ ω, g'⁻¹ ω') lies in
  `F.closePairs` for some ω' congruent to ω modulo these e_b.
* `F.stableProducts a x y`: the set 𝔡_a of the products ⟨e_a, ω⟩ with the ω stable at x and x y.
* `F.depth a x y`: the inverse of the volume of 𝔡_a.
* `F.depthWeight j x y`: the product over a < j of the depth^(-s), s = `F.volumeExponent`.
* `F.IsNear j g`: ξ g lies in the box `F.boxSet` for some ξ in `partialUnitriangularGroup j`.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.HyperbolicBasis _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m j : ℕ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {g x y σ ξ : T.G}

namespace PlaceData

/-- The set 𝔡_a of the points x and y, which is `F.stableProducts a x (x⁻¹ * y)`, does not change
when y alone is moved by an element ν of U_(<a) = `unipotentBelow a`. -/
lemma stableProducts_unipotentBelow_mul {ν : T.G} (hν : ν ∈ unipotentBelow a) :
    F.stableProducts a x (x⁻¹ * (ν * y)) = F.stableProducts a x (x⁻¹ * y) := by
  -- Replace the lift `w'` at the second point by `ν w'`.
  have h_subset {ν y : T.G} (hν : ν ∈ unipotentBelow a) :
      F.stableProducts a x (x⁻¹ * y) ⊆ F.stableProducts a x (x⁻¹ * (ν * y)) := by
    rintro _ ⟨w, ⟨h_orth, w', h_congr, h_close⟩, rfl⟩
    have h_orth' : IsOrthogonalBelow a w' := h_orth.of_congrBelow h_congr a.is_lt.le
    have h_congr_mul : CongrBelow a w (ν *ᵥ w') := h_congr.trans (h_orth'.congrBelow_mulVec hν)
    exact ⟨w, ⟨h_orth, ν *ᵥ w', h_congr_mul, by simpa using h_close⟩, rfl⟩
  refine Subset.antisymm ?_ (h_subset hν)
  simpa using h_subset (y := ν * y) (inv_mem hν)

/-- The depth of e_a at the points x and y does not change when y alone is moved by an element ν
of `unipotentBelow a`. -/
lemma depth_unipotentBelow_mul {ν : T.G} (hν : ν ∈ unipotentBelow a) :
    F.depth a x (x⁻¹ * (ν * y)) = F.depth a x (x⁻¹ * y) := by
  rw [depth, depth, stableProducts_unipotentBelow_mul hν]

open _root_.GRHReadable.New.U in
/-- Let X' be the span of the columns of `F.orthonormalPart`, and let W be the set of common vectors
for g, x and v: the w in X' killed by the rows of v and short from g and g x. Let φ(u) bound the
inverse volume of ⟨u, W⟩, and let σ move W to vectors orthogonal to the e_b, b < a. Then the depth
of e_a at σ g and σ g x, the inverse volume of `F.stableProducts a (σ * g) x`, is at most φ(y_X),
where y = σ⁻¹ e_a = `orbitPoint a.castSucc σ` and y_X is the vector of the products of the basis
vectors of X' with y. -/
lemma IsCommonBound.depth_le {v : Matrix (Fin 𝔰.ϱ) F.FreeIndex A}
    {φ : (F.FreeIndex → A) → ℝ≥0∞} {Λ : ℝ≥0∞} {S : Size T}
    (hφ : F.IsCommonBound S Λ (F.commonVectors g x v) φ)
    (h_orth : ∀ w ∈ F.commonVectors g x v,
      IsOrthogonalBelow a (σ *ᵥ F.orthonormalPart *ᵥ w : 𝔰.BesselIndex → A)) :
    F.depth a (σ * g) x ≤ φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ orbitPoint a.castSucc σ) := by
  -- For a common vector `w`, the vector `σ w` is stable, and `⟨e_a, σ w⟩ = ⟨y, w⟩`.
  have h_mem (w : F.FreeIndex → A) (hw : w ∈ F.commonVectors g x v) :
      star (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ orbitPoint a.castSucc σ) ⬝ᵥ w ∈
        F.stableProducts a (σ * g) x := by
    have h_short : F.IsShortFrom (σ * g) (σ * g * x) (σ *ᵥ F.orthonormalPart *ᵥ w) := by
      obtain ⟨-, hw_short⟩ := hw
      simpa [IsShortFrom, mul_assoc] using hw_short
    have h_frame : σ *ᵥ orbitPoint a.castSucc σ = Pi.single (𝔰.besselFrame a.castSucc) 1 :=
      orbitPoint_eq_iff.1 rfl
    have h_form : (σ *ᵥ F.orthonormalPart *ᵥ w : 𝔰.BesselIndex → A) (eStar a) =
        star (orbitPoint a.castSucc σ) ⬝ᵥ T.splitGram *ᵥ F.orthonormalPart *ᵥ w := by
      rw [← form_mulVec_mulVec σ, h_frame]
      simp [-mulVec_mulVec]
    refine ⟨_, h_short.isStable (h_orth w hw), h_form.trans ?_⟩
    simp only [star_mulVec_dotProduct, conjTranspose_conjTranspose,
      IsHermitianUnit.conjTranspose_eq]
  refine le_trans ?_ (hφ.inv_volume_le _)
  rw [depth]
  gcongr
  rintro _ ⟨w, hw, rfl⟩
  exact h_mem w hw

/-- The weight of length a + 1 is the weight of length a times depth^(-s) of e_a, where
s = `F.volumeExponent`. -/
lemma depthWeight_succ :
    F.depthWeight (a + 1) x y = F.depthWeight a x y * (F.depth a x y)⁻¹ ^ F.volumeExponent := by
  simp [depthWeight, filter_gt_eq_Iio, prod_Iio_mul_eq_prod_Iic, filter_ge_eq_Iic]

/-- The quotient of the weights of lengths a and a + 1 is the s-th power of the depth of e_a, where
s = `F.volumeExponent`. -/
lemma depthWeight_div_succ :
    F.depthWeight a x y / F.depthWeight (a + 1) x y = F.depth a x y ^ F.volumeExponent := by
  simp [depthWeight_succ, division_def, ENNReal.mul_inv, ENNReal.mul_inv_cancel_left,
    ENNReal.inv_pow]

end PlaceData

end New.Floors

namespace New.Floors.Gauge

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.BesselIndex _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ProbabilityTheory _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.U _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {𝔰 : Shape} [Fintype ι] [DecidableEq ι] {m j : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (Γ : Gauge F) {x : T.G} (a : Fin 𝔰.ϱ) {p : ℕ → Aˣ}

/-- A combination of the orthonormal vectors, the columns of `F.orthonormalPart`, is orthogonal to
the frame vectors e_b with b < l and b < ϱ. -/
lemma isOrthogonalBelow_orthonormalPart_mulVec {l : ℕ} (w : F.FreeIndex → A) :
    IsOrthogonalBelow l (F.orthonormalPart *ᵥ w) :=
  fun b _ ↦ by simp

/-- The bound Λ^(10⁶ n³) for all floors of a head together: at most n floors at Λ^(10⁶ n²) each,
with n = `𝔰.n` and Λ = `Γ.loss`, the constant of the gauge. -/
noncomputable abbrev floorsConst : ℝ≥0∞ := Γ.loss ^ (10 ^ 6 * 𝔰.n ^ 3)

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- An element g of `floorGroup l` does not change the coordinate of a vector at e_c for c < l. -/
lemma mulVec_apply_inl_of_mem_floorGroup {l : ℕ} {g : T.G} {c : Fin 𝔰.ϱ} (hg : g ∈ floorGroup l)
    (hc : c < l) (v : 𝔰.BesselIndex → A) :
    (g *ᵥ v : 𝔰.BesselIndex → A) (Sum.inl c) = v (Sum.inl c) := by
  have h_row (i : 𝔰.BesselIndex) :
      g.val (Sum.inl c) i = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (Sum.inl c) i :=
    apply_eq_one_apply_of_mem_floorGroup hg (Sum.inl c) i (.inl ⟨hc, c.is_lt⟩)
  conv_rhs => rw [← one_mulVec v]
  exact sum_congr rfl fun i _ ↦ congrArg (· * v i) (h_row i)

/-- Let the head p of length a + 1 be adapted (`Γ.IsHead`), x in `F.positions`, y in the box
`F.boxSet` and ν in `unipotentBelow a`, and write w_p for the Weyl element `weylElem (a + 1) p`. The
integral of the s-th power of the depth `F.depth a z x`, the inverse volume of
`F.stableProducts a z x`, at z = w_p n ν y, over the n in the Heisenberg group of floor a with z
near at a + 1, is at most |p_a|^(-r-1/2) Λ^(10⁶ n²). Here Λ = `Γ.loss`, the first factor is
`F.floorModulus a (p a)⁻¹`, and r = k + 1 + 2 (ϱ - a - 1). -/
lemma lintegral_depth_pow_section_le {y ν : T.G} (hp : Γ.IsHead (a + 1) p) (hx : x ∈ F.positions)
    (hy : y ∈ F.boxSet) (hν : ν ∈ unipotentBelow a) :
    ∫⁻ n : T.G, {z : T.G | F.IsNear (a + 1) z}.indicator
        (fun z : T.G ↦ F.depth a z x ^ F.volumeExponent) (weylElem (a + 1) p * (n * ν) * y)
      ∂heisenbergMeasure a ≤ F.floorModulus a (p a)⁻¹ * Γ.loss ^ (10 ^ 6 * (𝔰.n * 𝔰.n)) := by
  -- The vector `(w_p n ν)⁻¹ e_a` is a lift of a point `z` of the section `⟨e_a, z⟩ = star (p a)`.
  -- Its depth is at most `φ(z_X)`, for the common vectors orthogonal to the earlier vectors
  -- `(w_p n ν)⁻¹ e_b`, which are multiples of the `ν⁻¹ e*_b`.
  let forms : Matrix (Fin 𝔰.ϱ) F.FreeIndex A := (ν.val.val * F.orthonormalPart).toRows₁
  obtain ⟨φ, hφ⟩ : ∃ φ : (F.FreeIndex → A) → ℝ≥0∞,
      F.IsCommonBound Γ.toSize Γ.loss (F.commonVectors y x forms) φ :=
        Γ.exists_commonBound y hy x hx forms
  have hφ_meas : Measurable φ := hφ.measurable
  let c : Aˣ := star (p a)
  have h_depth (n : T.G) (hn : n ∈ floorUnipotent a) :
      F.depth a (weylElem (a + 1) p * (n * ν) * y) x ≤
        φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ sectionPoint a c.val n) := by
    have hn_floor : n ∈ floorGroup a := (Subgroup.mem_inf.1 hn).left
    have h_orth (w : F.FreeIndex → A) (hw : w ∈ F.commonVectors y x forms) :
        IsOrthogonalBelow a ((weylElem (a + 1) p * (n * ν) : T.G) *ᵥ F.orthonormalPart *ᵥ w :
          𝔰.BesselIndex → A) := by
      intro b hb
      have hw_ker : forms *ᵥ w = 0 := hw.left
      have h_zero : (ν *ᵥ F.orthonormalPart *ᵥ w : 𝔰.BesselIndex → A) (Sum.inl b) = 0 := by
        rw [mulVec_mulVec]
        exact congrFun hw_ker b
      have h_assoc : (weylElem (a + 1) p * (n * ν)).val.val *ᵥ F.orthonormalPart *ᵥ w =
          (weylElem (a + 1) p : T.G).val.val *ᵥ n.val.val *ᵥ ν.val.val *ᵥ
            F.orthonormalPart *ᵥ w := by
        simp only [mulVec_mulVec, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
      rw [h_assoc, weylElem_mulVec_eStar (hb.trans a.val.lt_succ_self),
        mulVec_apply_inl_of_mem_floorGroup hn_floor hb, h_zero, mul_zero]
    exact (hφ.depth_le h_orth).trans_eq (congrArg φ
      ((congrBelow_sectionPoint_orbitPoint hn_floor hν).orthonormalPart_conjTranspose_mulVec_eq
        a.is_lt.le))
  let Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞ := (Γ.vecsOfSize (20 * 𝔰.n)).indicator fun z ↦
    φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ z) ^ F.volumeExponent
  have hΨ : Measurable Ψ := .indicator (by fun_prop) measurableSet_vecsOfSize
  have h_point (n : T.G) (hn : n ∈ floorUnipotent a) :
      {z : T.G | F.IsNear (a + 1) z}.indicator (fun z : T.G ↦ F.depth a z x ^ F.volumeExponent)
        (weylElem (a + 1) p * (n * ν) * y) ≤ Ψ (sectionPoint a c.val n) := by
    refine indicator_apply_le' (fun h_near ↦ ?_) fun _ ↦ zero_le
    have h_size : sectionPoint a c.val n ∈ Γ.vecsOfSize (20 * 𝔰.n) :=
      sectionPoint_mem_vecsOfSize_of_isNear hp hy hn hν h_near
    simp only [Ψ, indicator_of_mem h_size]
    exact pow_le_pow_left' (h_depth n hn) _
  have h_section : ∫⁻ z, Ψ z ∂sectionMeasure T a c ≤
      modulus (p a)⁻¹.val ^ (2⁻¹ : ℝ) * Γ.loss ^ (10 ^ 6 * (𝔰.n * 𝔰.n)) := by
    have h_modulus : modulus c⁻¹.val = modulus (p a)⁻¹.val := by simp [c]
    have h_exp : 20 * 𝔰.n + 3 + (99 * 𝔰.n * (20 * 𝔰.n + 7) + 99 * 𝔰.n * (20 * 𝔰.n + 5 + 1)) ≤
        10 ^ 6 * (𝔰.n * 𝔰.n) := by
      nlinarith
    grw [lintegral_indicator measurableSet_vecsOfSize,
      setLIntegral_sectionMeasure_le c (hφ.lintegral_le (20 * 𝔰.n + 5)), ← pow_add, ← pow_add,
      h_modulus, pow_le_pow_right₀ Γ.one_le_loss h_exp]
  have h_heisenberg : ∫⁻ n, Ψ (sectionPoint a c.val n) ∂heisenbergMeasure (T := T) a =
      modulus (p a)⁻¹.val ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))) * ∫⁻ z, Ψ z ∂sectionMeasure T a c := by
    simp [sectionMeasure, lintegral_map hΨ (measurable_sectionPoint _), c, ← mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel]
  grw [lintegral_le_of_ae_imp ae_mem_floorUnipotent h_point, h_heisenberg, h_section, floorModulus,
    mul_assoc]

/-- The cost of floor l on the position ball: |M|^(r_l+1/2) c^(rank X') Λ^(4900 n), where
|M|^(r_l+1/2) = `F.floorModulus l`, c = `P.kernelBound` and X' has the basis `F.FreeIndex`. -/
noncomputable abbrev floorConst (l : ℕ) : ℝ≥0∞ :=
  F.floorModulus l * P.kernelBound ^ Fintype.card F.FreeIndex * Γ.loss ^ (4900 * 𝔰.n)

/-- An identity for the Heisenberg group of floor a. Let ⟨·, ·⟩ be the form of `T.splitGram`. For
t = (ω, β) let n = `P.heisenbergElem a t`, with ω extended by zero. Let ζ, ζ' be congruent modulo
the e_b, b < a, and let o be orthogonal to the e_b, b ≤ a. Then ⟨ζ, o⟩ - ⟨n⁻¹ ζ', o⟩ is the
conjugate of ⟨e_a, ζ⟩ = `ζ (eStar a)` times ⟨ω, o⟩. -/
lemma form_sub_form_heisenbergElem_inv_mulVec {ζ ζ' o : 𝔰.BesselIndex → A}
    (h_congr : CongrBelow a ζ ζ') (ho : IsOrthogonalBelow (a + 1) o)
    (t : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) :
    star ζ ⬝ᵥ T.splitGram *ᵥ o -
        star ((P.heisenbergElem (T := T) a t)⁻¹.val.val *ᵥ ζ') ⬝ᵥ T.splitGram *ᵥ o =
      star (ζ (eStar a)) * star (inclMatrix A Subtype.val *ᵥ t.1) ⬝ᵥ T.splitGram *ᵥ o := by
  set n : T.G := P.heisenbergElem a t with hn
  set ω : 𝔰.BesselIndex → A := inclMatrix A Subtype.val *ᵥ t.1 with hω
  have h_move : n *ᵥ o = o - (star ω ⬝ᵥ T.splitGram *ᵥ o) • Pi.single (Sum.inl a) 1 := by
    simp [hn, hω, heisenbergElem_mulVec, ho a a.val.lt_succ_self, sub_eq_add_neg]
  have h_unitary : star ((n⁻¹ : T.G) *ᵥ ζ') ⬝ᵥ T.splitGram *ᵥ o =
      star ζ' ⬝ᵥ T.splitGram *ᵥ n *ᵥ o := by
    simpa using (form_mulVec_mulVec n ((n⁻¹ : T.G) *ᵥ ζ') o).symm
  have h_lift : star ζ' ⬝ᵥ T.splitGram *ᵥ o = star ζ ⬝ᵥ T.splitGram *ᵥ o :=
    h_congr.form_eq_left (fun b hb ↦ ho b (hb.trans a.val.lt_succ_self)) a.isLt.le
  have h_frame : star ζ' ⬝ᵥ T.splitGram *ᵥ Pi.single (Sum.inl a) 1 = star (ζ (eStar a)) := by
    simp [splitGram_col, h_congr.apply_eStar a.isLt.le]
  rw [h_unitary, h_move, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, h_lift, h_frame]
  simp [mul_comm]

/-- The translates under U_(<l) of the points that are close to g: the z for which g⁻¹ ν z is a
close position for some ν in U_(<l). -/
def closeBelow (l : ℕ) (g : T.G) : Set T.G :=
  {z : T.G | ∃ ν ∈ unipotentBelow l, g⁻¹ * (ν * z) ∈ Γ.positionsOfSize}

/-- Two points of the position ball: if g lies in the box K = `F.boxSet` and x, y lie in the
position ball (`Γ.positionsOfSize`), then all entries of (g x (g y)⁻¹ - 1) / M have size 14, where
M = `F.levelUnit` is the level. -/
lemma hasMatrixSize_mul_inv_sub_one {g x y : T.G} (hg : g ∈ F.boxSet) (hx : x ∈ Γ.positionsOfSize)
    (hy : y ∈ Γ.positionsOfSize) :
    Γ.HasMatrixSize 14 (F.levelUnit⁻¹.val • ((g * x * (g * y)⁻¹).val.val - 1)) := by
  have hx_size : Γ.HasMatrixSize 1 (F.levelUnit⁻¹.val • (x.val.val - 1)) := hx.2
  have hy_size : Γ.HasMatrixSize 1 (F.levelUnit⁻¹.val • (y.val.val - 1)) := hy.2
  -- `y = M ((y - 1) / M) - (-1)` has size `3`, so `g y` has size `5` and its inverse size `9`.
  have hy_entries : Γ.HasMatrixSize 3 y.val.val := by
    intro a b
    have h_sub_one : F.levelUnit.val * (F.levelUnit⁻¹.val • (y.val.val - 1)) a b ∈ Γ.ofSize 2 :=
      Γ.mul_mem_ofSize Γ.levelUnit_mem_ofSize (hy_size a b)
    have h_neg_one : -(1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) a b ∈ Γ.ofSize 2 :=
      Γ.neg_mem_iff_and_star_mem_iff.1.2 (HasMatrixSize.one a b)
    simpa using sub_mem_ofSize h_sub_one h_neg_one
  have h_inv : Γ.HasMatrixSize 9 (g * y)⁻¹.val.val :=
    HasMatrixSize.inv (x := g * y) ((Γ.hasMatrixSize_boxSet hg).mul hy_entries)
  have h_diff : Γ.HasMatrixSize 4
      (g.val.val * (F.levelUnit⁻¹.val • (x.val.val - 1) - F.levelUnit⁻¹.val • (y.val.val - 1))) :=
    (Γ.hasMatrixSize_boxSet hg).mul (hx_size.sub hy_size)
  -- The matrix is `g ((x - 1) / M - (y - 1) / M) (g y)⁻¹`, of size `4 + 9 + 1`.
  simpa [mul_assoc, smul_sub, mul_sub, sub_mul] using h_diff.mul h_inv

/-- The range of the coordinates on a Heisenberg group. Let g lie in the box `F.boxSet` and let g⁻¹
y lie in the position ball (`Γ.positionsOfSize`). Let n lie in the Heisenberg group
`floorUnipotent a` of floor a, with g⁻¹ ν n y in the position ball for some ν in `unipotentBelow a`
(`Γ.closeBelow`). Then some vector v differs from (n⁻¹ - 1) e*_a by a combination of the e_b, b < a
(`CongrBelow`), and all entries of `F.levelUnit⁻¹ • v`, that is v divided by the level
`F.levelUnit`, have size 17 for the gauge Γ (`Γ.vecsOfSize 17`). -/
lemma exists_lift_of_mem_closeBelow {g y n : T.G} (hg : g ∈ F.boxSet)
    (hy : g⁻¹ * y ∈ Γ.positionsOfSize) (hn : n ∈ floorUnipotent a)
    (h_close : n * y ∈ Γ.closeBelow a g) :
    ∃ v : 𝔰.BesselIndex → A, CongrBelow a ((n⁻¹.val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
      F.levelUnit⁻¹.val • v ∈ Γ.vecsOfSize 17 := by
  -- Up to a factor in U_(<a), `n⁻¹` is the quotient `y (ν n y)⁻¹` of two points close to `g`.
  obtain ⟨ν, hν, h_pos⟩ : ∃ ν ∈ unipotentBelow a, g⁻¹ * (ν * (n * y)) ∈ Γ.positionsOfSize :=
    h_close
  obtain ⟨hn_floor, -⟩ := Subgroup.mem_inf.1 hn
  set μ : T.G := n⁻¹ * ν⁻¹ * n⁻¹⁻¹ with hμ
  have h_mem : μ ∈ unipotentBelow a := conj_mem_unipotentBelow (inv_mem hn_floor) (inv_mem hν)
  have h_quotient : g * (g⁻¹ * y) * (g * (g⁻¹ * (ν * (n * y))))⁻¹ = μ * n⁻¹ := by
    rw [hμ]
    group
  have h_size : Γ.HasMatrixSize 14 (F.levelUnit⁻¹.val • ((μ * n⁻¹).val.val - 1)) := by
    rw [← h_quotient]
    exact Γ.hasMatrixSize_mul_inv_sub_one hg hy h_pos
  refine ⟨((μ * n⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1,
    congrBelow_sub_one_mulVec (inv_mem hn_floor) h_mem, fun i ↦ ?_⟩
  rw [mulVec_single_one]
  -- this vector is a column of the matrix, and size `14` implies size `17`
  exact mem_ofSize_mono (h_size i (eStar a))

omit [TopologicalSpace A] [MeasureSpace A] [Fintype ι] [DecidableEq ι] P
  [IsHermitianUnit T.splitGram] in
/-- Moving a point and a vector by unitary elements: ⟨(g g⁻¹ n y)⁻¹ ζ, (g g⁻¹ y)⁻¹ o⟩ = ⟨n⁻¹ ζ, o⟩
for the form ⟨·, ·⟩ of `T.splitGram`. -/
lemma form_inv_mulVec_inv_mulVec_cancel (g n y : T.G) (ζ o : 𝔰.BesselIndex → A) :
    star ((g * (g⁻¹ * (n * y)))⁻¹.val.val *ᵥ ζ) ⬝ᵥ T.splitGram *ᵥ (g * (g⁻¹ * y))⁻¹.val.val *ᵥ o =
      star (n⁻¹.val.val *ᵥ ζ) ⬝ᵥ T.splitGram *ᵥ o := by
  rw [mul_inv_cancel_left, mul_inv_cancel_left, ← form_mulVec_mulVec y]
  simp

/-- The product of c (ω / M)_X with a vector u of X' is c̄ ⟨ω, u⟩ / M, where M = `F.levelUnit` is
the level, u is read as the combination `F.orthonormalPart *ᵥ u` of the orthonormal vectors, and
y_X = `F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y`. -/
lemma star_smul_orthonormalPart_dotProduct (c : A) (ω : 𝔰.BesselIndex → A) (u : F.FreeIndex → A) :
    star (c • F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ F.levelUnit⁻¹.val • ω) ⬝ᵥ u =
      F.levelUnit⁻¹.val * (star c * star ω ⬝ᵥ T.splitGram *ᵥ F.orthonormalPart *ᵥ u) := by
  -- `mulVec_mulVec` and `fromRows_mulVec` would merge or unfold the products on the right.
  simp [star_mulVec_dotProduct, mulVec_smul, ← inverse_star_unit, star_levelUnit,
    IsHermitianUnit.conjTranspose_eq, -mulVec_mulVec, -fromRows_mulVec, mul_left_comm]

/-- Let g lie in the box `F.boxSet` and let g⁻¹ y lie in the position ball (`Γ.positionsOfSize`).
Consider the integral of depth^(-s) of e_a at the points g and n y, over the n in the Heisenberg
group of floor a (measure `heisenbergMeasure a`) with n y in `Γ.closeBelow a g`. It is at most
|M|^(r+1/2) Λ^(4600 n), where the first factor is `F.floorModulus a`, Λ = `Γ.loss`, and the n in the
exponent is `𝔰.n`. Here M = `F.levelUnit` is the level, s = `F.volumeExponent`, and r is the number
of coordinates of the vector part of that group. The inverse depth `(F.depth a z x)⁻¹` is the volume
of the products of e_a with the vectors that are stable at z and z x. -/
lemma lintegral_heisenbergMeasure_inv_depth_le {g y : T.G} (hg : g ∈ F.boxSet)
    (hy : g⁻¹ * y ∈ Γ.positionsOfSize) :
    ∫⁻ n : T.G, (Γ.closeBelow a g).indicator
        (fun z : T.G ↦ (F.depth a g (g⁻¹ * z))⁻¹ ^ F.volumeExponent) (n * y)
      ∂heisenbergMeasure a ≤ F.floorModulus a * Γ.loss ^ (4600 * 𝔰.n) := by
  -- Pair a stable vector with the vectors that are common to `g` and `y`: the inverse depth at `g`
  -- and `n(ω, β) y` is at most `φ(ω_X / M)`.
  obtain ⟨φ, hφ⟩ : ∃ φ : (F.FreeIndex → A) → ℝ≥0∞,
      F.IsCommonBound Γ.toSize Γ.loss (F.commonVectors g (g⁻¹ * y) 0) φ :=
        Γ.exists_commonBound g hg _ hy.left 0
  have hφ_meas : Measurable φ := hφ.measurable
  have h_depth (t : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) × skewAdjoint A) :
      (F.depth a g (g⁻¹ * (P.heisenbergElem a t * y)))⁻¹ ≤
        φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ F.levelUnit⁻¹.val • inclMatrix A Subtype.val *ᵥ
          t.1) := by
    grw [depth, inv_inv, ← hφ.volume_le]
    gcongr
    rintro _ ⟨ζ, ⟨-, ζ', h_congr, h_close⟩, rfl⟩ u ⟨-, h_short⟩
    -- the two close pairs are those of the stable vector `ζ` and of the common vector `u`
    refine ⟨_, h_close, _, h_short, ?_⟩
    -- by unitarity `g` and `y` drop out, and the identity for the Heisenberg group is left
    rw [form_mulVec_mulVec, form_inv_mulVec_inv_mulVec_cancel,
      form_sub_form_heisenbergElem_inv_mulVec a h_congr
        (isOrthogonalBelow_orthonormalPart_mulVec u),
      star_smul_orthonormalPart_dotProduct]
  have h_volume : ∫⁻ ω in Γ.vecsOfSize 17,
      φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ ω) ^ F.volumeExponent ∂floorVolume a.succ ≤
      Γ.loss ^ (99 * 𝔰.n * (17 + 6)) * Γ.loss ^ (99 * 𝔰.n * (17 + 4 + 1)) :=
    setLIntegral_orthonormalPart_le (.inl rfl) (hφ.lintegral_le (17 + 4))
  -- The skew variable adds `17 + 2` to the exponent, and the sum is at most `4600 n` as `n ≥ 1`.
  rw [← one_mul (F.floorModulus a * _)]
  refine lintegral_heisenbergMeasure_le (j := 17) F.levelUnit h_volume
    fun t h_ne ↦ ?_
  have h_close : P.heisenbergElem a t * y ∈ Γ.closeBelow a g := mem_of_indicator_ne_zero h_ne
  constructor
  · exact Γ.exists_lift_of_mem_closeBelow a hg hy (heisenbergElem_mem_floorUnipotent a t) h_close
  · grw [one_mul, indicator_of_mem h_close, h_depth t]

/-- One floor of the weight `F.depthWeight`. The weight of length j is the product over the first j
vectors e_l of depth^(-s), where s = `F.volumeExponent` and the depth `F.depth` is the inverse
volume of 𝔡_l. Let g lie in the box `F.boxSet`. Suppose that C ≠ ∞ bounds, for all y, the integral
of `Γ.positionsOfSize.indicator (F.depthWeight a g)` at g⁻¹ ν y over ν. The measure in ν is
`ascConv heisenbergMeasure a`, the convolution of the Heisenberg measures of the floors below a.
Then for all y the same integral of length a + 1 is at most C |M|^(r+1/2) Λ^(4600 n). Here
|M|^(r+1/2) = `F.floorModulus a`, M = `F.levelUnit` is the level, r is the rank of the vector part
of the Heisenberg group of floor a, Λ = `Γ.loss` and n = `𝔰.n`. -/
lemma lintegral_depthWeight_succ_le {g : T.G} {C : ℝ≥0∞} (hg : g ∈ F.boxSet) (hC_ne : C ≠ ∞)
    (hC : ∀ y : T.G, ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight a g) (g⁻¹ * (ν * y))
      ∂ascConv heisenbergMeasure a ≤ C) (y : T.G) :
    ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * y))
      ∂ascConv heisenbergMeasure (a + 1) ≤ C * (F.floorModulus a * Γ.loss ^ (4600 * 𝔰.n)) := by
  have h_meas : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  -- Unless the integral is zero, some `g⁻¹ * (τ * y)` is a close position. Translate by `τ`.
  by_cases h_zero : ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g)
      (g⁻¹ * (ν * y)) ∂ascConv heisenbergMeasure (a + 1) = 0
  · exact h_zero.trans_le zero_le
  obtain ⟨τ, hτ, h_ne⟩ : ∃ τ ∈ unipotentBelow (a + 1),
      Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (τ * y)) ≠ 0 :=
    exists_ne_zero_of_ae ae_ascConv_mem_unipotentBelow h_zero
  have hy : g⁻¹ * (τ * y) ∈ Γ.positionsOfSize := mem_of_indicator_ne_zero h_ne
  -- On a coset `U_(<a) z` the depth of `e_a` is constant, so it leaves the integral.
  have h_coset (z : T.G) :
      ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * z))
        ∂ascConv heisenbergMeasure a ≤ C * (Γ.closeBelow a g).indicator
          (fun z : T.G ↦ (F.depth a g (g⁻¹ * z))⁻¹ ^ F.volumeExponent) z := by
    by_cases hz_zero : ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g)
        (g⁻¹ * (ν * z)) ∂ascConv heisenbergMeasure a = 0
    · exact hz_zero.trans_le zero_le
    obtain ⟨ν₀, hν₀, h_ne⟩ : ∃ ν₀ ∈ unipotentBelow a,
        Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν₀ * z)) ≠ 0 :=
      exists_ne_zero_of_ae ae_ascConv_mem_unipotentBelow hz_zero
    have hz : z ∈ Γ.closeBelow a g := ⟨ν₀, hν₀, mem_of_indicator_ne_zero h_ne⟩
    grw [indicator_of_mem hz, ← hC z, ← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_le_of_ae_imp ae_ascConv_mem_unipotentBelow fun ν hν ↦ ?_
    rw [← indicator_mul_const, ← depth_unipotentBelow_mul hν]
    exact indicator_le_indicator depthWeight_succ.le
  have h_right_inv : ascConv heisenbergMeasure (a + 1) ∗ₘ .dirac τ =
      ascConv heisenbergMeasure (a + 1) :=
    (ascConv_heisenbergMeasure_invariant hτ).left
  calc
    _ = ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g) (g⁻¹ * (ν * τ * y))
          ∂ascConv heisenbergMeasure (a + 1) := by
      conv_lhs => rw [← h_right_inv, lintegral_mconv_dirac]
    _ = ∫⁻ n : T.G, ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight (a + 1) g)
          (g⁻¹ * (ν * (n * (τ * y)))) ∂ascConv heisenbergMeasure a ∂heisenbergMeasure a := by
      -- Fubini: the measure of length `a + 1` is that of length `a` convolved with floor `a`
      rw [ascConv, lintegral_mconv_symm (by fun_prop)]
      simp only [mul_assoc]
    _ ≤ ∫⁻ n : T.G, C * (Γ.closeBelow a g).indicator
          (fun z : T.G ↦ (F.depth a g (g⁻¹ * z))⁻¹ ^ F.volumeExponent) (n * (τ * y))
          ∂heisenbergMeasure a :=
      lintegral_mono fun n ↦ h_coset (n * (τ * y))
    _ ≤ C * (F.floorModulus a * Γ.loss ^ (4600 * 𝔰.n)) := by
      grw [lintegral_const_mul' _ _ hC_ne, Γ.lintegral_heisenbergMeasure_inv_depth_le a hg hy]

/-- The integral of the weight over the position ball. Let j ≤ ϱ and let g be near at j (ξ g lies in
the box for some ξ in `partialUnitriangularGroup j`). The weight `F.depthWeight j` is the product of
the powers depth^(-s), s = `F.volumeExponent`, over the first j frame vectors. Integrate it at the
points g and ν y, over the ν for which g⁻¹ ν y lies in the position ball (`Γ.positionsOfSize`),
against the convolution of the Heisenberg measures of the floors below j. The result is at most the
product of the constants `Γ.floorConst l`, l < j. -/
lemma lintegral_depthWeight_le (hj : j ≤ 𝔰.ϱ) (g y : T.G) (h_near : F.IsNear j g) :
    ∫⁻ ν : T.G, Γ.positionsOfSize.indicator (F.depthWeight j g) (g⁻¹ * (ν * y))
      ∂ascConv heisenbergMeasure j ≤ ∏ l ∈ Finset.range j, Γ.floorConst l := by
  -- Move both points by the element `γ * n` of `R^(j)` that takes `g` into the box `F.boxSet`,
  -- then use induction on the length.
  have h_meas : MeasurableSet Γ.positionsOfSize := Γ.measurableSet_positionsOfSize
  obtain ⟨ξ, hξ, hg⟩ : ∃ ξ ∈ partialUnitriangularGroup j, ξ * g ∈ F.boxSet := h_near
  obtain ⟨γ, hγ, n, hn, rfl⟩ : ∃ γ ∈ floorGroup j, ∃ n ∈ unipotentBelow j, ξ = γ * n :=
    exists_floorGroup_mul_unipotentBelow hξ
  have h_floors (a : ℕ) (ha : a ≤ 𝔰.ϱ) (y : T.G) :
      ∫⁻ ν, Γ.positionsOfSize.indicator (F.depthWeight a (γ * n * g)) ((γ * n * g)⁻¹ * (ν * y))
        ∂ascConv heisenbergMeasure a ≤ ∏ l ∈ .range a,
          F.floorModulus l * Γ.loss ^ (4600 * 𝔰.n) := by
    induction a generalizing y with
    | zero => simp [depthWeight, ascConv, indicator_apply_le']
    | succ a ih =>
      have h_ne_top : ∏ l ∈ .range a, F.floorModulus l * Γ.loss ^ (4600 * 𝔰.n) ≠ ∞ :=
        prod_ne_top fun l _ ↦ by simp [floorModulus, mul_eq_top, Γ.loss_ne_top]
      rw [prod_range_succ]
      exact Γ.lintegral_depthWeight_succ_le ⟨a, ha⟩ hg h_ne_top (ih (by lia)) y
  have h_left_inv : .dirac n⁻¹ ∗ₘ ascConv heisenbergMeasure j = ascConv heisenbergMeasure j :=
    (ascConv_heisenbergMeasure_invariant (inv_mem hn)).right
  calc
    _ = ∫⁻ ν, Γ.positionsOfSize.indicator (F.depthWeight j g) (g⁻¹ * (n⁻¹ * (γ⁻¹ * ν * γ) * y))
          ∂ascConv heisenbergMeasure j := by
      -- the measure is invariant under `n⁻¹` and under conjugation by `γ`
      conv_lhs => rw [← h_left_inv, lintegral_dirac_mconv,
        lintegral_eq_of_dirac_mconv_eq (ascConv_heisenbergMeasure_dirac_comm γ hγ)]
    _ = ∫⁻ ν, Γ.positionsOfSize.indicator (F.depthWeight j (γ * n * g))
        ((γ * n * g)⁻¹ * (ν * (γ * y))) ∂ascConv heisenbergMeasure j := by
      have h_weight : F.depthWeight j (γ * n * g) = F.depthWeight j g :=
        funext fun z ↦ depthWeight_mul_left hξ
      rw [h_weight]
      simp [mul_assoc]
    _ ≤ ∏ l ∈ .range j, F.floorModulus l * Γ.loss ^ (4600 * 𝔰.n) := h_floors j hj (γ * y)
    _ ≤ _ := by
      -- `Γ.floorConst l` has a further factor `≥ 1` and a larger exponent
      gcongr
      grw [floorConst, ← Γ.one_le_kernelBound, one_pow, mul_one]
      gcongr
      · exact Γ.one_le_loss
      · norm_num

end New.Floors.Gauge

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Sum _root_.GRHReadable.Set _root_.Set _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.New.Floors.Size _root_.GRHReadable.New.Floors.Place _root_.GRHReadable.New.Floors.TraceOne _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.New.Floors.HyperbolicBasis _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {m j : ℕ} {p : ℕ → Aˣ} {a : Fin 𝔰.ϱ} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {g x y : T.G}

namespace Gauge

/-- Let the unit c lie in 𝔡_a = `F.stableProducts a x y`, the set of products ⟨e_a, ω⟩ with the
vectors ω that are stable at x and x y, and let c⁻¹ have size 1. Then e_a has a short dual of size 5
for the points x and x y modulo the level `F.levelUnit` (`Γ.HasShortDual`): divide a stable vector
by its product c with e_a. -/
lemma hasShortDual_of_mem_stableProducts {c : Aˣ} (hc : ↑c ∈ F.stableProducts a x y)
    (hc_size : ↑c⁻¹ ∈ Γ.ofSize 1) : Γ.HasShortDual F.levelUnit x (x * y) a 5 := by
  obtain ⟨ω, ⟨h_orth, ω', h_congr, h_close⟩, hω⟩ :
      ∃ ω : 𝔰.BesselIndex → A, F.IsStable a x (x * y) ω ∧ ω (eStar a) = c := hc
  obtain ⟨h_len, h_agree⟩ : x⁻¹.val.val *ᵥ ω ∈ Γ.vecsOfSize 1 ∧
      F.levelUnit⁻¹.val • (x⁻¹.val.val *ᵥ ω - (x * y)⁻¹.val.val *ᵥ ω') ∈ Γ.vecsOfSize 1 :=
    Γ.mem_vecsOfSize_of_mem_closePairs h_close
  refine ⟨c⁻¹.val • ω, h_orth.smul _, by simp [hω], ?_, c⁻¹.val • ω', h_congr.smul _, ?_⟩
  · simpa only [LengthLeAt, mulVec_smul] using
      mem_vecsOfSize_mono (smul_mem_vecsOfSize hc_size h_len)
  · simpa only [mulVec_smul, ← smul_sub, smul_comm F.levelUnit⁻¹.val] using
      mem_vecsOfSize_mono (smul_mem_vecsOfSize hc_size h_agree)

/-- Let u x and v y lie in the box `F.boxSet`, with u, v in the Bessel unipotent group `T.besselU`,
and let (v y - u x) / `F.levelUnit` have size 2 for Γ (`Γ.HasMatrixSize`). Then the lengths read at
x and y differ by at most size 9 modulo the level `F.levelUnit` (`Γ.GaugesDifferLe`): if ω is
orthogonal to all e_b, b < ϱ, and x⁻¹ ω has size i, then (x⁻¹ ω - y⁻¹ ω') / `F.levelUnit` has size
i + 9 for some ω' congruent to ω modulo the e_b. -/
lemma gaugesDifferLe_last_quotient_of_close {u v : T.G} (hu : u ∈ T.besselU) (hv : v ∈ T.besselU)
    (_hx : u * x ∈ F.boxSet) (hy : v * y ∈ F.boxSet)
    (h_close : Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val))) :
    Γ.GaugesDifferLe F.levelUnit x y 𝔰.ϱ 9 := by
  -- The lift is `v⁻¹ u ω`, and `x⁻¹ ω - y⁻¹ v⁻¹ u ω = (v y)⁻¹ (v y - u x) x⁻¹ ω`.
  intro i ω hω hω_len
  have h_mem : v⁻¹ * u ∈ unipotentBelow 𝔰.ϱ :=
    (unipotentBelow_eq_besselU .refl).ge (mul_mem (inv_mem hv) hu)
  refine ⟨(v⁻¹ * u).val.val *ᵥ ω, hω.congrBelow_mulVec h_mem, ?_⟩
  have h_eq : F.levelUnit⁻¹.val • (x⁻¹.val.val *ᵥ ω - y⁻¹.val.val *ᵥ (v⁻¹ * u).val.val *ᵥ ω) =
      ((v * y)⁻¹.val.val * (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val))) *ᵥ
        x⁻¹.val.val *ᵥ ω := by
    simp [smul_mulVec, sub_mulVec, mul_sub, sub_mul, mul_assoc, smul_sub]
  rw [h_eq]
  have h_size : Γ.HasMatrixSize 1 (v * y).val.val := Γ.hasMatrixSize_boxSet hy
  exact mem_vecsOfSize_mono ((h_size.inv.mul h_close).mulVec hω_len)

/-- Bounded depths bound the position. Let u x and v x y lie in the box `F.boxSet` for some u, v in
the Bessel unipotent group `T.besselU`, with (v x y - u x) / `F.levelUnit` of size 2, where
`F.levelUnit` is the level. If each set 𝔡_a = `F.stableProducts a x y` contains a unit whose inverse
has size 1, then (y - 1) / `F.levelUnit` has size 99 n (`Γ.HasMatrixSize`), where n = `𝔰.n`. -/
lemma hasMatrixSize_sub_one_of_forall_stableProducts
    (h_pair : ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
      u * x ∈ F.boxSet ∧
      v * (x * y) ∈ F.boxSet ∧
      Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * (x * y)).val.val - (u * x).val.val)))
    (h_unit : ∀ a : Fin 𝔰.ϱ, ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1) :
    Γ.HasMatrixSize (99 * 𝔰.n) (F.levelUnit⁻¹.val • (y.val.val - 1)) := by
  -- The frame is balanced at both points. Descend from Y^(ϱ) to the whole space.
  obtain ⟨u, hu, v, hv, hx, hy, h_close⟩ := h_pair
  have h_near_x : F.IsNear 𝔰.ϱ x := ⟨u, mem_partialUnitriangularGroup_of_mem_besselU hu, hx⟩
  have h_near_y : F.IsNear 𝔰.ϱ (x * y) := ⟨v, mem_partialUnitriangularGroup_of_mem_besselU hv, hy⟩
  have h_dual (a : Fin 𝔰.ϱ) : Γ.HasShortDual F.levelUnit x (x * y) a 5 := by
    obtain ⟨c, hc, hc_size⟩ : ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1 := h_unit a
    exact hasShortDual_of_mem_stableProducts hc hc_size
  have h_top : Γ.GaugesDifferLe F.levelUnit x (x * y) 𝔰.ϱ 9 :=
    gaugesDifferLe_last_quotient_of_close hu hv hx hy h_close
  -- Each floor costs `4 * 5 + 12`, and `9 + 32 ϱ` leaves room below `99 n`.
  have h_differ : Γ.GaugesDifferLe F.levelUnit x (x * y) 0 (9 + (4 * 5 + 12) * 𝔰.ϱ) :=
    h_top.on_whole_space_of_hasShortDual F.star_levelUnit Γ.levelUnit_mem_ofSize le_rfl
      (fun a ha ↦ (isBalanced_of_isNear h_near_x ha).inducedLengthLe)
      (fun a ha ↦ (isBalanced_of_isNear h_near_y ha).inducedLengthLe) fun a _ ↦ h_dual a
  exact (h_differ.hasMatrixSize_sub_one F.star_levelUnit).mono

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let j ≤ ϱ, let the heads p, q of length j be adapted (`Γ.IsHead`), and let the inverse of the
level `F.levelUnit` have size 1 (`Γ.ofSize 1`). Let x, x y, w_p⁻¹ x and w_q⁻¹ x y be near at j
(`F.IsNear`), where w_p = `weylElem j p` and w_q = `weylElem j q`. Then for a < j the set
𝔡_a = `F.stableProducts a x y` contains a unit c whose inverse has size 10 n, that is, lies in
`Γ.ofSize (10 * 𝔰.n)`. -/
lemma exists_unit_mem_stableProducts_of_isHead {q : ℕ → Aˣ} (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hq : Γ.IsHead j q) (hM : ↑F.levelUnit⁻¹ ∈ Γ.ofSize 1) (hx : F.IsNear j x)
    (hy : F.IsNear j (x * y)) (h_near_x : F.IsNear j ((weylElem j p)⁻¹ * x))
    (h_near_y : F.IsNear j ((weylElem j q)⁻¹ * (x * y))) (ha : a < j) :
    ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize (10 * 𝔰.n) := by
  -- At `z = x` and `z = x y` the vector `z⁻¹ e*_a` has size `8 ϱ + 7`, so a small multiple of
  -- `e*_a` is short from both points.
  have h_len {z : T.G} {r : ℕ → Aˣ} (hr : Γ.IsHead j r) (hz : F.IsNear j z)
      (h_near : F.IsNear j ((weylElem j r)⁻¹ * z)) :
      Γ.LengthLeAt z (8 * 𝔰.ϱ + 7) (Pi.single (eStar a) 1) := by
    obtain ⟨s, hs, h_box⟩ : ∃ s ∈ partialUnitriangularGroup j, s * z ∈ F.boxSet := hz
    have h_col : s.val.val *ᵥ Pi.single (eStar a) 1 ∈ Γ.vecsOfSize (8 * 𝔰.ϱ + 1) :=
      dual_mem_vecsOfSize Γ.hasMatrixSize_boxSet hj h_near ⟨hs, h_box⟩ hr ha
    have h_eq : z⁻¹.val.val *ᵥ Pi.single (eStar a) 1 =
        (s * z)⁻¹.val.val *ᵥ s.val.val *ᵥ Pi.single (eStar a) 1 := by
      rw [mulVec_mulVec]
      simp [mul_assoc]
    rw [LengthLeAt, h_eq]
    exact mem_vecsOfSize_mono ((Γ.hasMatrixSize_boxSet h_box).inv.mulVec h_col)
  obtain ⟨c, hc_size, hc⟩ : ∃ c : Aˣ, ↑c⁻¹ ∈ Γ.ofSize (8 * 𝔰.ϱ + 7 + 2) ∧
      ∀ ω₁ ∈ Γ.vecsOfSize (8 * 𝔰.ϱ + 7), ∀ ω₂ ∈ Γ.vecsOfSize (8 * 𝔰.ϱ + 7),
        (c.val • ω₁, c.val • ω₂) ∈ F.closePairs :=
    Γ.exists_unit_smul_mem_closePairs (8 * 𝔰.ϱ + 7) hM
  let ω : 𝔰.BesselIndex → A := c.val • Pi.single (eStar a) 1
  have h_short : F.IsShortFrom x (x * y) ω := by
    simpa only [ω, IsShortFrom, mulVec_smul] using
      hc _ (h_len hp hx h_near_x) _ (h_len hq hy h_near_y)
  have h_orth : IsOrthogonalBelow a ω := fun b hb ↦ by
    have h_ne : b ≠ a := Fin.ne_of_lt hb
    simp [ω, h_ne]
  exact ⟨c, ⟨ω, h_short.isStable h_orth, by simp [ω]⟩, mem_ofSize_mono hc_size⟩

/-- Let j ≤ `𝔰.ϱ` and let the heads p, q of length j be adapted to the gauge S. If j ≠ 0, let the
inverse of the level M = `F.levelUnit` have size 1 for S (`hM`), and let the numbers of size 10
`𝔰.n` for S have size 1 for Γ (`hS`). Let u x and v x y lie in the box `F.boxSet` for some u, v in
the Bessel unipotent group `T.besselU`, with (v x y - u x) / M of size 2. Let w_p⁻¹ x and w_q⁻¹ x y
be near at j (`F.IsNear`), where w_p = `weylElem j p` and w_q = `weylElem j q`. If each
𝔡_a = `F.stableProducts a x y` with a ≥ j contains a unit whose inverse has size 1, then (y - 1) / M
has size 99 `𝔰.n`. Sizes refer to Γ unless S is named. -/
lemma hasMatrixSize_sub_one_of_stableProducts {q : ℕ → Aˣ} (S : Gauge F) (hj : j ≤ 𝔰.ϱ)
    (hp : S.IsHead j p) (hq : S.IsHead j q) (hM : j ≠ 0 → ↑F.levelUnit⁻¹ ∈ S.ofSize 1)
    (hS : j ≠ 0 → S.ofSize (10 * 𝔰.n) ⊆ Γ.ofSize 1)
    (h_pair : ∃ u ∈ T.besselU, ∃ v ∈ T.besselU,
      u * x ∈ F.boxSet ∧
      v * (x * y) ∈ F.boxSet ∧
      Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * (x * y)).val.val - (u * x).val.val)))
    (h_near_x : F.IsNear j ((weylElem j p)⁻¹ * x))
    (h_near_y : F.IsNear j ((weylElem j q)⁻¹ * (x * y)))
    (h_unit : ∀ a : Fin 𝔰.ϱ, j ≤ a.val →
      ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ Γ.ofSize 1) :
    Γ.HasMatrixSize (99 * 𝔰.n) (F.levelUnit⁻¹.val • (y.val.val - 1)) := by
  -- Below `j` the heads provide the units, from `j` on the hypothesis `h_unit` does.
  refine hasMatrixSize_sub_one_of_forall_stableProducts h_pair fun a ↦ ?_
  by_cases ha : a < j
  · obtain ⟨u, hu, v, hv, hx, hy, -⟩ := h_pair
    have hj_ne : j ≠ 0 := by lia
    have hx_near : F.IsNear j x := ⟨u, mem_partialUnitriangularGroup_of_mem_besselU hu, hx⟩
    have hy_near : F.IsNear j (x * y) := ⟨v, mem_partialUnitriangularGroup_of_mem_besselU hv, hy⟩
    obtain ⟨c, hc, hc_size⟩ : ∃ c : Aˣ, ↑c ∈ F.stableProducts a x y ∧ ↑c⁻¹ ∈ S.ofSize (10 * 𝔰.n) :=
      S.exists_unit_mem_stableProducts_of_isHead hj hp hq (hM hj_ne) hx_near hy_near h_near_x
        h_near_y ha
    exact ⟨c, hc, hS hj_ne hc_size⟩
  · exact h_unit a (by lia)

end Gauge

end New.Floors
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Densities
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The densities as integrals over pairs of frames

For a cut Bessel function `W` and two heads (sequences of units `p`, `q`), the form of floor `j` is
a density times an integral, over a position `x` and two frames, of a weighted product of two
correlations. The file defines these forms and their majorants, and proves the descent from one
floor to the next.

Notions from other files:
* `F : PlaceData ι T m` is the data of a place: the measures of the floors, the level `F.levelUnit`
  and the compact set `F.boxSet` (the box) of the unitary group `T.G`; a `Gauge F` is a notion of
  size with a number Λ = `Γ.loss` whose powers bound moduli and volumes.
* G^(l) = `floorGroup l` and R^(l) = `partialUnitriangularGroup l` are the subgroups described in
  `New.Spanning.Frames.Lengths`, and 𝖴 = `T.besselU` is the Bessel unipotent group. A point `g` is
  near at `j` (`F.IsNear j g`) if R^(j) g meets the box.
* θ_j = `F.floorMeasure j` is the measure of floor `j`, 𝗆_j = `F.partialGroupMeasure 0 j` the
  convolution of the Heisenberg and floor measures of the floors below `j`, and 𝖬 = `F.groupMeasure`
  that of all floors.
* `F.partialCorrelation j k g y` is the correlation from floor `j` on, the integral of
  `k (σ g) (σ y)` against `F.quotientMeasureFrom j`, the convolution of the θ_l with l ≥ j.
* w_p = `weylElem j p` is the Weyl element of the first `j` hyperbolic pairs with the entries `p a`,
  and `weylRatio j p q` is the diagonal element w_q⁻¹ w_p.

## Main definitions and results

* `New.Floors.PlaceData.IsCut`, `New.Floors.PlaceData.floorForm`,
  `New.Floors.PlaceData.formIntegrandL1Norm`, `New.Floors.PlaceData.formMajorant`: the forms and
  their majorants.
* `New.Floors.Gauge.inner_besselOrbitalIntegral`: the product of two orbital integrals as a double
  integral.
* `New.Floors.Gauge.isPairingKernel_frameCorrelation`: the rules for correlations.
* `New.Floors.PlaceData.floorForm_zero_eq_integral`: the mass: the form of floor 0 is the integral
  of a square.
* `New.Floors.Gauge.integral_weight_mul_floorForm_succ`,
  `New.Floors.Gauge.integral_psi_mul_floorForm_succ`: descent from one floor to the next.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ComplexConjugate _root_.InnerProductSpace _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.RCLike _root_.Function.RCLike _root_.GRHReadable.New.Floors.Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} (j : ℕ)
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

section

/-- The density κ_j of two sequences of units `p`, `q`: the product over `a < j` of
`modulus (p a * q a) ^ (d a / 2)` with `d a = 𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))`. The power `d a / 2` is
written as the `d a`-th power of a square root. -/
def PlaceData.headDensity (_ : PlaceData ι T m) : ℝ≥0∞ :=
  ∏ a ∈ .range j, (P.modulus (p a * q a) ^ (2⁻¹ : ℝ)) ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))

/-- The squared L² norm of the correlation ⟪W x, W y⟫ for the measure `F.quotientMeasureFrom 0` in
both variables, which stands for integration over 𝖴∖G. -/
def PlaceData.pairingNormSq : ℝ≥0∞ :=
  ∫⁻ x : T.G, ∫⁻ y : T.G, ‖⟪W x, W y⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom 0

/-- The product of the second moments `F.weightedSquareIntegral` of the two correlations at `x`,
times the constant made of the squared product of `F.floorModulus a (p a)⁻¹` over a < j and of the
cube of `Γ.floorsConst`. A number has the gain `ς` at `x` if its square is at most `ς ^ 2` times
this product; the density `F.headDensity` is not included. -/
def Gauge.weightedSquareProduct : ℝ≥0∞ :=
  (∏ a ∈ .range j, F.floorModulus a (p a)⁻¹) ^ 2 * Γ.floorsConst ^ 3 *
    F.weightedSquareIntegral 0 (frameCorrelation W 1) x * F.weightedSquareIntegral j
      (frameCorrelation W (weylRatio j p q)) x

/-- At the position `x`, the point `y` is active for the heads `p`, `q`: the correlation of `y` and
`y x` is not zero, and both points are near at `j` after the Weyl elements are undone. -/
structure PlaceData.IsActive (y : T.G) : Prop where
  /-- The correlation of the two points is not zero. -/
  inner_ne_zero : ⟪W y, W (y * x)⟫_ℂ ≠ 0
  /-- The point `w_p⁻¹ y` is near at `j`. -/
  isNear_left : F.IsNear j ((weylElem j p)⁻¹ * y)
  /-- The point `w_q⁻¹ y x` is near at `j`. -/
  isNear_right : F.IsNear j ((weylElem j q)⁻¹ * (y * x))

/-- At the position `x`, every active point `y` has a frame vector e_a with `j ≤ a` whose depth
`F.depth a y x` is at least `D`. -/
def PlaceData.HasDeepVector (D : ℝ≥0∞) : Prop :=
  ∀ y : T.G, F.IsActive j p q W x y → ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ D ≤ F.depth a y x

variable {j p q W x}

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram] in
/-- For b ≤ ϱ, let x be in both R^(b+1) = `partialUnitriangularGroup (b + 1)` and G^(b) =
`floorGroup b`, so that x fixes the frame vector f_b. Then multiplying y by x on the left or on the
right leaves the diagonal entry h(f_b, y f_b) of Z(y) = `T.frameGram y` unchanged. -/
theorem frameGram_diag_mul {x : T.G} {b : Fin 𝔰.n}
    (h : x ∈ partialUnitriangularGroup (b + 1) ⊓ floorGroup b) (y : T.G) :
    T.frameGram (x * y : T.G) b b = T.frameGram y b b ∧
      T.frameGram (y * x : T.G) b b = T.frameGram y b b := by
  set f : 𝔰.BesselIndex → A := Pi.single (𝔰.besselFrame b) 1
  let mat (z : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := z
  have h_mul (z z' : T.G) : mat (z * z') *ᵥ f = mat z *ᵥ mat z' *ᵥ f := by
    simp [mat, mulVec_mulVec]
  -- The entry is `h(f, z f)`, and `x` fixes the vector `f`.
  have h_entry (z : T.G) :
      T.frameGram z b b = star f ⬝ᵥ T.splitGram *ᵥ mat z *ᵥ f := by
    simp only [f, mat, Shape.Form.frameGram, ← Pi.single_star, star_one, single_one_dotProduct,
      mulVec_single_one]
    rfl
  obtain ⟨h_unitri, h_floor⟩ : x ∈ partialUnitriangularGroup (b + 1) ∧ x ∈ floorGroup b :=
    Subgroup.mem_inf.1 h
  have h_fix : mat x *ᵥ f = f :=
    orbitPoint_eq_iff.1 ((mem_partialUnitriangularGroup_succ_iff h_floor).1 h_unitri)
  constructor
  · calc T.frameGram (x * y : T.G) b b
        = star (mat x *ᵥ f) ⬝ᵥ T.splitGram *ᵥ mat x *ᵥ mat y *ᵥ f := by
          rw [h_fix, h_entry, h_mul]
      _ = T.frameGram y b b := by rw [U.form_mulVec_mulVec, h_entry]
  · rw [h_entry, h_mul, h_fix, h_entry]

end

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.OneFrame
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instModuleHOfCoeffAction _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsMulRightInvariantSubtypeGeneralLinearGroupComplexMemSubgroupUVolume _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixOfNatForallUnitsIntVolume _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isProbabilityMeasure_haarU _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instMetricSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.instProperSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.QuadField.four_dvd_d_add_one _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.coe_fourierChar_eq_exp _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.entryMask _root_.GRHReadable.New.expU_zero _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.PeriodPair.IsIsogeny
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# One frame

After Cauchy–Schwarz each frame is paired with itself. The square of a partial correlation is
integrated over the position ball along the Heisenberg groups of the frame: a step below the pivot
uses up a weight, a step above it adds a vector by Parseval's formula. The letters G^(l), R^(l),
U_(<l), Y^(l) are those of the head of `New.Spanning.Frames.Lengths`, and K, M those of
`New.Spanning.Frames.Levels`.

## Main definitions and results

* `New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_sq_le`: Cauchy–Schwarz for a pivot whose range
  has small mass.
* `New.Floors.Gauge.lintegral_cutSquare_le`: one step above the pivot.
* `New.Floors.Gauge.lintegral_weightedSquare_le`,
  `New.Floors.Gauge.lintegral_weightedSquareIntegral_le`: the bound for one frame.
* `New.Floors.Gauge.headDensity_mul_lintegral_le_mul_pairingNormSq`: a gain on the position ball
  survives the integration.

Notions from other files:
* `F.floorMeasure l`, written θ_l: the measure of floor l, carried by G^(l) = `floorGroup l`;
  `descConv F.floorMeasure l i` is the convolution θ_{l+i−1} ∗ ⋯ ∗ θ_l.
* `F.IsPairingKernel j k d`: the rules of a correlation k(g, y) = ⟪W g, W (d y)⟫ of a Bessel
  function W, where d commutes with G^(j); `F.partialCorrelation l k`, written k_l, is the average
  of k over the floors from l on.
* `F.depthWeight l g x`, written ℘_l(g, gx): the product of negative powers of the depths of the
  first l frame vectors; `F.weightedSquare l k x g` is ℘_l(g, gx)·|k_{l+1}(g, gx)|².
* `F.weightedSquareSum k x l`, written 𝖻_l: the sum of the integrated weighted squares over the
  floors from l on; `F.weightedSquareIntegral l k x` is its integral over the floors below l.
* `F.IsNear l g`: the coset R^(l) g meets `F.boxSet`, where R^(l) = `partialUnitriangularGroup l`.
-/

namespace New.Floors.PlaceData

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ProbabilityTheory _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Set _root_.Set

variable {R ι : Type} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R]
  [Place R] [Fintype ι] [DecidableEq ι] {m j l : ℕ} {K : ENNReal}
  {T : 𝔰.Form R} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} {x g y : T.G} {k : T.G → T.G → ℂ} {d : T.G}

/-! ### Estimates for pairing kernels -/

/-- For `l ≤ 𝔰.ϱ`, the integral over σ against θ_l = `F.floorMeasure l` of the squared modulus of
the correlation `F.partialCorrelation (l + 1) k` from floor l + 1 on, taken at (σ g, σ (g x)), is at
most `F.weightedSquareSum k x l g` divided by `F.depthWeight l g x`. -/
lemma lintegral_partialCorrelation_sq_le (hl : l ≤ 𝔰.ϱ) :
    ∫⁻ σ : T.G, ‖F.partialCorrelation (l + 1) k (σ * g) (σ * (g * x))‖ₑ ^ 2 ∂F.floorMeasure l ≤
      F.weightedSquareSum k x l g / F.depthWeight l g x := by
  -- The weight is invariant under `floorGroup l`, so it leaves the integral of `F.weightedSquare`,
  -- a part of `F.weightedSquareSum`.
  have h_ne_zero : F.depthWeight l g x ≠ 0 := by simp
  have h_ne_top : F.depthWeight l g x ≠ ⊤ := by simp
  have h_square : ∀ σ ∈ floorGroup l,
      ‖F.partialCorrelation (l + 1) k (σ * g) (σ * (g * x))‖ₑ ^ 2 * F.depthWeight l g x =
        F.weightedSquare l k x (σ * g) := by
    intro σ hσ
    simp [weightedSquare, mem_partialUnitriangularGroup_of_mem_floorGroup hσ, mul_assoc, mul_comm]
  rw [ENNReal.le_div_iff_mul_le (.inl h_ne_zero) (.inl h_ne_top),
    ← lintegral_mul_const' _ _ h_ne_top, lintegral_floorMeasure_congr rfl h_square]
  grw [weightedSquareSum, ite_eq_left (Nat.lt_succ_of_le hl), ← le_self_add]

namespace IsPairingKernel

/-! ### Weighted squares and their sums over the floors -/

/-- Let `k` be a pairing kernel at any floor `j`, and let `l ≤ 𝔰.ϱ`. Then
`F.weightedSquareIntegral l k x`, the integral of `F.weightedSquareSum k x l` against θ_{l−1} ∗ ⋯ ∗
θ₀, is the integral of the weighted square `F.weightedSquare l k x` against θ_l ∗ ⋯ ∗ θ₀ plus
`F.weightedSquareIntegral (l + 1) k x`. -/
lemma weightedSquareIntegral_eq_add_succ (hk : F.IsPairingKernel j k d) (hl : l ≤ 𝔰.ϱ) :
    F.weightedSquareIntegral l k x =
      ∫⁻ g : T.G, F.weightedSquare l k x g ∂descConv F.floorMeasure 0 (l + 1) +
        F.weightedSquareIntegral (l + 1) k x := by
  -- Split off the last factor `F.floorMeasure l` of `descConv F.floorMeasure 0 (l + 1)`; the inner
  -- integral is `F.weightedSquareSum k x l`.
  rw [weightedSquareIntegral, weightedSquareIntegral, ← lintegral_add_left (by fun_prop),
    descConv_succ, lintegral_mconv_symm (by fun_prop)]
  exact lintegral_congr fun g ↦ by rw [weightedSquareSum, ite_eq_left (Nat.lt_succ_of_le hl)]

/-- For a pairing kernel `k` and `l ≤ 𝔰.n`, `F.weightedSquareIntegral l k x`, the integrated sum of
the weighted squared correlations from floor `l` on, is at most `F.weightedSquareIntegral 0 k x`,
the same quantity taken over all floors. -/
lemma weightedSquareIntegral_le_weightedSquareIntegral_zero (hk : F.IsPairingKernel j k d)
    (hl : l ≤ 𝔰.n) :
    F.weightedSquareIntegral l k x ≤ F.weightedSquareIntegral 0 k x := by
  induction l with
  | zero => rfl
  | succ l ih => grw [← ih (by lia), hk.weightedSquareIntegral_eq_add_succ (l := l) (by lia),
    ← le_add_self]

end IsPairingKernel

end New.Floors.PlaceData

noncomputable section

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.FloorGroups _root_.ComplexConjugate _root_.InnerProductSpace _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.RCLike _root_.Function.RCLike _root_.GRHReadable.New.Floors.Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} {j : ℕ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {p q : ℕ → Aˣ}
  {I : Type} [Fintype I] {W : T.G → EuclideanSpace ℂ I} {x : T.G} (Γ Γ' : Gauge F)

/-! ### Integrals of inverse depth weights and weighted squares over several floors -/

/-- Let `k` be a pairing kernel at any floor `j`, `x` any point of the group and `l + i ≤ ϱ`. The
weighted square of floor `l + i`, taken at the pair `σ g`, `σ g x`, has integral over `σ` against
the convolution of the measures of the floors from `l` to `l + i` at most
`F.weightedSquareSum k x l g`, of which it is one term once the recursion is unfolded. -/
lemma PlaceData.IsPairingKernel.lintegral_weightedSquare_le_weightedSquareSum {x : T.G}
    {k : T.G → T.G → ℂ} {d : T.G} (hK : F.IsPairingKernel j k d) {l i : ℕ} (hi : l + i ≤ 𝔰.ϱ)
    (g : T.G) :
    ∫⁻ σ : T.G, F.weightedSquare (l + i) k x (σ * g) ∂descConv F.floorMeasure l (i + 1) ≤
      F.weightedSquareSum k x l g := by
  induction i generalizing l g with
  | zero =>
    grw [weightedSquareSum, ite_eq_left (by lia), ← le_self_add]
    simp [descConv]
  | succ i ih =>
    calc ∫⁻ σ, F.weightedSquare (l + (i + 1)) k x (σ * g) ∂descConv F.floorMeasure l (i + 1 + 1)
        = ∫⁻ τ, ∫⁻ σ, F.weightedSquare (l + 1 + i) k x (σ * (τ * g))
            ∂descConv F.floorMeasure (l + 1) (i + 1) ∂F.floorMeasure l := by
          rw [descConv, lintegral_mconv_symm (by fun_prop)]
          simp only [mul_assoc, add_assoc, add_comm 1 i]
      _ ≤ ∫⁻ τ, F.weightedSquareSum k x (l + 1) (τ * g) ∂F.floorMeasure l :=
          lintegral_mono fun τ ↦ ih (by lia) (τ * g)
      _ ≤ F.weightedSquareSum k x l g := by
          conv_rhs => rw [weightedSquareSum, ite_eq_left (by lia)]
          exact lintegral_mono fun τ ↦ le_add_self

/-- Let μ be a measure on the group, in the variable x, let j ≤ ϱ and let k be a pairing kernel at
floor j. If for every floor l with `j ≤ l ≤ 𝔰.ϱ` the integral of the weighted square of floor l,
over g against the convolution θ_l ∗ ⋯ ∗ θ₀ of the floor measures and over x against μ, is at most
`c`, then the weighted square integral `F.weightedSquareIntegral j k x` has μ-integral at most
`𝔰.n * c`. -/
theorem lintegral_weightedSquareIntegral_le_of_lintegral_le {k : T.G → T.G → ℂ} {d : T.G} {c : ℝ≥0∞}
    {μ : Measure T.G} (hK : F.IsPairingKernel j k d) (hj : j ≤ 𝔰.ϱ)
    (h_term : ∀ {l : ℕ}, j ≤ l → l ≤ 𝔰.ϱ →
      ∫⁻ x : T.G, ∫⁻ g : T.G, F.weightedSquare l k x g ∂descConv F.floorMeasure 0 (l + 1) ∂μ ≤ c) :
    ∫⁻ x : T.G, F.weightedSquareIntegral j k x ∂μ ≤ 𝔰.n * c := by
  -- Add up the terms, from the top floor down to floor `j`.
  have h_partial (l : ℕ) (hjl : j ≤ l) (hl : l ≤ 𝔰.ϱ + 1) :
      l * c + ∫⁻ x, F.weightedSquareIntegral l k x ∂μ ≤ 𝔰.n * c := by
    induction hl using Nat.decreasingInduction with
    | self => simp [weightedSquareIntegral, weightedSquareSum]
    | of_succ l hl ih =>
      have hl' : l ≤ 𝔰.ϱ := by lia
      calc l * c + ∫⁻ x, F.weightedSquareIntegral l k x ∂μ
          ≤ l * c + (c + ∫⁻ x, F.weightedSquareIntegral (l + 1) k x ∂μ) := by
            simp only [hK.weightedSquareIntegral_eq_add_succ hl']
            grw [lintegral_add_left (by fun_prop), h_term hjl hl']
        _ = (l + 1 : ℕ) * c + ∫⁻ x, F.weightedSquareIntegral (l + 1) k x ∂μ := by
            rw [Nat.cast_succ, add_one_mul, add_assoc]
        _ ≤ 𝔰.n * c := ih (by lia)
  exact le_add_self.trans (h_partial j le_rfl hj.step)

/-! ### The bound for one frame -/

/-- For a pairing kernel `k`, the modulus of the correlation `F.partialCorrelation (l + 1) k` above
floor `l` does not change when its second point is multiplied on the left by an element `n` of
`unipotentBelow l`, the unipotent group of the first `l` floors. -/
lemma PlaceData.IsPairingKernel.enorm_partialCorrelation_mul_of_mem_unipotentBelow
    {k : T.G → T.G → ℂ} {d n : T.G} {l : ℕ}
    (hK : F.IsPairingKernel j k d) (hn : n ∈ unipotentBelow l) (g y : T.G) :
    ‖F.partialCorrelation (l + 1) k g (n * y)‖ₑ = ‖F.partialCorrelation (l + 1) k g y‖ₑ := by
  -- The two correlations differ by a value of `ψ`, which has modulus `1`.
  have h_law : F.partialCorrelation (l + 1) k (1 * g) (n * y) =
      ψ (F.levelUnit⁻¹.val * (simpleRootSum (d * n * d⁻¹) - simpleRootSum 1)) *
        F.partialCorrelation (l + 1) k g y :=
    hK.equivariance (one_mem _) hn g y
  rw [one_mul] at h_law
  simp [h_law, ← ofReal_norm]

/-- The cost of one step up from floor `l`: `Γ.floorConst l` below the top floor, and `1` on the top
floor, where only the group H is left, of mass at most `1` on near points. -/
def Gauge.climbConst (l : ℕ) : ℝ≥0∞ := if l < 𝔰.ϱ then Γ.floorConst l else 1

/-- If translating the Haar measure of the unipotent group of the first `l` floors by `σ` on the
left is the same as translating it by `t` on the right, then moving `g`, `y` to `σ g`, `t y` does
not change the mass of the position ball. -/
lemma Gauge.closeMass_mul_mul {l : ℕ} {g y σ t : T.G}
    (h : dirac σ ∗ₘ ascConv heisenbergMeasure l = ascConv heisenbergMeasure l ∗ₘ dirac t) :
    Γ.closeMass l (σ * g) (t * y) = Γ.closeMass l g y := by
  -- Substitute `ν ↦ σ⁻¹ ν t` in the integral on the right.
  have h_subst : Γ.closeMass l g y =
      ∫⁻ ν : T.G, Γ.positionsOfSize.indicator 1 (g⁻¹ * (σ⁻¹ * ν * t * y))
        ∂ascConv heisenbergMeasure l :=
    lintegral_eq_of_dirac_mconv_eq h
  rw [h_subst]
  simp [closeMass, mul_assoc]

/-- Let `g` be near at `a + 1`. Let `n₀` lie in the Heisenberg group `floorUnipotent a` and `ν₀` in
`unipotentBelow a`, and let `g⁻¹ ν₀ n₀ y` lie in the position ball `Γ.positionsOfSize`. Then there
are `t` in `partialUnitriangularGroup (a + 1) ⊓ floorGroup a` and `ν` in `unipotentBelow (a + 1)`
with two properties. First, the matrix `t ν g` has size 1 for the gauge `Γ`. Second, for each `n` in
the Heisenberg group with `n y` in `Γ.closeBelow a g`, some vector `v` differs from (t n₀ (t n)⁻¹ -
1) e*_a by a combination of the e_b, b < a (`CongrBelow`), and has size 17 after division by the
level unit `F.levelUnit`. -/
lemma Gauge.exists_centre_of_isNear (Γ : Gauge F) (a : Fin 𝔰.ϱ) {g y n₀ ν₀ : T.G}
    (h_near : F.IsNear (a + 1) g) (hn₀ : n₀ ∈ floorUnipotent a) (hν₀ : ν₀ ∈ unipotentBelow a)
    (hy₀ : g⁻¹ * (ν₀ * (n₀ * y)) ∈ Γ.positionsOfSize) :
    ∃ t ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a, ∃ ν ∈ unipotentBelow (a + 1),
      Γ.HasMatrixSize 1 (t * ν * g).val.val ∧
      ∀ n ∈ floorUnipotent a, n * y ∈ Γ.closeBelow a g → ∃ v : 𝔰.BesselIndex → A,
        CongrBelow a (((t * n₀ * (t * n)⁻¹).val.val - 1) *ᵥ Pi.single (eStar a) 1) v ∧
        F.levelUnit⁻¹.val • v ∈ Γ.vecsOfSize 17 := by
  -- Write the element `ξ` that moves `g` into the box as `t * ν`. The point `t ν ν₀ n₀ y` is close
  -- to `ξ g`, and its translate by `t n (t n₀)⁻¹` lies in `Γ.closeBelow a (ξ g)`.
  obtain ⟨ξ, hξ, h_box⟩ := h_near
  obtain ⟨t, ht, ν, hν, rfl⟩ : ∃ t ∈ floorGroup a, ∃ ν ∈ unipotentBelow a, ξ = t * ν :=
    exists_floorGroup_mul_unipotentBelow (partialUnitriangularGroup_anti a.val.le_succ hξ)
  have ht_mem : t ∈ partialUnitriangularGroup (a + 1) ⊓ floorGroup a :=
    ⟨(mul_mem_cancel_right (unipotentBelow_le_partialUnitriangularGroup hν)).1 hξ, ht⟩
  have hν_succ : ν ∈ unipotentBelow (a + 1) := by grind
  refine ⟨t, ht_mem, ν, hν_succ, Γ.hasMatrixSize_boxSet h_box, ?_⟩
  rintro n hn ⟨μ, hμ, hy⟩
  -- Put `δ = n n₀⁻¹`; the translating element is `t δ t⁻¹`.
  let δ : T.G := n * n₀⁻¹
  have hδ : δ ∈ floorUnipotent a := mul_mem hn (inv_mem hn₀)
  have h_move : t * n * (t * n₀)⁻¹ ∈ floorUnipotent a := by
    obtain ⟨s, hs, r, hr, rfl⟩ : ∃ s ∈ floorGroup (a + 1), ∃ r ∈ floorUnipotent a, t = s * r :=
      exists_floorGroup_mul_floorUnipotent ht_mem
    have h_inner : r * δ * r⁻¹ ∈ floorUnipotent a := mul_mem (mul_mem hr hδ) (inv_mem hr)
    have h_outer : s * (r * δ * r⁻¹) * s⁻¹ ∈ floorUnipotent a :=
      conj_mem_floorUnipotent h_inner s hs
    simpa [δ, mul_assoc] using h_outer
  -- The translate is `t δ ν ν₀ n₀ y`, and `κ = t ν μ δ (ν ν₀)⁻¹ δ⁻¹ t⁻¹` moves it to `t ν μ n y`.
  let κ : T.G := t * (ν * μ * (δ * (ν * ν₀)⁻¹ * δ⁻¹)) * t⁻¹
  have h_conj : δ * (ν * ν₀)⁻¹ * δ⁻¹ ∈ unipotentBelow a :=
    conj_mem_unipotentBelow hδ.1 (inv_mem (mul_mem hν hν₀))
  have hκ : κ ∈ unipotentBelow a := conj_mem_unipotentBelow ht (mul_mem (mul_mem hν hμ) h_conj)
  have h_close : t * n * (t * n₀)⁻¹ * (t * ν * (ν₀ * (n₀ * y))) ∈ Γ.closeBelow a (t * ν * g) :=
    ⟨κ, hκ, by simpa [κ, δ, mul_assoc] using hy⟩
  have h_start : (t * ν * g)⁻¹ * (t * ν * (ν₀ * (n₀ * y))) ∈ Γ.positionsOfSize := by
    simpa [mul_assoc] using hy₀
  simpa [mul_assoc] using Γ.exists_lift_of_mem_closeBelow a h_box h_start h_move h_close

/-- Let `p`, `q` be sequences of units of the ring `A` of the place `P`, with modulus |·|, let
`j ≤ ϱ` and r_a = `𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))`. In the product over a < j of |p_a q_a|^(r_a) (the
squared `F.headDensity`), |p_a|^(-(2 r_a + 1)) (the squared `F.floorModulus`) and
|p_a / q_a|^(r_a + 1), the powers of |p_a| cancel and |q_0 ⋯ q_(j-1)|⁻¹ is left. -/
lemma PlaceData.headDensity_sq_mul_eq_modulus (F : PlaceData ι T m) (p q : ℕ → Aˣ) (hj : j ≤ 𝔰.ϱ) :
    F.headDensity j p q ^ 2 * (∏ a ∈ range j, F.floorModulus a (p a)⁻¹) ^ 2 *
        ∏ a ∈ range j, P.modulus (p a / q a).val ^ (𝔰.k + 2 * (𝔰.ϱ - a)) =
      P.modulus (∏ a ∈ range j, q a)⁻¹.val := by
  rw [← Finset.prod_inv_distrib, Units.coe_prod, map_prod, headDensity, ← prod_pow, ← prod_pow,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun a ha ↦ ?_
  rw [floorModulus]
  set r : ℕ := 𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)) with hr
  have h_exp : 𝔰.k + 2 * (𝔰.ϱ - a) = r + 1 := by grind
  have h_sqrt (z : ℝ≥0∞) : (z ^ (2⁻¹ : ℝ)) ^ 2 = z := rpow_inv_natCast_pow two_ne_zero z
  -- An identity of monomials in the units `p a`, `q a`: compare exponents additively.
  have h_units : (p a * q a) ^ r * (((p a)⁻¹ ^ r) ^ 2 * (p a)⁻¹) * (p a / q a) ^ (r + 1) =
      (q a)⁻¹ := by
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow, ofMul_inv, ofMul_div]
    module
  rw [h_exp, pow_right_comm, h_sqrt, mul_pow, h_sqrt, ← h_units]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]

end New.Floors

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.RealPlaceGauge
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.DiscreteSeries.intDiagonal _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.Fock.realWeil_vacVector_apply_zero _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsClassFunction _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.Space.omega_finHeisenbergOp _root_.GRHReadable.New.U.block_val _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.algebraMap_pow_card_pred_eq_one _root_.GRHReadable.New.circleChar_inv_apply _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.detOn_apply _root_.GRHReadable.New.isAccretive_blockDiagPart_inv_mul _root_.GRHReadable.New.lowerMask _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.pow_pred_eq_one_iff _root_.GRHReadable.New.relEval _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.smul_algebraMap_eq_algebraMap_smul _root_.GRHReadable.New.smul_natCast' _root_.GRHReadable.New.stdLattice.star_mulVec_dotProduct_mulVec _root_.GRHReadable.New.stdLevel.map_apply _root_.GRHReadable.New.subst_rescale_eq_subst_smul
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.RealPlace end GRHReadable.New.RealPlace
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Floor measures at the complex place: Haar measure, place datum and gauge

The group `New.Shape.G₁` is the unitary group of the complex form with basis `e_a`, `x_i` (`i : κ`),
`z`, `e*_a`. Here the `e_a, e*_a` are `ϱ` hyperbolic pairs, the `x_i` are orthonormal and
`h(z, z) = -1`. The filling argument at a place needs a place datum (`New.Floors.PlaceData`) and a
gauge (`New.Floors.Gauge`). A place datum consists of measures on the floors of a tower of
subgroups, a set of close pairs of vectors and a box; a gauge consists of sizes in which volumes are
bounded by powers of one constant. The place `ℂ` lies over a real place of the totally real field,
and the docstrings call it a real place.

## Main definitions and results

* `New.Floors.ascConv_heisenbergMeasure_eq_besselHaar`: the convolution of the measures
  `New.Floors.Place.heisenbergMeasure` on the Heisenberg groups of the floors is
  `New.Shape.besselHaar`, Lebesgue measure in the free entries of the unipotent group
  `New.Shape.Form.besselU`. Both are invariant, and the Gaussian `New.Floors.dualColumnGaussian`
  fixes the constant.
* `New.Floors.RealPlaceSizes.complexData`, `New.Floors.RealPlaceSizes.gauge`: the place datum and
  the gauge at `ℂ`.
* `New.Floors.RealPlaceSizes.haarRatio`,
  `New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul`: the product measure
  `New.Floors.PlaceData.groupMeasure` over all floors is a finite positive multiple of the Haar
  measure, and the multiple is bounded by a ratio of volumes `New.volU` of compact unitary groups.
  The bound (`New.Floors.RealPlaceSizes.inv_groupMeasure_le`) compares two descriptions of the fibre
  measure of the Gram map on tuples `(y_0, y*_0, …, y_(ϱ-1), y*_(ϱ-1), y_ϱ)`: by Haar measure, and
  by choosing the vectors in turn.
* `New.Floors.RealPlaceSizes.exists_orthonormal_mul_eq_zero_and_fixed`: common subspaces of two
  points at `ℂ`, orthogonal to `n` given vectors, of each rank up to the free rank less `3 n`.
* `New.Floors.lengthAt`, `New.Floors.inducedLength`, `New.Floors.realDepth`: the Euclidean length at
  a point of `G₁`, the induced length on a quotient along the frame, and the depth of a frame vector
  as the infimum of |ζ|_g² + |ζ|_g'² over its duals ζ.
* `New.Floors.RealPlaceSizes.stableProducts_eq`, `New.Floors.RealPlaceSizes.depth_eq`: the set 𝔡_a
  (`New.Floors.PlaceData.stableProducts`) is a disc, and its inverse area
  `New.Floors.PlaceData.depth` is `New.Floors.realDepth` divided by π.

Notions from other files:
* `New.Floors.complexPlace`: The place `ℂ`: `τ = 1/2`, `δ = i/2`, `ν` the image of Lebesgue measure
  under `r ↦ r i`, modulus `‖x‖ ^ 2`, character `x ↦ exp (x - x̄)` and constant
  `kernelBound = π ^ 2`.
* `New.Floors.cellChart`: The chart of floor `l`: if `l = ϱ` and `c ≠ 0`, the boost with parameter
  `c / min 1 ‖c‖`; otherwise the Weyl element `floorWeyl l c`, which is `1` if `l ≥ ϱ` or `c = 0`.
* `New.Floors.cellLaw`: for floor l, the image of the measure with density `cellDensity 𝔰 l` on ℂ
  under `c ↦ (cellChart 𝔰 l c)⁻¹`; the chart is a Weyl element below the top floor ϱ.
* `New.Floors.PlaceData.floorMeasure`: the measure θ_l of floor l of place data; `groupMeasure` is
  𝖬 = (η_{ϱ+1} ∗ θ_{ϱ+1}) ∗ ⋯ ∗ (η₀ ∗ θ₀), with η_l = `Place.heisenbergMeasure l`.
* `New.LeGramFibre J E m`: the law of `g E` under `m` is at most the fibre measure of the Gram map
  on the tuples with the Gram matrix of `E`.

## Relation to the literature

See `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

noncomputable section

/-!
## Convolution of the measures of the Heisenberg groups

The pair of index `a` has floor `a`, `z` has floor `ϱ` and the `x_i` have floor `ϱ + 1`
(`New.Floors.FloorGroups.floorOf`).
-/

namespace New.Floors

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.RealPlace _root_.Fintype _root_.Real _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Finset _root_.Finset

variable {𝔰 : Shape}

/-- The Gaussian exp(−π Σ_{b<l}(Σ_i |g_{i,e*_b}|² + (Im g_{e_b,e*_b})²)) on G₁, the inner sum over
the indices i of floor greater than b. -/
noncomputable abbrev dualColumnGaussian (l : ℕ) (g : 𝔰.G₁) : ENNReal :=
  ‖rexp
    (-π *
      ∑ b : Fin 𝔰.ϱ with b.val < l,
        let w : 𝔰.BesselIndex → ℂ := g.val.val *ᵥ Pi.single (eStar b) 1
        ∑ i : 𝔰.BesselIndex with b < floorOf i, ‖w i‖ ^ 2 + (w (Sum.inl b)).im ^ 2)‖ₑ

/-- The Heisenberg element of floor `a` with vector `v` (on the floors above `a`) and skew parameter
`β` sends `e*_a` to `e*_a + v + (β - τ h(v, v)) e_a`, where `v` is extended by zero. -/
lemma heisenbergElem_mulVec_single_eStar (a : Fin 𝔰.ϱ)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) (β : skewAdjoint ℂ) :
    ((TraceOne.heisenbergElem a (v, β) : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
        Pi.single (eStar a) 1 =
      Pi.single (eStar a) 1 + inclMatrix ℂ Subtype.val *ᵥ v +
        (β - TraceOne.element * star (inclMatrix ℂ Subtype.val *ᵥ v) ⬝ᵥ
          𝔰.J₁ *ᵥ inclMatrix ℂ Subtype.val *ᵥ v) • Pi.single (Sum.inl a) 1 := by
  rw [heisenbergElem_mulVec]
  simp [inclMatrix_val_mulVec]

/-- A Heisenberg element of floor `a` fixes the basis vectors `e*_b` with `b < a`. -/
lemma heisenbergElem_mulVec_single_eStar_of_lt {a b : Fin 𝔰.ϱ} (hb : b < a)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) (β : skewAdjoint ℂ) :
    ((TraceOne.heisenbergElem a (v, β) : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
        Pi.single (eStar b) 1 =
      Pi.single (eStar b) 1 := by
  rw [heisenbergElem_mulVec]
  simp [inclMatrix_val_mulVec, hb.ne', hb.not_gt]

/-- At the place `ℂ` the measure `heisenbergMeasure a` on the Heisenberg group of floor `a < ϱ` is
the image of Lebesgue measure in `(v, r)` under the map to the Heisenberg element with vector `v`
and skew parameter `r i`. -/
lemma lintegral_heisenbergMeasure_complex (a : Fin 𝔰.ϱ) {f : 𝔰.G₁ → ENNReal} (hf : Measurable f) :
    ∫⁻ g : 𝔰.G₁, f g ∂complexPlace.heisenbergMeasure a =
      ∫⁻ x : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) × ℝ,
        f (TraceOne.heisenbergElem a (x.1, ⟨x.2 * .I, by simp [skewAdjoint.mem_iff]⟩)) := by
  let skew (r : ℝ) : skewAdjoint ℂ := ⟨r * .I, by simp [skewAdjoint.mem_iff]⟩
  have h_skew : MeasurePreserving skew volume complexPlace.skewMeasure := ⟨by fun_prop, rfl⟩
  rw [Place.heisenbergMeasure, dite_eq_left a.is_lt, lintegral_map hf (by fun_prop)]
  exact (((MeasurePreserving.id volume).prod h_skew).lintegral_comp (by fun_prop)).symm

end New.Floors

/-!
## The place datum and the gauge at the complex place

`∗ₘ` is convolution of measures. In comments 𝖴 is the unipotent group `New.Shape.Form.besselU` and H
the image of `U(κ)` in `G₁`.
-/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Frames.Shells
attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors.Place end GRHReadable.New.Floors.Place
namespace GRHReadable.New.Floors.PlaceData end GRHReadable.New.Floors.PlaceData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The sum over the shells

The positions are cut into shells by their height. On one shell the bound for one frame loses a
power of the height. Below a threshold this loss is affordable. Above it every position has a deep
vector, whose gain pays for the loss. The argument is the same at a real place and at the finite
places; the shells that are summed have the powers of 2 as heights.

Notions from other files:
* A `PlaceData` `F` at the place is its data: a unit `F.levelUnit`, the positions, a compact box and
  measures.
* A gauge `Γ` is a notion of size at the place, with a scale `Γ.loss ≥ 2` that bounds volumes.
* `F.formMajorant` is the integral of the moduli of the two correlations of `W` at a position, and
  `Γ.weightedSquareProduct` is the product of their second moments, with a constant.
* `F.FloorMassLe j V 1` says that the mass of floor `j` near the next floor is at most `V`.

Contents of this file:
* `New.Floors.Gauge.IsShell`: a set of positions with a finite height at least 1. It is covered by
  few position balls (`New.Floors.Gauge.positionsOfSize`, each for its own gauge).
* `New.Floors.Gauge.IsShell.setLIntegral_le`: one shell.
* `New.Floors.Gauge.IsShell.setLIntegral_formMajorant_le`: the gain on a remote shell.
* `New.Floors.Gauge.IsShell.setLIntegral_le_inv_height`: a few factors of the gain pay for the
  growth in the height.
* `New.Floors.Gauge.lintegral_le_of_shells`: the sum over the shells. The integral over a shell is
  at most a common bound times the inverse of the height, and `∑ 2⁻¹ ^ i = 2`.
-/

noncomputable section

namespace New.Floors

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.ENNReal _root_.Fintype _root_.GRHReadable.New.Floors.PlaceData _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Floors.Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} {T : 𝔰.Form A}
  [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {I : Type} [Fintype I]

/-- The unit in which integrals over positions are measured: the product of the moduli
`F.floorModulus l` of the level `F.levelUnit` on the Heisenberg groups (at finite places the volume
of the congruence subgroup of the unipotent group), times a power of the constant `P.kernelBound` of
Plancherel's formula, times the squared `L²` norm `F.pairingNormSq W` of the correlation of `W`. -/
def PlaceData.shellNormalization (F : PlaceData ι T m) (W : T.G → EuclideanSpace ℂ I) : ℝ≥0∞ :=
  (∏ l ∈ range 𝔰.ϱ, F.floorModulus l) * P.kernelBound ^ (card F.FreeIndex * 𝔰.ϱ) * F.pairingNormSq W

/-- For a gauge `Γ`, heads `p`, `q` of length `j` and the function `W`, a set `S` is a shell of the
given finite height at least 1 if it is covered by few position balls, and if a large height forces
a deep vector at each of its points. -/
structure Gauge.IsShell (Γ : Gauge F) (j : ℕ) (p q : ℕ → Aˣ) (W : T.G → EuclideanSpace ℂ I)
    (S : Set T.G) (height : ℝ≥0∞) : Prop where
  /-- The height is at least 1. -/
  one_le_height : 1 ≤ height
  /-- The height is finite. -/
  height_ne_top : height ≠ ∞
  /-- `S` is covered by few position balls: for `x` in `S` the matrix `(x - 1) / F.levelUnit` has
  size 1 in the sense of one of at most `2 height ^ (9 n)` gauges `Γ'`, that is, `x` is in
  `Γ'.positionsOfSize`, and the scales `Γ'.loss` are at most `Γ.loss height²`. -/
  exists_cover : ∃ 𝒢 : Finset (Gauge F), (#𝒢 : ℝ≥0∞) ≤ 2 * height ^ (9 * 𝔰.n) ∧
    S ⊆ ⋃ Γ' ∈ 𝒢, Γ'.positionsOfSize ∧ ∀ Γ' ∈ 𝒢, Γ'.loss ≤ Γ.loss * height ^ 2
  /-- Far means deep: if `σ < 1` and `Γ.loss ^ (1200 n²) ≤ σ^(400 n²) height`, every active point
  has a vector of depth at least `σ⁻²` after the head. -/
  hasDeepVector : ∀ x ∈ S, ∀ σ : ℝ≥0∞, σ < 1 → Γ.loss ^ (1200 * 𝔰.n ^ 2) ≤ σ ^ (400 * 𝔰.n ^ 2) *
    height →
    F.HasDeepVector j p q W x (σ ^ 2)⁻¹

/-- A shell lies in the set `F.positions` of positions of the level. -/
lemma Gauge.IsShell.subset_positions {Γ : Gauge F} {j : ℕ} {p q : ℕ → Aˣ}
    {W : T.G → EuclideanSpace ℂ I} {S : Set T.G} {height : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) : S ⊆ F.positions := by
  obtain ⟨𝒢, -, h_subset, -⟩ := hS.exists_cover
  intro x hx
  obtain ⟨Γ', -, h_close⟩ := Set.mem_iUnion₂.1 (h_subset hx)
  simp only [Gauge.positionsOfSize] at h_close
  exact h_close.1

/-- The height of a shell is finite and not zero, so it cancels against its inverse. -/
lemma Gauge.IsShell.inv_height_mul_height {Γ : Gauge F} {j : ℕ} {p q : ℕ → Aˣ}
    {W : T.G → EuclideanSpace ℂ I} {S : Set T.G} {height : ℝ≥0∞}
    (hS : Γ.IsShell j p q W S height) : height⁻¹ * height = 1 :=
  ENNReal.inv_mul_cancel (one_pos.trans_le hS.one_le_height).ne' hS.height_ne_top

end New.Floors

end
end GRHReadable
end


