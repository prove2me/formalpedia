-- Prove2me | Definitions.hex_50.hex_1a.Def_GRHReadableT190
-- name    : GRHReadableT190
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T01:13:54.809046+00:00
-- url     : https://prove2.me/theorems/501ae2d6-7ac9-5fd8-9327-188c8ada8e15
-- title:
--   Definitions bundle GRHReadableT190 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 10 declarations of that development: 5 definitions and 5 theorems. The definitions and types are `GRHReadable.New.Data.goodPoincare`, `GRHReadable.New.Data.poincare`, `GRHReadable.New.Data.scaledPoincare`, `GRHReadable.New.Rows.periodLift`, `GRHReadable.New.Rows.twistFactor`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `New.OneLift.ComparisonOperator.GluingMaps`, `New.OneLift.ComparisonOperator.ThreeExchanges`, `New.Spanning.SecondMoment.SpanningTheorem`, `New.Spanning.Unfolding.SeriesPeriod`.
--
--   **Imports.** It imports the bundles `GRHReadableT186`, `GRHReadableT187` and `GRHReadableT188` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT193`, `GRHReadableT212`, `GRHReadableT213`, `GRHReadableT214`, `GRHReadableT215`, `GRHReadableT217`, `GRHReadableT218` and `GRHReadableT247`; the statements `GRHReadable.New.Data.heckeValueProd_div_eq`, `GRHReadable.New.Data.inner_goodLift_comparisonOp`, `GRHReadable.New.Data.isSpread_goodPoincare`, `GRHReadable.New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`, `GRHReadable.New.Rows.inner_periodLift`, `GRHReadable.New.Rows.isOrthogonalToFalseLifts_glue_periodLift`, `GRHReadable.New.Rows.periodLift_injective`, `GRHReadable.New.Rows.twistFactor_ne_zero` and `GRHReadable.New.Rows.twistFactor_smul_adjoint_glue_comp`; the proofs of `GRHReadable.New.Data.exists_choiceFn_approx`, `GRHReadable.New.Data.heckeValueProd_div_eq`, `GRHReadable.New.Data.heightLe_liftDeterminant_ratio`, `GRHReadable.New.Data.inner_goodLift_comparisonOp`, `GRHReadable.New.Data.integral_mul_sum_choiceFn_eq_zero`, `GRHReadable.New.Data.isOrthogonalToFalseLifts_comparisonOp`, `GRHReadable.New.Data.isSpread_goodPoincare`, `GRHReadable.New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`, `GRHReadable.New.Rows.inner_periodLift`, `GRHReadable.New.Rows.isOrthogonalToFalseLifts_glue_periodLift`, `GRHReadable.New.Rows.periodLift_injective`, `GRHReadable.New.Rows.twistFactor_ne_zero` and `GRHReadable.New.Rows.twistFactor_smul_adjoint_glue_comp`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_10.hex_a1.Def_GRHReadableT186
import Definitions.hex_89.hex_e5.Def_GRHReadableT187
import Definitions.hex_9c.hex_ba.Def_GRHReadableT188

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ThreeExchanges
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.RealPlace.instIsUnimodularHaarBesselHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isUnimodularHaar_besselHaar₀ _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.det_paddedLeading _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.Gauge.one_le_loss _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.PlaceData.depthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.depthWeight_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.invDepthWeight_mul_left _root_.GRHReadable.New.Floors.PlaceData.isNear_mul_iff _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.PlaceData.volume_stableProducts_ne_zero_ne_top _root_.GRHReadable.New.Floors.frameCorrelation _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RealPlace.sqrt_eq_sqrt_oneSubNormSqInvCorner _root_.GRHReadable.New.RealPlace.subframeIndex_castSucc _root_.GRHReadable.New.RealPlace.subframeIndex_last _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.cmSign_star _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.linkMatrix_mulVec _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.orthogonal_isotropicFramePair_iff _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Heisenberg.IsVacuum end GRHReadable.New.Heisenberg.IsVacuum
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Three exchanges: the carrier, the third exchange and its left side as a theta series

The exchange identity (`New.Rows.exists_mul_stdClassSum_eq_integral_modKernel`) is applied three
times, until only a number is left of the twist. The first two exchanges evaluate a class sum of
twisted square kernels on the space S of signature (2m, m) as a multiple of the carrier φ° =
`New.Rows.carrierForm`, the theta lift of the constant function 1 from the definite group U(0, m) to
U(S). The third exchange equates a multiple of a double class sum of kernels with 𝖥_i =
`New.Data.choiceFn j i`, the function on U(W_j) given by the integral of the carrier against a theta
kernel. The modulus of the product of the three constants is given by the product Γ_j of Hecke
values at three pairs (ν, z) of a character and an integer.

Letters: the twist is ϑ, υ = `upsilonU1` is the splitting character on U(1), and I_m = E^m is the
standard definite space of rank m.

## Main definitions and results

* `New.Data.exchangePair`: three pairs for each `1 ≤ j ≤ m`, indexed by `none` and the two signs.
* `New.Data.heckeValueProd`: the product `Γ_j` of the values `Exchange.lValueProd` at the inverses
  of the characters of these pairs, twisted by a tame character or its inverse. It is not divided by
  its value at the trivial twist.
* `New.Rows.exists_mul_stdClassSum_eq_carrierForm`, from the first two exchanges: for even `m` and a
  character c of weight 0 that is tame for (𝔪, χ), the carrier is a constant γ of known size times a
  class sum of `New.Rows.carrierCoeff` times a theta kernel twisted by χ∘det.
* `New.Rows.carrierForm_mem_rapidOfLevel_and_isAdelicHol`: for even `m`, if there is a tame
  character of weight 0, the carrier lies in `New.Rows.rapidOfLevel` for every level. So it has full
  level and is rapidly decreasing. It is also holomorphic.
* `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn`,
  `New.Data.thirdExchangeLeftSide_eq_kernelClassSum`: a number times a double class sum of kernels
  is 𝖥_i, and this double sum is a theta series on U(W_j).

Notions from other files:
* `New.Data.chiM`, `New.Data.chiMLocal`: a fixed character χ of U(1)(𝔸) of weight 0 and its tame
  part ω, which is trivial off the chosen places and has order greater than 8m at each of them.
* `New.Data.goodForms`: The good forms on V: the image of the idempotent e₀ of ℂ[𝖦] acting on forms
  of principal level at the chosen places above p₀ and p₁.
* `New.Data.signsW`: Signs ±1 on the indices i in `New.Data.RowIndex` for W_j: −1 when
  `New.Data.basisNumber`(i) ≥ `New.Data.posRank` j, and +1 otherwise.
* `New.Rows.IsAdelicHol`: For every adelic g, the function h ↦ F(g·(h,1)) on the archimedean group
  is holomorphic of the given weight for the given order (`New.IsHolOfWeight`).
* `New.Data.kernelWeight`: The weight `New.staircaseWeight` on W_j for the pair (W_j, V°).

## Relation to the literature

The twisted theta kernel of an indefinite and a definite unitary group of equal rank, summed against
an explicit form, is a non-zero multiple of one fixed non-zero holomorphic, rapidly decreasing form
of level one, for even m. The factor has modulus given by Hecke L-values, so the twist survives only
as a number. Non-vanishing and holomorphy of the stable-range theta lift of a character are known in
the literature. Related work: J.-S. Li, Non-vanishing theorems for the cohomology of certain
arithmetic quotients, 1992; Gan–Qiu–Takeda, The regularized Siegel–Weil formula, 2014; T. Yang,
Theta liftings and Hecke L-functions, 1997.

The theta kernel of two definite unitary groups of the same even rank 2e with determinant data,
summed over the classes of one group, is a non-zero constant whose modulus, up to a fixed factor and
conductor norms, is a product of Hecke L-values at 1,…,e. This is the first step in turning the
twist into a number. It is Rallis's formula at equal rank 2e for a character, whose central value
folds by the functional equation into Hecke L-values at 1,…,e and a conductor power, with the
ramified local data computed explicitly. Related work: Yamana, L-functions and theta correspondence
for classical groups, 2014; C. Li, Geometric and arithmetic theta correspondences (§2.4–2.5), 2024;
Yang, Theta liftings and Hecke L-functions, 1997.

See `New.OneLift.ComparisonOperator.FirstFactors` and `New.OneLift.ComparisonOperator.ProductsSpan`
for related work.
-/

noncomputable section

/-!
## Pairs (ν, z) of the three exchanges and the products Γ_j of Hecke values

A pair (`New.Data.CriticalPair`) consists of a character `ν` of `U(1)(𝔸)` of weight `-c` whose tame
part `ψ` is trivial off the chosen places, and an integer `1 ≤ z ≤ t`, with `z ≤ c v ≤ 4 b` at every
infinite place `v`.
-/

namespace New.Rows

/-!
## Equal-rank theta class sums and the twisted carrier identity

The first two exchanges, for characters that are tame for a modulus 𝔪 (`New.Exchange.IsTameFor`).
Here m is positive. The two exchange lemmas also assume that m is even; the lemma on conjugating a
constant class sum does not.

Notation: θ_{a,b}[Ψ,P] is the theta kernel with characters a, b, a function Ψ on matrices mod 𝔪 and
a polynomial P. I_m is the standard definite space, `New.stdClassSum` is the class sum on it, and
`stdLevel` is the integral level. υ is the splitting character restricted to U(1).
-/

section Carrier

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Space _root_.Pi _root_.MeasureTheory.Pi
open _root_.NumberField (InfinitePlace)

variable (E : Type) [Field E] [CMType E] [WeilData E]

/-- Let `E` be a CM field and `m = 2e > 0`. There is a constant `C` such that each character `c` of
`U(1)(𝔸)` of weight 0 that is tame for `(𝔪, χ)` has a `γ` with (a) `‖γ‖ ^ 2 = C / (lValueProd (c⁻¹ υ
^ m, m) * lValueProd (c υ ^ e, e))`, and (b) `γ Σ_h carrierCoeff m c h · θ_{υ^m,c}[χ ∘ det, 1](x,
h) = φ°(x)` for all `x` in `G E (1 ⊕ᵥ -1)`, the adelic unitary group of the space `S` of signature
`(2m, m)`. The sum is the class sum on the finite adelic group `Gf` of the standard definite space
of rank `3m`, at the level `stdLevel`, and θ is the theta kernel of `S` and that space. -/
lemma exists_mul_stdClassSum_eq_carrierForm {m : ℕ} [NeZero m] (hm_even : Even m) :
    ∃ C : ℝ, ∀ {𝔪 : Modulus E} {c : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 c 0 χ → ∃ γ : ℂ,
        -- (a) the size of the constant
        ‖γ‖ ^ 2 = C / (lValueProd 𝔪.places (c⁻¹ * upsilonU1 ^ m) m *
          lValueProd 𝔪.places (c * upsilonU1 ^ (m / 2)) (m / 2)) ∧
        -- (b) the carrier as a class sum
        ∀ x : G E (1 ⊕ᵥ -1), γ * stdClassSum (stdLevel E (Fin (2 * m) ⊕ Fin m))
          (fun h : Gf E (Fin (2 * m) ⊕ Fin m) ↦ carrierCoeff m c h *
            modKernelStdSpace (signedSpace E (1 ⊕ᵥ -1)) (upsilonU1 ^ m) c 𝔪
              (fun y : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (2 * m) ⊕ Fin m) 𝔪.ResidueRing ↦ χ y.det)
              1 x h) = carrierForm E m x := by
  -- Two exchanges are chained by `mul_stdClassSum_eq_integral_mul_modKernel`. The first is
  -- `exists_mul_stdClassSum_modKernelStdSpace_eq_one` for `c⁻¹`, conjugated so that it lives on
  -- `I_m⁻`; the second is `exists_mul_stdClassSum_eq_integral_modKernel` with `W = I_m ⊕ S`,
  -- `V' = I_m⁻` and `V = I_{3m}`. The kernel on `W` then splits into the summand of `carrierCoeff`
  -- and the kernel on `S`. Below, `J` is `I_m` and `H` is `S`.
  let J : Space E (Fin m) 1 := stdSpace E (Fin m)
  let H := signedSpace E (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ)
  obtain ⟨C₁, h_full⟩ := exists_mul_stdClassSum_modKernelStdSpace_eq_one (m := m) E hm_even 0
  obtain ⟨C₂, h_match⟩ :=
    exists_mul_stdClassSum_eq_integral_modKernel (J.sum H) (.emptySum Empty _) J.neg 1
      (.trans (.emptySum ..) (.sumComm ..))
      (.sumAssoc ..) (by aesop) (d := m) (by simp +arith)
      (by grind [Fintype.card_sum, Fintype.card_fin, NeZero]) fun _ : InfinitePlace E ↦ Empty
  obtain ⟨n, hn_norm, h_conj⟩ := exists_stdClassSum_modKernelStdSpace_neg_eq_one E (m := m)
  refine ⟨C₁ * C₂, fun {𝔪 c χ} h_tame ↦ ?_⟩
  obtain ⟨γ₁, h_norm₁, h_sum₁⟩ := h_full h_tame.inv
  obtain ⟨γ₂, h_norm₂, h_sum₂⟩ := h_match (α := c * upsilonU1 ^ m) (χ := χ)
    (by simpa using h_tame.mul (hasWeight_upsilonU1_pow m))
  have h_eta_norm : ‖χ 𝔪.normNegOne‖ = 1 :=
    (χ.isOfFinOrder 𝔪.normNegOne.isUnit.isOfFinOrder).norm_eq_one
  refine ⟨γ₂ * star γ₁ * n / χ 𝔪.normNegOne ^ m, ?_, fun x ↦ ?_⟩
  · rw [inv_inv] at h_norm₁
    -- the character of the second exchange is `(c υ ^ m)⁻¹ υ ^ (2m) = c⁻¹ υ ^ m`
    rw [Fintype.card_fin, pow_add, mul_inv, mul_assoc, inv_mul_cancel_left] at h_norm₂
    -- `n` and `χ η` have norm 1, so the square norms of `γ₁` and `γ₂` multiply.
    simp [mul_pow, hn_norm, h_eta_norm, h_norm₁, h_norm₂, field]
  -- The conjugate of the first exchange: the class sum on `I_m` of kernels of `(I_m⁻, I_m)` is
  -- constant on `U(I_m⁻)`.
  have h_neg := h_conj 𝔪 c χ γ₁ (by simpa using h_sum₁)
  -- The kernel on `I_m ⊕ H` is a product of two kernels.
  have h_seesaw (b : AutChar E) (g : G E (1 : Fin m → ℤˣ)) (h : G E 1) :
      modKernel (J.sum H) (stdSpace E _) (c * b) 1 𝔪 (χ ·.toCols₂.det) 1 (.sum (g, x)) h =
        modKernel J (stdSpace E _) c 1 𝔪 1 1 g h *
          modKernel H (stdSpace E (Fin (2 * m) ⊕ Fin m)) b 1 𝔪 (χ ·.det) 1 x h := by
    simpa using modKernel_sum_left J (stdSpace E _) c 1 𝔪 H b 1 (χ ·.det) 1 1 g x h
  -- The second exchange, with the datum `Ψ' = 1`, is summed over the classes of `I_m` by `h_neg`:
  -- a multiple of a double class sum of kernels of `(W, I_{3m})` is the integral of the kernel of
  -- `(I_m⁻, H)` with datum 1.
  have h_move := mul_stdClassSum_eq_integral_mul_modKernel J.neg H (β' := 1) h_tame.1
    (P := ∏ τ, variableMinor τ Sum.inr id ^ (2 * m)) (g := x) h_neg
    (Ψ' := 1) (fun _ _ ↦ rfl) fun Φ Ψ h_partner h ↦ by
      simpa [det_apply, two_mul, ← tsub_tsub, variableMinor, stackedDetProd, matchedPoly,
        pairedDetProd] using! h_sum₂ 0 h_partner 1 (.sum ((1, h), x))
  simp_rw [mul_classSum, classSum_comm (G := Gf E (Fin m))] at h_move
  -- Split the kernel on `W`; the result is the claim times `c (det x)` on both sides.
  have h_split :
      stdClassSum (stdLevel E (Fin (2 * m) ⊕ Fin m)) (fun h ↦
        stdClassSum (stdLevel E (Fin m)) fun g ↦ γ₂ * star γ₁ * (n * (χ 𝔪.normNegOne ^ m)⁻¹ *
          (modKernelStdSpace J c 1 𝔪 1 1 (1, g) h *
            modKernelStdSpace H (upsilonU1 ^ m) 1 𝔪 (χ ·.det) 1 x h))) =
        ∫ y : G E (-1), modKernel J.neg H (c * upsilonU1 ^ m) 1 𝔪 1
          (∏ τ, variableMinor τ Sum.inr id ^ (2 * m)) y x ∂J.neg.quotMeasure := by
    simpa [h_seesaw] using h_move
  simpa [modKernel, mul_left_comm _ _⁻¹, mul_assoc, ← mul_classSum, field, carrierCoeff,
    pairTheta, pairWeil, modDatum, Modulus.liftFn_one, Modulus.isConjDisjoint_places,
    schrodingerOp_boxIndicator, carrierForm, lift, integral_const_mul] using h_split

end Carrier

/-! ## The carrier as a nonzero holomorphic rapidly decreasing form -/

section CarrierProperties

open _root_.GRHReadable.New.Exchange _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.SiegelWeil _root_.GRHReadable.Finset _root_.Finset _root_.Sum _root_.GRHReadable.New.Heisenberg.IsVacuum _root_.GRHReadable.New.Space
open _root_.NumberField (InfinitePlace RingOfIntegers)

variable {E : Type} [Field.{0} E] [CMType E] [WeilData E]

/-- Let `E` be a CM field and `m` a nonzero even natural number, and let `E` have a character `c` of
`U(1)(𝔸)` of weight 0 that is tame for some `(𝔪, χ)`: its tame part is non-trivial exactly at the
places of `𝔪 ≠ 1` and induces `χ`. The carrier `carrierForm E m` is the theta lift of the constant 1
from `U(0, m)` to `U(S)`, with `S = signedSpace E (1 ⊕ᵥ -1)` of signature `(2m, m)`. (a) For every
integer `N` of `E` the carrier lies in `rapidOfLevel S N`: it is continuous, invariant under the
rational points of `U(S)` on the left and under the principal congruence subgroup `K(N)` on the
right, and rapidly decreasing. (b) There is an order `o`, an injective integer numbering of the
basis of `S` with the positive vectors before the negative ones (`IsPosFirstOrder`), for which the
carrier is holomorphic (`IsAdelicHol`): each left translate, restricted to the real group, extends
analytically to the products `h b` with `b` invertible and `o`-triangular. -/
lemma carrierForm_mem_rapidOfLevel_and_isAdelicHol {m : ℕ} [NeZero m] (hm_even : Even m)
    {𝔪 : Modulus E} {c : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 c 0 χ) :
    -- (a)
    (∀ N : RingOfIntegers E, carrierForm E m ∈ rapidOfLevel (signedSpace E (1 ⊕ᵥ -1)) N) ∧
    -- (b)
    ∃ o : Fin (2 * m) ⊕ Fin m → ℤ, IsPosFirstOrder (1 ⊕ᵥ -1) o ∧
      IsAdelicHol o (fun _ : InfinitePlace E ↦ 0 ⊕ᵥ 3 * m) (carrierForm E m) := by
  -- By `exists_mul_stdClassSum_eq_carrierForm`, the carrier is a finite combination of theta
  -- kernels `θ h` with polynomial 1; level, rapid decay and holomorphy are read off from these
  -- kernels.
  let V : Space E (Fin (2 * m) ⊕ Fin m) (1 ⊕ᵥ -1) := signedSpace E (1 ⊕ᵥ -1)
  let θ (h : Gf E (Fin (2 * m) ⊕ Fin m)) (x : G E (1 ⊕ᵥ -1)) : ℂ :=
    modKernelStdSpace V (WeilData.upsilonU1 ^ m) c 𝔪 (fun y ↦ χ y.det) 1 x h
  obtain ⟨ι, _, coef, h, h_comb⟩ : ∃ (ι : Type) (_ : Fintype ι) (coef : ι → ℂ) (h : ι → Gf E _),
      (fun x ↦ ∑ i, coef i * θ (h i) x) = carrierForm E m := by
    obtain ⟨C, h_carrier⟩ := exists_mul_stdClassSum_eq_carrierForm (m := m) E hm_even
    obtain ⟨γ, -, h_class_sum⟩ := h_carrier h_tame
    simp only [classSum, finsum_eq_sum_of_fintype, Rat.smul_def, mul_sum, ← mul_assoc,
      ← funext_iff] at h_class_sum
    -- the class sum is now a finite sum: read off the index type, the coefficients and the points
    exact ⟨_, _, _, _, h_class_sum⟩
  -- `hψ` is the weight instance that `isAdelicHol_pairTheta` needs.
  have ⟨h𝔪, ψ, hψ, _⟩ := h_tame
  have h_mem (N : RingOfIntegers E) (g : Gf E (Fin (2 * m) ⊕ Fin m)) : θ g ∈ rapidOfLevel V N := by
    -- Level one: on `stdLevel` the factor `c (det k)⁻¹` cancels against `χ (det k)`.
    have h_level : HasLevel (θ g) (⟨stdLevel E _, isOpen_stdLevel⟩ : OpenSubgroup _) := by
      simp [θ, V, ↓Subtype.forall', modKernel_mul_stdLevel_left, h_tame.apply_det, Pi.smul_def,
        mul_comm, χ.apply_eq_zero_iff]
    -- Rapid decay: `χ (det y) ≠ 0` makes `y` invertible.
    have h_rapid : V.IsRapid (θ g) := isRapid_modKernel _ _ _ _ h𝔪
      (fun y hy ↦ ⟨y⁻¹, y.nonsing_inv_mul (χ.apply_ne_zero_iff.1 hy)⟩) _ _
    -- A theta kernel is continuous and invariant under the rational points.
    have h_aut : V.IsAutomorphic (θ g) :=
      ⟨by fun_prop [modKernel], (pairThetaKer ..).theta_rat_mul, _, h_level⟩
    exact ⟨⟨h_aut, h_rapid⟩, fun ⟨k, hk⟩ ↦ funext (h_level k hk.1)⟩
  let o : Fin (2 * m) ⊕ Fin m → ℤ := (fun i ↦ -1 - (i : ℤ)) ⊕ᵥ fun i ↦ (i : ℤ)
  have h_first : IsPosFirstOrder (1 ⊕ᵥ -1) o := by
    simp [o, IsPosFirstOrder, Injective]
    -- the positive indices get negative values, the negative ones values at least 0
    lia
  -- The polynomial 1 is a product of zeroth powers of minors, so its Fock vector is holomorphic.
  have h_vacuum : Fock.polyVector _ 1 ∈ holomorphicData (E := E) (1 ⊕ᵥ -1)
      (1 : Fin (2 * m) ⊕ Fin m → ℤˣ) o (fun _ ↦ 0 ⊕ᵥ 3 * m) (fun _ ↦ m) 0 := by
    simpa +arith using
      (prod_variableMinor_mem_holomorphicData h_first (Embedding.inl (β := Fin m)) 0 _).2
  rw [← h_comb]
  refine ⟨fun N ↦ ?_, o, h_first, fun g ↦ .sum _ fun i ↦ isAdelicHol_pairTheta h_vacuum g⟩
  have h_one_mul (i : ι) : 1 * θ (h i) ∈ rapidOfLevel V N := by simpa using h_mem N (h i)
  simpa using mul_sum_mem_rapidOfLevel (c := coef) h_one_mul

end CarrierProperties

end New.Rows

namespace New.Data

/-!
## The third exchange

The exchange identity for the spaces `W = E^{3m} ⊕ W'`, `V″` and `S`, summed over the classes of
`E^{3m}`, equates a double class sum of kernels with the function `𝖥_i = choiceFn j i`, up to a
number whose modulus depends on the twist only through Hecke values and norms. Here `V″` is the
standard definite space on `FirstFactorIndex j`. The characters are `χ' = twistedChiMPow ϑ j`,
`ν″ = firstFactorChar ϑ j` and `ν♭ υ ^ m = carrierChar j`, where `ν♭ = ν″ / χ'` does not depend on
the twist.

The datum of the left side becomes a product at a smaller level. This is stated for rows `w` modulo
`ϖ²` of which the rows of `Λ` are combinations. For the rows of `Λ` stacked above `ϖ • 1`, the
level `rowFixingLevel` is `J_Λ` and `columnDatum` is the datum `Ψ_Λ` on `W_j`.
-/

section LineIdentity

open _root_.GRHReadable.Function _root_.Function _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Rows _root_.GRHReadable.New.WeilData _root_.Sum _root_.Additive
variable {P : Parameters} {D : Data P}

open _root_.NumberField (InfinitePlace)

variable (ϑ : D.Twist) (j : D.LiftIndex)

-- Keeps definitional checks from unfolding `Finset.prod`.
seal Finset.prod in
/-- Let `D` be admissible data over the CM field `D.E`, `ϑ` a twist, `j` a lift index, `g` a point
of the adelic group `New.G D.E (D.signsW j)` of `W_j = D.spaceW j`, and `i : ChoiceIndex j` a
choice: a matrix `Λ = i.matrix` modulo `ϖ²` (`ϖ` the product of the chosen places), a class `h♭` of
the definite group `U(W♭)` and lists of rows. The left side integrates, over the unitary group of
the space `S = signedSpace` of signature `(2m, m)` modulo its rational points (`quotMeasure`), the
carrier `carrierForm`, the theta lift of 1 from `U(0, m)`, times the theta kernel `modKernel` of
`S` and `enlargedSpace j = W_j ⊕ (E^j)⁻ ⊕ E^{3m-j} ⊕ W♭` at `enlargedPoint j i g = (g, 1, 1, h♭)`.
Its characters are `υ ^ m`, with `υ = upsilonU1` the splitting character on the norm-one ideles,
and `carrierChar j`, which does not depend on `ϑ`. Its polynomial is the product of minors
`paddedMinorProd j` on the first three summands times the determinants on `W♭` formed with the rows
of `i`. Its finite datum, on matrices modulo `D.twistModulus ϑ 2 = ϖ² Q` (`Q` the product of the
places of `ϑ`), is `ψ^inv_Λ = invariantTraceChar ϑ j Λ`, the sum of the translates of the additive
character `ψ_Λ = traceChar Λ` under `GL_{3m}(𝒪/ϖ²)`. The function `choiceFn j i` is the same
integral with the datum `ψ_Λ` modulo `ϖ²`, and the left side is `#GL_{3m}(𝒪/ϖ²)` times it: the
carrier has full level, so every translate gives the same integral. -/
lemma integral_carrierForm_mul_eq_card_mul_choiceFn (i : ChoiceIndex j)
    (g : New.G D.E (D.signsW j)) :
    ∫ x : New.G D.E (1 ⊕ᵥ -1), carrierForm D.E D.m x *
      modKernel (signedSpace D.E (1 ⊕ᵥ -1)) (enlargedSpace j) (upsilonU1 ^ D.m) (carrierChar j)
        (D.twistModulus ϑ 2) (invariantTraceChar ϑ j i.matrix)
        (renameRowsCols inl id (paddedMinorProd j) * renameRowsCols inr id (pairedDetProd
          (fun (τ : InfinitePlace D.E) (r : D.FlatIndex) (c : Fin (2 * D.m)) ↦ .X ⟨τ, r, inl c⟩)
          fun (τ : InfinitePlace D.E) (k : Fin D.reducedHalfGap) ↦
            ((D.shortRows i.rowChoice).map (Φ τ)).submatrix (i.rowChoice.rows τ k) id))
        x (enlargedPoint j i g) ∂(signedSpace D.E (1 ⊕ᵥ -1)).quotMeasure =
      card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) * choiceFn j i g := by
  obtain ⟨h_rapid, h_level⟩ :=
    (carrierForm_mem_rapidOfLevel_and_isAdelicHol D.m_even
      (isTameFor_twistedChiMPow (c := 2) j ϑ)).1 1
  have h_full : HasLevel (carrierForm D.E D.m) (stdLevel D.E D.CarrierIndex) := fun k hk ↦ congrFun
    (h_level ⟨k, ((unitModulus D.E).mem_principalLevel_iff (by simp) ⟨k, hk⟩).2 (by subsingleton)⟩)
  exact integral_mul_modKernel_sum_translates _ (enlargedSpace j) (carrierChar_hasWeight j) h_rapid
    h_full (𝔪' := D.twistModulus ϑ 2) levelModulus_ideal_le (traceChar i.matrix) _ _

/-- The third exchange. There are a constant `C` and numbers `c ϑ`, one for each twist `ϑ`, with two
properties. First, `‖c ϑ‖ ^ 2` is `C` divided by `heckeValueProd j ϑ`, the product over the three
pairs `(ν, z)` of `exchangePair j` of the squared `L`-values at `1, …, z` of `(ν ϑ ^ (± 1))⁻¹`,
without the factors at the chosen places and `ϑ.Q`, and of powers of the norms of these places.
Second, for every choice `i : ChoiceIndex j` and every point `g` of the adelic unitary group of
`W_j = D.spaceW j`, the product of `c ϑ` and `thirdExchangeLeftSide ϑ j i g` is `choiceFn j i g`,
the integral of the carrier `carrierForm` against a theta kernel. -/
lemma exists_mul_thirdExchangeLeftSide_eq_choiceFn : ∃ (C : ℂ) (c : D.Twist → ℂ), ∀ ϑ : D.Twist,
    ‖c ϑ‖ ^ 2 = C / heckeValueProd j ϑ ∧
    ∀ (i : ChoiceIndex j) (g : New.G D.E (D.signsW j)),
      c ϑ * thirdExchangeLeftSide ϑ j i g = choiceFn j i g := by
  -- Apply `exists_mul_stdClassSum_eq_integral_modKernel` to `W = E^{3m} ⊕ W'`, `V″` and the space
  -- of signature `(2m, m)`, and sum it over the classes of `E^{3m}`;
  -- `exists_mul_stdClassSum_eq_carrierForm` turns the square kernel of the latter space into the
  -- carrier. The datum `ψ^inv_Λ` costs the constant `N`.
  have card_V : card (FirstFactorIndex j) = card D.CarrierIndex + 2 * D.mainPairPoint := by
    simp [↓card_rowIndex] -- `↓` counts the indices before they are unfolded
    grind [mainPairPoint]
  have h_large : 2 * card (Fin D.m) + 2 ≤ card (D.CarrierIndex ⊕ FirstFactorIndex j) := by
    grind [card_sum, card_fin]
  choose C₃ c₃ hc₃_norm h_third using
    exists_mul_stdClassSum_eq_integral_modKernel
      ((stdSpace D.E D.CarrierIndex).sum (enlargedSpace j)) (.refl _)
      (signedSpace D.E (1 ⊕ᵥ -1)) 1 (posEquiv j) (signOrder j) (signs_eq_blockSigns_signOrder j)
      card_V h_large (DetIndex j)
  choose C₁₂ c₁₂ hc₁₂_norm h_carrier using exists_mul_stdClassSum_eq_carrierForm D.E D.m_even
  have h_tame (ϑ : D.Twist) : Exchange.IsTameFor (D.twistModulus ϑ 2) (twistedChiMPow ϑ j) 0
    (twistedChiMod ϑ j) :=
    isTameFor_twistedChiMPow (c := 2) j ϑ
  have h_tame₃ (ϑ : D.Twist) := isTameFor_twistedChiMPow_mul_carrierChar ϑ j
  let N : ℕ := card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing)
  refine ⟨C₃ * (C₁₂ / N ^ 2),
    fun ϑ ↦ c₃ (h_tame₃ ϑ) * (c₁₂ (h_tame ϑ) / N), fun ϑ ↦ ⟨?_, fun i g ↦ ?_⟩⟩
  · -- the three products of Hecke values are the three factors of `heckeValueProd`
    simp [← Complex.ofReal_pow, mul_pow, div_pow, heckeValueProd, places_twistModulus,
      exchangePair,
      hc₃_norm, hc₁₂_norm, signPoint, ← division_def, div_right_comm _ (_ * _), div_mul_div_comm]
    -- what is left are the characters of the three pairs
    rw [carrierChar_inv_div_twistedChiMPow_mul_upsilonU1_pow, twistedChiMPow_inv_mul_upsilonU1_pow,
      twistedChiMPow_mul_upsilonU1_pow]
  · have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
    suffices h_mul : c₃ (h_tame₃ ϑ) * c₁₂ (h_tame ϑ) * thirdExchangeLeftSide ϑ j i g =
        N * choiceFn j i g by
      simp only [← mul_div_assoc, div_mul_eq_mul_div, h_mul, mul_div_cancel_left₀ _ hN]
    rw [← integral_carrierForm_mul_eq_card_mul_choiceFn ϑ]
    refine mul_stdClassSum_eq_integral_mul_modKernel _ (enlargedSpace j) (h_tame ϑ).1
      (h_carrier (h_tame ϑ))
      (invariantTraceChar_mul ϑ j i.matrix) (K := thirdExchangeKernel ϑ j i g) fun Φ Ψ hΦΨ h' ↦ ?_
    rw [← matchedPoly_constantRows, eq_div_of_mul_eq'' (firstFactorChar_mul_upsilonU1_pow ϑ j)]
    exact h_third (h_tame₃ ϑ) (constantRows j i.rowChoice (D.shortRows i.rowChoice)) hΦΨ _ _

end LineIdentity

/-!
## Level and holomorphy of 𝖥_i

Conventions: `New.Data.spaceW j` is the space W_j, `New.Data.orderW j` its order with positive
vectors first, `New.Data.conjHolomorphicWeight j` the weight of the parameter −`New.Data.paramW`,
and `New.Data.kernelWeight j` the weight of the complementary theta kernel.
-/

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.Unfolding.SeriesPeriod
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The Poincaré map as a Poincaré series of the Bessel function

There are a real point `g₀` and a linear form `t` for which the form `D.poincareAt g₀ t φ`, which
represents the Bessel period of `φ`, is the Poincaré series of the Bessel function; the map
`D.poincare` is defined by such a choice. Pair the series with a form `y` of the conjugate type.
Unfolding gives a sum over the classes `c` of integrals over `U_c \ G(F_∞)`. Insert the integral
formula of the Bessel function, an integral over `R(F_∞)`, and move the quotient by `U_c` to that
variable; the conjugate kernel reproduces `y`, and the sum
`∑_c ∫_{U_c \ R(F_∞)} 𝒲 (s, h_c) y (s g₀, h_c) ds` remains. The period is a multiple of the same
sum, because `[R] / J'` is the disjoint union of the `U_c \ R(F_∞)`.

Notions from other files:
* `S.Fits V l kw Y η`: the space `V` with the grading `Y` and the central element `η` fits the
  filling data `S`; it identifies the adelic group of `V` with that of `S`.
* `h.poincareSeries φ`: the series `g ↦ ∑_a φ_a ∑_{γ ∈ G(F)} h.cutBessel a (γ g)`, where `a` runs
  over the pairs `(c, i)` of a class and a coordinate, and `h.cutBessel (c, i)` is `β_c` times the
  `i`-th coordinate of the Bessel function on `G(F_∞) × h_c J` and zero elsewhere.
* `Y.besselGroup`, `Y.unipotent`, `Y.inclX`: the group `R(𝔸)`, its unipotent radical and the
  inclusion of `H(𝔸)`, the unitary group of the form on the part `𝔰.κ` of the basis;
  `Y.ratBessel` is `R(F)`, `Y.besselReal` is `R(F_∞)`, `Y.besselFin` is `R(𝔸_fin)`, and
  `Y.besselMeasure` computes integrals over `[R] = R(F) \ R(𝔸)`.
* `J = S.stdPrincipalLevel` is the principal level, and `J' = R(𝔸_fin) ∩ J`.
* `h_c = h.classPoint c`, `U_c = S.classUnipotent c`, `β_c = S.classCutoff c`: the image in
  `R(𝔸_fin)` of `c.out * η⁻¹`, with `c.out` the representative of the class `c`; the group of
  rational unipotents `u` with `h_c⁻¹ u h_c ∈ J`; and a weight at the infinite places whose
  translates under `U_c` add up to one. An integral over a quotient by `U_c` is written as an
  integral against `β_c`.
* `h.besselChar`: the character of `R(𝔸)` given by the entries at the simple roots. The hypothesis
  `hj_genericConst` is `ȷ Y.genericConst = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`, `M = S.M`,
  `ϖ = S.deltaE` and `Y.genericConst` the constant of `ψ_U = Y.unipotentChar`; it makes
  `h.besselChar` equal to `ψ_U` on `U(𝔸)`.
* `Y.sourceFn t φ`: the function `𝒲 (u a) = ψ_U (u) t (ǎ_∞⁻¹ φ (a_fin))` on `R(𝔸)`, where `ǎ_∞`
  is the action `conjWeylRep` of the real component `a_∞` of `a`.

## Relation to the literature

Unfolding a Poincaré series against an automorphic form is standard.
-/

noncomputable section

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The Poincaré map at the chosen point `besselPoint` and linear form `besselForm`: it sends a
source form to the form on `Y₀` that represents its Bessel period, which for this choice is the
Poincaré series of the Bessel function. -/
def poincare : D.SourceForm →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
  D.poincareAt D.besselPoint D.besselForm

end New.Data

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Spanning.SecondMoment.SpanningTheorem
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.gridChar_hasWeight _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroNatM_1 _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Rows.instFiniteComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.New.Filling end GRHReadable.New.Filling
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The dimension of the target and one good translate of the Poincaré map

For admissible data `D`, the finite group `Ḡ = D.chosenGL` acts on the forms on `Y₀`, and `e₀`
projects them onto the target `D.targetForms`, the good forms, of dimension `D.targetDim`. The
source `D.SourceForm` is the space of the forms that the Poincaré map `P = D.poincare` sends to
forms on `Y₀`. This file supplies the hypotheses of the lemma on one translate,
`New.isSpread_of_second_moment`, for `P` and draws its conclusion. The spanning theorem itself,
`New.Data.enough_forms`, is deduced in `New.Reduction.ShortAndEnough`.

## Main definitions and results

* `New.Data.targetDim_le_card_mul_besselDegree_mul_mass`: the target has dimension at most
  `#Ḡ · deg · mass_r`. It is counted on the definite space `D.spaceW D.m`, where the level is free.
* `New.Data.hasAmplitudeBlocks_scaledPoincare`: the blocks of `P* s P`, once `P` is scaled
  (`New.Data.scaledPoincare`).
* `New.Data.bad_types_rare`: `e₀` is a product of two central idempotents, one for each level prime,
  and their complements have a small coefficient at `1`.
* `New.Data.isNearIsometry_e₀_comp_scaledPoincare`,
  `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`: the two hypotheses of the lemma on one
  translate.
* `New.Data.isSpread_goodPoincare`: for every space of target forms, with share `α` of the
  dimension, some translate `s e₀ P` has a preimage of dimension at most about `(1 + α) / 2` times
  the dimension of the source.

Notions from other files:
* `New.Data.filling`: the data `New.Filling` attached to `D`: the level `N`, the two level primes
  with their chosen places, and Bessel systems chosen from `New.Data.exists_besselSystem`.
* `New.Filling.besselDegree`: the product `deg` of the formal degrees at the infinite places.
* `New.mass`: the mass `mass_r` of the genus of the standard lattice of rank `r`.
* `New.Data.paramW`: twice the parameter `New.Data.targetParameter`, indexed by the basis of `Y₀`.
* `New.Data.RowIndex`: the index set of the basis of `Y₀`.

## Relation to the literature

For every space `F` of target forms, with share `α` of the dimension, some translate `s e₀ P` has
rank modulo `F` at least nearly `(1 - α) / 2` times the dimension of the source. Spanning by
Poincaré series and the link between least second moment and tight frames are known in the
literature. Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen,
1932; Benedetto–Fickus, Finite normalized tight frames, 2003; Muić, Spectral decomposition of
compactly supported Poincaré series and existence of cusp forms, 2010.
-/

namespace New.Data

variable {P : Parameters} (D : Data P)

/-! ## The dimension of the target -/

/-! ## One translate of the Poincaré map -/

section Spreading

open _root_.Module _root_.Submodule _root_.GRHReadable.New.Filling _root_.Fintype

/-- The map `#Ḡ · e₀ s P` from all source forms to the target forms. Here `Ḡ = D.chosenGL`, the map
`P = D.poincare` is the unscaled Poincaré map and `e₀ = D.e₀` projects onto the good forms. As `e₀`
is central, it is the translate by `s` of `#Ḡ · e₀ P`. -/
noncomputable def goodPoincare (s : D.chosenGL) : D.SourceForm →ₗ[ℂ] D.targetForms :=
  D.goodProjTranslate s ∘ₗ D.poincare

/-- The Poincaré map times `D.poincareScale`, in the coordinates `D.sourceFormCoords` of the source
forms, whose standard inner product serves as the inner product of the source. -/
noncomputable def scaledPoincare :
    EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ]
      D.principalForms (D.spaceY 0) :=
  (D.poincareScale : ℂ) • D.poincare ∘ₗ D.sourceFormCoords.symm.toLinearMap

end Spreading

end New.Data
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.GluingMaps
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Patching.BaseLevel.instFiniteDimensionalComplexSubtypeForallGfForallWeylIndexInfinitePlaceFstForallForallNatForallIntMemSubmoduleFormsFormsOfLevel _root_.GRHReadable.New.Patching.BaseLevel.instFintypeElemIsotypicEigensystem _root_.GRHReadable.New.Seesaw.instFintypeAwayLatticeQuotient _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFiniteComplexSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.DescentPair end GRHReadable.New.DescentPair
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The first factors and the gluing maps

The first factors `φ″_{ϑ,i}` on `V″` are integral away from `Q` and small for `ϑ = 1`, and their
theta series satisfy `c′_ϑ Ξ_{ϑ,i} = c″ 𝖥_i` with functions `𝖥_i` that do not depend on the twist.
Gluing them to forms on `V°` gives the map `glue_ϑ` to forms on `V_j`. Its adjoint, the period,
satisfies `c′_ϑ glue_ϑ* Θ_{j,ϑ} = Θ°`, where `Θ°` does not depend on the twist and is injective,
because products span. The map `glue_ϑ` keeps integrality away from `Q`, is short for `ϑ = 1`, and
takes the image of `Θ°` to forms orthogonal to the false lifts. The comparison operator, an integer
multiple of `glue_ϑ glue_ϑ*`, is built from it in `New.OneLift.LiftVolumeHeight`.

In the code `φ″` is `firstFactor`, `Ξ` is `firstFactorPairing`, `𝖥` is `choiceFn`, `glue_ϑ` is
`glue j ϑ` and `Θ°` is `periodLift`. The integer `M` is `D.M`, its factor `ϖ` is `D.piM`, and `Q` is
the set of places of the twist `ϑ`.

Notions from other files:
* `descentPair ϑ j`: the spaces `W_j` and `V_j` with the characters and levels for the twist `ϑ`;
  `untwistedDescentPair j` is its untwisted form. The diagram of the values of the forms on `V″` is
  `μ⁺` (`colsPlus`), that on `V°` is `μ⁻` (`colsMinus`).
* `ChoiceIndex j`: the choices `i`, each a matrix `Λ` with a class `h♭` and constant rows.
* `FirstFactorIndex j` indexes the basis of `V″`, `D.SecondFactorIndex` that of `V°`, and
  `D.SecondFactorClasses` is the set of classes of `U(V°)` at the level `J (ϖ²)`.
* `goodLift ϑ j`: the theta lift `Θ_{j,ϑ}` from good forms on `W_j` to forms on `V_j`.
* `normalizedDescent`: the descent, which sends a form on `V_j` to a function on `U(W_j)` by pairing
  it with the theta kernel over the classes of `U(V_j)`.
* `weylGauge`, `weylNormSq`: the gauge at a place over `l` and the squared norm of a vector in a
  representation given by a diagram.

## Relation to the literature

Integral forms pairing with a lift to an explicit L-value (pullback, seesaw) are known in the
literature in low rank.

Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; Y.-S. Lee,
Hida family of theta lift from U(1) to definite U(2), 2024; Prasanna, Integrality of a ratio of
Petersson norms and level-lowering congruences, 2006.
-/

noncomputable section

namespace New.Rows

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ComplexConjugate _root_.GRHReadable.New.Data _root_.GRHReadable.New.WeilData _root_.Submodule _root_.Function.Embedding _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

open _root_.LinearMap _root_.Fintype _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.New.DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

/-! ### Tuples of forms on `V°`, the splitting and the lattices -/

variable (ϑ : D.Twist)

/-! ### The first factors -/

/-- The theta series `firstFactorPairing j ϑ i` on `U(W_j)` depends on the twist `ϑ` only through a
scalar: there are numbers `c ϑ` such that `c ϑ` times the series is `firstFactorScale j` times the
function `choiceFn j i`, neither of which involves `ϑ`, for all choices `i`. Moreover `|c ϑ|²` is a
constant `C`, possibly `0`, divided by `heckeValueProd j ϑ`, a product of three Hecke L-value
factors twisted by `ϑ`. -/
lemma exists_mul_firstFactorPairing_eq : ∃ (C : ℂ) (c : D.Twist → ℂ), ∀ ϑ : D.Twist,
    ‖c ϑ‖ ^ 2 = C / heckeValueProd j ϑ ∧
    ∀ (i : ChoiceIndex j) (g : G D.E (D.signsW j)),
      c ϑ * firstFactorPairing j ϑ i g = firstFactorScale j * choiceFn j i g := by
  obtain ⟨C, c, h_third⟩ := exists_mul_thirdExchangeLeftSide_eq_choiceFn j
  refine ⟨C, c, fun ϑ : D.Twist ↦ ?_⟩
  obtain ⟨h_norm, h_eq⟩ := h_third ϑ
  refine ⟨h_norm, fun i g ↦ ?_⟩
  calc c ϑ * firstFactorPairing j ϑ i g = firstFactorScale j *
         (c ϑ * thirdExchangeLeftSide ϑ j i g) := by
        rw [firstFactorPairing_eq_mul_thirdExchangeLeftSide, mul_left_comm]
    _ = firstFactorScale j * choiceFn j i g := by rw [h_eq]

/-- The number `c′_ϑ` with `c′_ϑ Ξ_{ϑ,i} = c″ 𝖥_i` for all `i`. -/
def twistFactor : D.Twist → ℂ := (exists_mul_firstFactorPairing_eq j).choose_spec.choose

/-! ### The gluing map and the slices of lifts -/

/-! ### Integrality and size of the gluing map -/

/-! ### Periods of false lifts -/

/-! ### The map `Θ°`, the seesaw identity and the false lifts -/

/-- The map `Θ°` from the good forms on `W_j` to tuples of forms on `V°` whose copy `i` is
`c°_i ∫ y (g) 𝖥_i (g) θ° (g, ·) dg` (`inner_periodLift`). It is defined as `c′_1 glue_1* Θ_{j,1}`,
the left side of the seesaw identity at the trivial twist. -/
def periodLift : D.goodForms (D.spaceW j) →ₗ[ℂ] FormTuples j :=
  twistFactor j 1 • (glue j 1).adjoint ∘ₗ D.goodLift (1 : D.Twist) j

/-! ### Injectivity of `Θ°` -/

end New.Rows

end
end GRHReadable
end


