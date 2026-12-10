-- Prove2me | Definitions.hex_40.hex_b0.Def_GRHReadableT183
-- name    : GRHReadableT183
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-10T01:00:59.664474+00:00
-- url     : https://prove2.me/theorems/40b01571-bc66-531b-aac5-a6e5a6641de5
-- title:
--   Definitions bundle GRHReadableT183 of the split of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   A definitions bundle of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The declarations and their proofs are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 38 declarations of that development: 1 definition and 37 theorems. The definitions and types are `GRHReadable.New.Seesaw.neighbourTranslation`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.SiegelWeil.Tower.FunctionalEquation`, `New.Determinant.Exchange.ConeImage`, `New.Determinant.Exchange.ExplicitMatching`, `New.Determinant.Exchange.LargeTriple`, `New.Determinant.Exchange.RealVectors`, `New.Determinant.Exchange.TheoremForPartners`, `New.Determinant.Exchange.VanishingDescends`, `New.OneLift.ComparisonOperator.ThreeExchanges`, `New.UpperBound.Seesaw.EdgePairEvaluation`, `New.UpperBound.Seesaw.NeighbourLattice`, `New.UpperBound.Seesaw.NeighbourVacuum`.
--
--   **Imports.** It imports the bundles `GRHReadableT168`, `GRHReadableT170`, `GRHReadableT172`, `GRHReadableT173`, `GRHReadableT174` and `GRHReadableT175` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHReadableT187`, `GRHReadableT188`, `GRHReadableT205`, `GRHReadableT206`, `GRHReadableT207` and `GRHReadableT223`; the proofs of `GRHReadable_New_BesselSystem_exists_isCompact_enorm_integral_piKernel_le` and `GRHReadable.New.Exchange.one_square_identity_of_isEdgeFamily`.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0; definitions carved from that development

import Mathlib
import Definitions.hex_8a.hex_99.Def_GRHReadableT168
import Definitions.hex_91.hex_dd.Def_GRHReadableT170
import Definitions.hex_30.hex_87.Def_GRHReadableT172
import Definitions.hex_51.hex_ca.Def_GRHReadableT173
import Definitions.hex_cf.hex_63.Def_GRHReadableT174
import Definitions.hex_b8.hex_29.Def_GRHReadableT175

section
-- module Solutions.GRHReadable.Lib.SiegelWeil.Tower.FunctionalEquation
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The functional equation of the `L`-function of a tamely ramified character

Tate's argument for the base change of a character of `[U(1)]` of positive weight `μ` that is tamely
ramified at split places. The zeta integral `𝒵` of `exists_zetaIntegral`, whose values `𝒵(x)` and
`𝒵(1 - x)` are for `x ≥ 1` the same expression in `x` up to a constant factor, is evaluated at the
test function `∏ conj (a w) ^ (2 μ w) exp (-|a w|²)` (see `Lib.SiegelWeil.Tower.TestVector`). It
continues `L` to real `x > -min μ` and compares the absolute values at `z` and `1 - z` for
`1 ≤ z < min μ + 1`. As `L` has no zero at real `x ≥ 1`, the extension has no zero at the integers
`j > -min μ` (`exists_analytic_extension_ne_zero`). The file also computes the theta kernels of
pairs in which one space is `0`.

Notions from other files:
* `Space E n s`: a hermitian space over the field `E` with basis indexed by `n` and signs `s`;
  `stdSpace E Empty` is the space `0`, `W.θ` the theta functional and `W.vacElem` the vacuum.
* `pairTheta W V α β f`: the theta kernel of `(W, V)` twisted by the characters `α` and `β`;
  `localDatum W V v Φ 𝔠.readsAt` is the datum with archimedean part `v`, the function `Φ` at the
  ramified places of `𝔠` and the vacuum elsewhere; `thetaLarge W V 𝔠 v Φ` integrates the kernel at
  this datum over `[U(V)]`.
* `SplitTameChar E μ`: a character `ν` of `[U(1)]` of positive weight `μ`, tamely ramified exactly
  at a non-empty set `S` of split places; `ν.L S` is its `L`-function without `S ∪ S̄`.

## Relation to the literature

Known result: analytic continuation and functional equation of Hecke `L`-functions. Only real
arguments `x > -min μ` and absolute values are treated. Source: J. Tate, Fourier analysis in number
fields and Hecke's zeta-functions (thesis, 1950), §2.5 and Main Theorem 4.4.1.
-/

noncomputable section

namespace New.Exchange

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Space _root_.GRHReadable.Set _root_.Set

open _root_.NumberField (InfinitePlace)

variable {E : Type} [Field E] [CMType E]

variable [WeilData E]

/-- For each weight `m` there are positive reals `a`, `a'` with the following property for every
split tame character `𝔠 = (ν, S)` of weight `m` (weight positive everywhere, tame part nontrivial
exactly on a nonempty finite set `S` of places disjoint from its conjugate). There exist `κ ≠ 0`,
`ε` with `‖ε‖ = a`, `ε'` with `‖ε'‖ = a'`, and a function `𝒵` analytic on all of ℝ (in the proof,
the zeta integral of the test function) such that for `x ≥ 1` both `𝒵(x)/ε` and `𝒵(1 - x)/ε'` equal
`|α₀| ^ x ∏_{w ∈ S} q_w ^ (x - 1/2) L^S(x, ν) · gammaIntegral E m x · κ`. Here `α₀ = scaleIdele E`
is the idele of the Weil data that fixes the measures, `q_w` is the order of the residue field at
`w`, and `gammaIntegral E m x` is the archimedean zeta integral; classically, though not proved or
used here, it is a constant times `∏_w Γ(x + m w)`. -/
lemma exists_analyticOnNhd_eq_L_mul_gammaIntegral (m : InfinitePlace E → ℕ) :
    ∃ a a' : ℝ, 0 < a ∧ 0 < a' ∧
      ∀ 𝔠 : SplitTameChar E fun w : InfinitePlace E ↦ m w,
      ∃ (κ ε ε' : ℂ) (𝒵 : ℝ → ℂ), κ ≠ 0 ∧ ‖ε‖ = a ∧ ‖ε'‖ = a' ∧
        AnalyticOnNhd ℝ 𝒵 univ ∧
        ∀ x ≥ (1 : ℝ),
          𝒵 x = ε *
            (ideleAbs (WeilData.scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces,
              (w.val.q : ℝ) ^ (x - 1 / 2) : ℝ) *
              𝔠.character.L 𝔠.ramifiedPlaces x * (gammaIntegral E m x * κ) ∧
          𝒵 (1 - x) = ε' *
            (ideleAbs (WeilData.scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces,
              (w.val.q : ℝ) ^ (x - 1 / 2) : ℝ) *
              𝔠.character.L 𝔠.ramifiedPlaces x * (gammaIntegral E m x * κ) := by
  -- Remove a plane from both spaces of the pair `(H, H)`, where `H` is the hyperbolic plane; what
  -- remains is the space `Z = 0`, and the cone integral of the test vector is the vacuum
  -- `vacVector` of the archimedean Fock space times `gammaIntegral E m x` times a volume.
  let Z : Space E Empty 1 := stdSpace E Empty
  let A : (hyperbolicSum Unit Z).Splitting Z Unit := removePlanes Unit Z
  let s : (Unit ⊕ Unit) ⊕ Empty → ℤˣ := Sum.elim (hyperbolicSigns Unit) 1
  have h_signs : Function.Bijective s := by decide
  obtain ⟨a, ha, h_zeta⟩ := exists_zetaIntegral A A (Equiv.emptySum Empty _)
    (Equiv.emptySum Empty Empty) (by simp) fun w : InfinitePlace E ↦ m w
  -- The side `true` of Poisson's formula gives `𝒵(x)`, the side `false` gives `𝒵(1 - x)`.
  refine ⟨a true, a false, ha true, ha false, fun 𝔠 ↦ ?_⟩
  obtain ⟨ε, hε, h_continuation⟩ := h_zeta 𝔠
  -- Take the test vector, the empty matrix, the idele `1` and the identity of the group.
  obtain ⟨𝒵, h_analytic, -, h_value⟩ :=
    h_continuation (tateVector s m) (isSchwartzVector_tateVector s m) 0 nofun 1 1 (.inl rfl)

  let Φ : Matrix Empty Empty (LocProd 𝔠.ramifiedPlaces) → ℂ := stdColDatum 𝔠.semilocalChar 1
  -- There is only one empty matrix.
  have h_datum : stdRowDatum (Equiv.emptySum Empty Empty) 𝔠.semilocalChar 0 = Φ :=
    funext fun _ ↦ congrArg Φ (Subsingleton.elim _ _)
  have h_zero : Φ 0 = 1 := (congrArg Φ (Subsingleton.elim 0 1)).trans (stdColDatum_one_one 𝔠)
  have h_theta : thetaLarge Z Z 𝔠 vacVector Φ 1 ≠ 0 := by
    rw [thetaLarge_stdSpace_empty_vacVector_one, h_zero, mul_one]
    have : SecondCountableTopology (G E (1 : Empty → ℤˣ)) := inferInstance
    exact Complex.ofReal_ne_zero.2 measureReal_univ_ne_zero
  have : R1Space (maxCompact E s) := inferInstance
  let κ : ℂ := (haar : Measure (maxCompact E s)).real univ * thetaLarge Z Z 𝔠 vacVector Φ 1
  have h_cone (β : Bool) (x : ℝ) :
      thetaLarge Z Z 𝔠 (∫ p : maxCompact E s × (InfinitePlace E → ℂ)ˣ,
        coneIntegrand A A (fun w ↦ m w) β x (tateVector s m) p ∂haar.prod haar) Φ 1 =
        gammaIntegral E m x * κ := by
    rw [integral_coneIntegrand_tateVector A h_signs, thetaLarge_smul, Complex.ofReal_mul, mul_assoc]
  have h_side (β : Bool) {x : ℝ} (hx : 1 ≤ x) : 𝒵 (cond β x (1 - x)) = ε β *
      (ideleAbs (WeilData.scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ^ (x - 1 / 2) :
        ℝ) *
        𝔠.character.L 𝔠.ramifiedPlaces x * (gammaIntegral E m x * κ) := by
    rw [h_value β x hx, h_datum, h_cone]
  exact ⟨κ, ε true, ε false, 𝒵,
    mul_ne_zero (Complex.ofReal_ne_zero.2 measureReal_univ_ne_zero) h_theta, hε true, hε false,
    h_analytic, fun x hx ↦ ⟨h_side true hx, h_side false hx⟩⟩

/-- Functional equation in absolute values, on a real interval (a special case of the main theorem
of Tate's thesis). Let `k ≤ μ w` for every infinite place `w`. For a split tame character
`𝔠 = (ν, S)` of weight `μ` the function `L^S(x, ν)` of `x ≥ 1` extends to an analytic function `Λ`
of real `x > -k`, and `L♯(1 - z) = C z * L♯(z)` for real `1 ≤ z < k + 1`. Here
`L♯(z) = ‖L^S(z, ν)‖ ∏_{w ∈ S} q_w ^ (z - 1/2)` is `lSharp 𝔠 z`, `L♯(1 - z)` is formed with `Λ`,
and `C z > 0` does not depend on the character. -/
theorem exists_analytic_extension_functional_equation {μ : InfinitePlace E → ℤ} {k : ℕ}
    (hk : ∀ w : InfinitePlace E, k ≤ μ w) :
    ∃ C : ℝ → ℝ, (∀ z ∈ Ico (1 : ℝ) (k + 1), 0 < C z) ∧
      ∀ 𝔠 : SplitTameChar E μ, ∃ Λ : ℝ → ℂ,
        AnalyticOnNhd ℝ Λ (Ioi (-(k : ℝ))) ∧
        (∀ x ≥ (1 : ℝ), Λ x = 𝔠.character.L 𝔠.ramifiedPlaces x) ∧
        ∀ z ∈ Ico (1 : ℝ) (k + 1),
          ‖Λ (1 - z)‖ * ∏ w : 𝔠.ramifiedPlaces,
            (w.val.q : ℝ) ^ (1 - z - 1 / 2) = C z * lSharp 𝔠 z := by
  obtain ⟨m, rfl⟩ : ∃ m : InfinitePlace E → ℕ, μ = fun w : InfinitePlace E ↦ (m w : ℤ) :=
    ⟨fun w ↦ (μ w).toNat, funext fun w ↦
      (Int.toNat_of_nonneg ((Nat.cast_nonneg k).trans (hk w))).symm⟩
  replace hk (w : InfinitePlace E) : k ≤ m w := Nat.cast_le.1 (hk w)
  -- `a` and `a'` are the absolute values of the factors in the formulas for `𝒵(x)`, `𝒵(1 - x)`.
  obtain ⟨a, a', ha, ha', h_zeta⟩ := exists_analyticOnNhd_eq_L_mul_gammaIntegral m
  let α : ℝ := ideleAbs (WeilData.scaleIdele E)
  have hα (x : ℝ) : 0 < α ^ x := rpow_pos_of_pos ideleAbs_pos x
  have h_left {z : ℝ} (hz : z ∈ Ico (1 : ℝ) (k + 1)) : -(k : ℝ) < 1 - z := by linarith [hz.2]
  have h_right {x : ℝ} (hx : 1 ≤ x) : -(k : ℝ) < x := by linarith [Nat.cast_nonneg (α := ℝ) k]
  let C (z : ℝ) : ℝ := a' * α ^ z * gammaIntegral E m z /
    (a * α ^ (1 - z) * gammaIntegral E m (1 - z))
  have h_pos {c x : ℝ} (hc : 0 < c) (hx : -(k : ℝ) < x) : 0 < c * α ^ x * gammaIntegral E m x :=
    mul_pos (mul_pos hc (hα x)) (gammaIntegral_pos hk hx)
  refine ⟨C, fun z hz ↦ div_pos (h_pos ha' (h_right hz.1)) (h_pos ha (h_left hz)), fun 𝔠 ↦ ?_⟩
  obtain ⟨κ, ε, ε', 𝒵, hκ, hε, hε', h_analytic, h_value⟩ := h_zeta 𝔠
  let Q (x : ℝ) : ℝ := ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ^ (x - 1 / 2)
  have hQ (x : ℝ) : 0 < Q x := prod_pos fun w _ ↦ rpow_pos_of_pos (by simp [FinPlace.q_bounds]) _
  -- Divide `𝒵` by the product `F` of its factors other than `L`, which is analytic without zeros.
  let F (x : ℝ) : ℂ := ε * (α ^ x * Q x : ℝ) * (gammaIntegral E m x * κ)
  have hF_norm {x : ℝ} (hx : -(k : ℝ) < x) :
      ‖F x‖ = a * (α ^ x * Q x) * (gammaIntegral E m x * ‖κ‖) := by
    simp [F, hε, abs_of_pos, hα, hQ, gammaIntegral_pos hk hx]
  have hF_ne {x : ℝ} (hx : -(k : ℝ) < x) : F x ≠ 0 := by
    simp [F, (hα x).ne', (hQ x).ne', (gammaIntegral_pos hk hx).ne',
      hκ, norm_ne_zero_iff.1 (hε.trans_ne ha.ne')]
  have hF_analytic : AnalyticOnNhd ℝ F (Ioi (-(k : ℝ))) :=
    fun x hx ↦ (analyticAt_const.mul (analyticAt_ideleAbs_rpow_mul_prod_rpow 𝔠 x)).mul
      ((analyticOnNhd_gammaIntegral hk x hx).mul analyticAt_const)
  refine ⟨fun x ↦ 𝒵 x / F x, (h_analytic.mono (subset_univ _)).div hF_analytic fun x ↦ hF_ne,
    fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · change 𝒵 x / F x = 𝔠.character.L 𝔠.ramifiedPlaces x
    rw [div_eq_iff (hF_ne (h_right hx)), (h_value x hx).1]
    ring
  · have h_dual : ‖𝒵 (1 - z)‖ =
        a' * (α ^ z * Q z) * ‖𝔠.character.L 𝔠.ramifiedPlaces z‖ * (gammaIntegral E m z * ‖κ‖) := by
      have h_eq : 𝒵 (1 - z) = ε' * (α ^ z * Q z : ℝ) * 𝔠.character.L 𝔠.ramifiedPlaces z *
          (gammaIntegral E m z * κ) := (h_value z hz.1).2
      simp [h_eq, hε', abs_of_pos, hα, hQ, gammaIntegral_pos hk (h_right hz.1)]
    -- Both products over the ramified places are values of `Q`.
    change ‖𝒵 (1 - z) / F (1 - z)‖ * Q (1 - z) = C z * (‖𝔠.character.L 𝔠.ramifiedPlaces z‖ * Q z)
    simp only [norm_div, h_dual, hF_norm (h_left hz), C]
    field_simp [(hQ _).ne']

/-- Let `k ≤ μ w` for every infinite place `w`, and let `𝔠 = (ν, S)` be a split tame character of
weight `μ`. The `L`-function `L^S(x, ν)` of `x ≥ 1`, written `𝔠.character.L 𝔠.ramifiedPlaces x`,
extends to an analytic function `Λ` of real `x > -k` that has no zero at the integers `j > -k`. -/
theorem exists_analytic_extension_ne_zero {μ : InfinitePlace E → ℤ} {k : ℕ}
    (hk : ∀ w : InfinitePlace E, k ≤ μ w) (𝔠 : SplitTameChar E μ) :
    ∃ Λ : ℝ → ℂ, AnalyticOnNhd ℝ Λ (Ioi (-(k : ℝ))) ∧
      (∀ x ≥ (1 : ℝ), Λ x = 𝔠.character.L 𝔠.ramifiedPlaces x) ∧
      ∀ j : ℤ, -(k : ℤ) < j → Λ j ≠ 0 := by
  obtain ⟨C, hC, h_extension⟩ := exists_analytic_extension_functional_equation hk
  obtain ⟨Λ, h_analytic, h_eq, h_equation⟩ := h_extension 𝔠
  refine ⟨Λ, h_analytic, h_eq, fun j hj h_zero ↦ ?_⟩
  obtain h_pos | h_nonpos := lt_or_ge 0 j
  · have h_one : (1 : ℝ) ≤ j := by exact_mod_cast h_pos
    exact 𝔠.L_ne_zero h_one ((h_eq j h_one).symm.trans h_zero)
  · -- The functional equation carries `j ≤ 0` to `1 - j ≥ 1`.
    have h_mem : (1 - j : ℝ) ∈ Ico (1 : ℝ) (k + 1) :=
      ⟨by simpa using h_nonpos, by
        linarith [show -(k : ℝ) < j by exact_mod_cast hj]⟩
    have h_value : C (1 - j) * lSharp 𝔠 (1 - j) = 0 := by simp [← h_equation _ h_mem, h_zero]
    exact (mul_pos (hC _ h_mem) (lSharp_pos 𝔠 h_mem.1)).ne' h_value

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.ConeImage
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isClosed_unipotentRadical _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.HeckeChar.norm_atUniformizer _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.SiegelWeil.qPochhammer _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.coe_conjForm _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.norm_fromBlocks_zero_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The image of the cone integral

Let `W' = W ⊕ H` and `V' = V ⊕ H`, with adapted splittings and isotropic lines `A` and `B` in the
hyperbolic planes, and let the rank of `W` be even. For `0 < z`, every Schwartz vector `v` for
`(W, V)` has a Schwartz vector `v'` for `(W', V')` such that the cone integral of `v'` and `v` have
the same theta integrals on standard data (`exists_thetaLarge_cone_eq`). Up to a positive factor
that is analytic in `z`, one `v'` serves for all `z > 0` (`exists_thetaLarge_cone_eq_mul`). The
slices of this `v'` along `A` (its values in the mixed model attached to `A`, as a function of a
vector of `V'` at the infinite places) are `β x • k x v^B`, where `v` is the zero term of `v^B`
along `Hom(W, B)`, `β` is a bump function near the vector `x_B` that spans `B`, and the smooth
family `k x` carries `x_B` to `x` for isotropic `x` in the support of `β`.

In the code `A` and `X` are the splittings of `W'` and `V'` that define the two lines, the adelic
vector `x_B` that spans `B` is `X.kAdelic`, and `lineVector X w` is its component at the infinite
place `w`. The word real refers to the components at the infinite places of `E`.

* `PairFock E s t` is the Fock space of the pair with signs `s` and `t`; a vector is Schwartz
  (`IsSchwartzVector`) if all its weighted norms are finite.
* `realPairWeil γ γ'` is the Weil representation of the real points `GInf` of the two unitary groups
  on this space, with `(x, y)` twisted by `det y ^ γ * det x ^ (-γ')`.
* A splitting is adapted (`IsBaseAdapted`) if its adelic frames are orthonormal at the infinite
  places and integral at the finite places.
* `cone A X μ z v'` is the integral of `coneIntegrand A X μ true z v'` over the pairs `(κ, a)` of a
  point of the maximal compact subgroup `maxCompact E t'` of `U(V')` and a family of non-zero
  complex numbers indexed by the infinite places.
* `thetaLarge W V 𝔠 v Φ` is the theta integral over `[U(V)]` of the datum with real part `v` and
  component `Φ` at the ramified places of `𝔠`, as a function on `U(W)`.
* A `SplitTameChar E μ` is a tamely ramified character of weight `μ`, all `μ w > 0`, of the norm-one
  adeles, with a non-empty set of ramified places that contains no conjugate of one of its places;
  so the ramified places are split over the totally real subfield.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work.
-/

noncomputable section

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Fintype _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.WeilData _root_.ContDiff _root_.Matrix.Norms.Elementwise
variable {E : Type} [Field E] [CMType E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)

variable [WeilData E]

/-- Let `A` and `X` be adapted splittings `W' = W ⊕ H` and `V' = V ⊕ H` with `H` a hyperbolic plane,
let the rank of `W` be even, and let `σ` identify `b ⊕ r` with the index set of `W`. There is a
positive analytic function `B` on the real line such that each Schwartz vector `v` for `(W, V)` has
a Schwartz vector `v'` for `(W', V')` with this property: for all `z > 0`, the theta integrals over
`[U(V)]` of `cone A X μ z v'` are `B z` times those of `v`. This holds at every adelic point `g` of
`U(W)`, for every character `𝔠` of weight `μ` (all `μ w > 0`) of the norm-one adeles that is tamely
ramified exactly at a non-empty set of split places, containing no place together with its
conjugate, and for every standard datum `stdRowDatum σ 𝔠.semilocalChar y` at these places. -/
theorem exists_thetaLarge_cone_eq_mul [IsBaseAdapted A] [IsBaseAdapted X]
    (μ : InfinitePlace E → ℤ) {b : Type} [Fintype b] [DecidableEq b] (σ : b ⊕ r ≃ n)
    (hn : 2 ∣ card n) :
    ∃ B : ℝ → ℝ, (∀ z : ℝ, 0 < B z) ∧ AnalyticOnNhd ℝ (fun z : ℝ ↦ (B z : ℂ)) Set.univ ∧
      ∀ v : PairFock E s t, IsSchwartzVector v → ∃ v' : PairFock E s' t', IsSchwartzVector v' ∧
        ∀ z > (0 : ℝ), ∀ (𝔠 : SplitTameChar E μ) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
          (g : G E s),
          thetaLarge W V 𝔠 (cone A X μ z v') (stdRowDatum σ 𝔠.semilocalChar y) g =
            B z * thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g := by
  obtain ⟨ρ, hρ, h_image⟩ := exists_coneIntegrand_eq_smul A X μ hn
  refine ⟨fun z ↦ ∫ p, ρ p * ideleAbs (realIdele p.2) ^ z ∂haar.prod haar, hρ.integral_pos,
    fun z _ ↦ ?_, fun v hv ↦ ?_⟩
  · -- A Mellin transform that converges for every exponent is analytic.
    have h_complex (x : ℝ) : Integrable
        (fun p ↦ (ρ p : ℂ) * (ideleAbs (realIdele p.2) ^ x : ℝ)) (haar.prod haar) :=
      mod_cast (hρ.integrable x).ofReal (𝕜 := ℂ)
    obtain ⟨-, -, h_strip⟩ := analyticOnNhd_integral_mul_rpow (fun _ ↦ ideleAbs_pos)
      (continuous_ideleAbs_realIdele.measurable.comp measurable_snd)
      (h_complex (z - 1)).hasFiniteIntegral (h_complex (z + 1))
    simpa only [← integral_complex_ofReal, Complex.ofReal_mul] using h_strip z (by simp)
  -- Exchange the cone integral with the integral over `[U(V)]`, which takes the same value at
  -- `v` and at its translates.
  obtain ⟨v', hv', h_integrand⟩ := h_image v hv
  refine ⟨v', hv', fun z hz 𝔠 y g ↦ ?_⟩
  let Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ := stdRowDatum σ 𝔠.semilocalChar y
  have h_inner (p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) :
      ∫ h, coneKernel 𝔠 A X σ v' y g true z (h, p) ∂V.quotMeasure =
        (ρ p * ideleAbs (realIdele p.2) ^ z) • thetaLarge W V 𝔠 v Φ g := by
    obtain ⟨h, h_eq⟩ : ∃ h : GInf E t, coneIntegrand A X μ true z v' p =
        (ρ p * ideleAbs (realIdele p.2) ^ z) • realPairWeil (targetWeight n μ) 0 (1, h) v :=
      h_integrand z p.1 p.2
    simp only [coneKernel, h_eq, ContinuousLinearMap.map_smul_of_tower, integral_smul,
      integral_stdKernelForm, thetaLarge_realPairWeil, Φ]
  calc _ = ∫ p, coneKernel 𝔠 A X σ v' y g true z p ∂V.quotMeasure.prod (haar.prod haar) :=
      (integral_coneKernel A X y g true hv' hz).symm
    _ = ∫ p, (ρ p * ideleAbs (realIdele p.2) ^ z) • thetaLarge W V 𝔠 v Φ g ∂haar.prod haar := by
      rw [integral_prod_symm _ (integrable_coneKernel A X y g true hv' hz), funext h_inner]
    _ = (∫ p, ρ p * ideleAbs (realIdele p.2) ^ z ∂haar.prod haar : ℝ) * thetaLarge W V 𝔠 v Φ g := by
      rw [integral_smul_const, Complex.real_smul]

/-- Let the splittings `A` and `X` be adapted, the rank of `W` even and `0 < z`, and let `σ`
identify `b ⊕ r` with the index set of `W`. Each Schwartz vector `v` for `(W, V)` has a Schwartz
vector `v'` for `(W', V')` such that the cone integral `cone A X μ z v'` and `v` have the same theta
integrals over `[U(V)]`, at every adelic point `g` of `U(W)`. This holds for every split tame
character `𝔠` of weight `μ`, that is a character of the norm-one adeles, tamely ramified exactly at
a non-empty set of split places that contains no place together with its conjugate, and for every
standard datum `stdRowDatum σ 𝔠.semilocalChar y` at these places: the function that sends `x` to
`𝔠.semilocalChar⁻¹` of the determinant of the matrix with rows `y` and `x`, ordered by `σ`, if that
matrix is integrally invertible, and to zero otherwise. -/
theorem exists_thetaLarge_cone_eq [IsBaseAdapted A] [IsBaseAdapted X] (μ : InfinitePlace E → ℤ)
    {b : Type} [Fintype b] [DecidableEq b] (σ : b ⊕ r ≃ n) (hn : 2 ∣ card n) {z : ℝ} (hz : 0 < z)
    {v : PairFock E s t} (hv : IsSchwartzVector v) :
    ∃ v' : PairFock E s' t', IsSchwartzVector v' ∧
      ∀ (𝔠 : SplitTameChar E μ) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s),
        thetaLarge W V 𝔠 (cone A X μ z v') (stdRowDatum σ 𝔠.semilocalChar y) g =
          thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g := by
  -- Apply `exists_thetaLarge_cone_eq_mul` to `(B z)⁻¹ • v`.
  obtain ⟨B, hB, -, h_image⟩ := exists_thetaLarge_cone_eq_mul A X μ σ hn
  have hB_ne : (B z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hB z).ne'
  have h_schwartz : IsSchwartzVector ((B z : ℂ)⁻¹ • v) := fun N ↦ by
    simpa only [fockMoment_smul] using ENNReal.mul_ne_top enorm_ne_top (hv N)
  obtain ⟨v', hv', h_cone⟩ := h_image ((B z : ℂ)⁻¹ • v) h_schwartz
  refine ⟨v', hv', fun 𝔠 y g ↦ ?_⟩
  calc _ = B z * thetaLarge W V 𝔠 ((B z : ℂ)⁻¹ • v) (stdRowDatum σ 𝔠.semilocalChar y) g :=
         h_cone z hz 𝔠 y g
    _ = thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g := by
      simp only [← integral_stdKernelForm, map_smul, smul_eq_mul, integral_const_mul,
        mul_inv_cancel_left₀ hB_ne]

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.LargeTriple
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.SemilocalField end GRHReadable.New.SemilocalField
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.RingHom end GRHReadable.RingHom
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

/-!
## Equal ranks, and the exchange identity for the large triple from an identity of periods

`[U W]` is the quotient of the adelic unitary group of `W` by its rational points. Integrals over it
are taken against the measure `W.quotMeasure`.
-/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.WeilData _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New.SemilocalField _root_.Fintype _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.RingHom _root_.RingHom

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b m : Type} [Fintype n]
  [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ} {r : m → ℤˣ} (X : Space E m r)
  {W₁ : Space E n s} {W : Space E a t} (D : X.Splitting W₁ b) (D₁ : W₁.Splitting W Unit)
  [IsBaseAdapted D] (V : Space E a t) (V' : Space E b t') {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ)

/-- Let the adapted splittings `D` and `D₁` split `X` as `W₁` plus a hyperbolic space and `W₁`, of
even rank, as `W` plus a hyperbolic plane. Let `V = V' ⊕ W₁`, let `v`, `v'` be Schwartz vectors in
the real (Fock) data `PairFock` of `(X, V)`, `(X, V')`, and let `ρ ≥ 0` be nonzero near `1`. Suppose
(a): for every tame character `𝔠` of weight `μ`, `IsPeriodIdentity` holds with weight `ρ` and period
`period 𝔠`. Suppose (b): either the real slices of `v` vanish at the points whose Gram matrix is not
represented by the signs `t'` of `V'`, or `t' = -1` and the signs `s` of `W₁` contain a `1` with at
most half of them equal to `-1`. Then `RowColExchangeIdentity` holds with
`ℓ 𝔠 = ‖period 𝔠‖ ^ 2 / L_*(n / 2)`: there is a real `C` such that for every `𝔠` some `c : ℂ` has
`C * ‖c‖ ^ 2 = L_*(rk V - rk X / 2) * ℓ 𝔠` and, for all integral `z`, the theta integral
`thetaLarge` of `(X, V)` on `v` and the row datum of `z` is `c` times the theta integral
`thetaSmall` of `(X, V')` on `v'` and the column datum `x ↦ χ⁻¹ (det (z x))`. Here `n` is the rank
of `W₁` and `L_*(e) = lValueProdInt 𝔠 e` is `∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2`
for `ν = 𝔠.character` and `S = 𝔠.ramifiedPlaces`. -/
lemma rowColExchangeIdentity_of_periods [IsBaseAdapted D₁] {σ' : b ⊕ b ⊕ n ≃ m}
    {v : PairFock E r (t' ⊕ᵥ s)} {v' : PairFock E r t'} (period : SplitTameChar E μ → ℂ)
    (hn : 2 ∣ card n) {ρ : GInf E (t' ⊕ᵥ s) → ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ_ne_near_one : ∀ᶠ h : GInf E (t' ⊕ᵥ s) in nhds 1, ρ h ≠ 0) (hv : IsSchwartzVector v)
      (hv' : IsSchwartzVector v')
    (h_period : ∀ 𝔠 : SplitTameChar E μ, IsPeriodIdentity X D V' 𝔠 v v' ρ (period 𝔠))
    (h_vanish_or_signs : SlicesVanishOutside D (V'.sum W₁) t' v ∨
      t' = -1 ∧ (∃ i : n, s i = 1) ∧ 2 * negCount s ≤ card n) :
    RowColExchangeIdentity X (V'.sum W₁) V' μ σ' v v' fun 𝔠 : SplitTameChar E μ ↦
      ‖period 𝔠‖ ^ 2 / lValueProdInt 𝔠 (card n / 2) := by
  obtain ⟨K, hK, h_identity⟩ :=
    exists_thetaLarge_eq_smul_of_isPeriodIdentity X D D₁ V' (μ := μ) (σ' := σ') hn hρ₀
      hρ_ne_near_one hv hv'
      h_vanish_or_signs
  choose C hC h_eq using fun 𝔠 : SplitTameChar E μ ↦ h_identity 𝔠 (period 𝔠) (h_period 𝔠)
  refine ⟨hv, hv', K⁻¹ ^ 2, fun 𝔠 ↦ ⟨C 𝔠, ?_, h_eq 𝔠⟩⟩
  -- `K` cancels, and `card (b ⊕ n) - card m / 2 = card n / 2`
  have h_rank : (card (b ⊕ n) : ℤ) - card m / 2 = card n / 2 := by grind [card_sum, D.card_eq]
  rw [hC, h_rank]
  field [(lValueProdInt_pos 𝔠 (card n / 2)).ne']

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.RealVectors
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Fock.MixedModel end GRHReadable.New.Fock.MixedModel
namespace GRHReadable.New.IsHermitianInvolution end GRHReadable.New.IsHermitianInvolution
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.U end GRHReadable.New.U
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Smooth local Witt theorem and the exchange identity for `V' ⊕ W₁` and `V'`

Construction of the data at the real places for the identity `New.Exchange.RowColExchangeIdentity`
between the theta integrals of the pairs `(X, V' ⊕ W₁)` and `(X, V')`, where `X` splits over `W₁`.

* `New.Exchange.exists_isSchwartzVector_realSlice_eq`: a Schwartz Fock vector whose slices are a
  bump function times `realWeil 1 v`, scaled so that its slice at 0 for the opposite splitting is
  `v`.
* `New.Exchange.exists_contDiff_witt`: a local form of Witt's theorem for spans: frames near a
  nondegenerate frame `x` lie in the span of a unitary image of `x` that depends smoothly on them.
* `New.Exchange.exists_rowColExchangeIdentity_sum`: two vectors for which
  `New.Exchange.RowColExchangeIdentity` holds for these two pairs, one of them with a prescribed
  slice at 0.

Notions from other files:
* `New.Space.Splitting`: a decomposition V = (lE^p ⊕ kE^p) ⊥ iV₀ with dual isotropic frames l, k and
  an isometric embedding i of V₀; `New.Space.Splitting.symm` exchanges k and l. It is adapted
  (`New.Exchange.IsBaseAdapted`) if the frames are orthonormal at the infinite places and integral
  at the finite ones.
* `New.PairFock E s t`: the Fock space of matrices whose `(i, j)` coordinate has the sign
  `t i * s j`, repeated at every infinite place. These signs are `New.homSigns s t`, and repeating
  them at every place is `New.realSigns`.
* `New.realPairWeil γ γ'`: the Weil representation on this Fock space, restricted to a pair of
  unitary groups at the infinite places, twisted by the powers of the determinants with exponents
  `γ` on the second and `-γ'` on the first.
* `New.Exchange.IsSchwartzVector`: all moments of the Fock vector are finite.
* `New.Exchange.realSlice`: the slice of a vector in the mixed Schrödinger–Fock model of an adapted
  splitting.
* `New.Exchange.RowColExchangeIdentity`: two theta integrals are proportional on admissible data,
  with a formula for the absolute value of the factor.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work. See
`Lib.Adelic.Witt.IwasawaDecomposition` for sources.
-/

namespace New.Exchange

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Complex _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Space _root_.Filter _root_.ContDiff _root_.Matrix.Norms.Elementwise _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Function _root_.Function _root_.GRHReadable.New.Space.Splitting _root_.Measure _root_.MeasureTheory.Measure _root_.GRHReadable.New.Fock.MixedModel _root_.Matrix.GeneralLinearGroup _root_.ENNReal _root_.GRHReadable.New.IsHermitianInvolution _root_.GRHReadable.New.U

variable {E n a b m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}

/-- Let `D` be an adapted Witt decomposition of the Hermitian space `X` (signs `r`) as `W₁` (signs
`s`) plus `card b` hyperbolic planes, where `W₁` has even rank and an adapted splitting `D₁` along
an isotropic line, and let `V'` be a space with basis indexed by `b` and signs `t'`. Let `v` and
`v₁` be Schwartz vectors for `(W₁, V')` and `(W₁, W₁)`. Then there are vectors `Φ` for
`(X, V' ⊕ W₁)` and `Λ` for `(X, V')` with two properties. The slice `realSlice` of `Λ` at `0`, its
value at `0` in the mixed Schrödinger–Fock model of the splitting `D.symm` with the isotropic frames
exchanged, is `v`. And `RowColExchangeIdentity` holds: `Φ`, `Λ` are Schwartz and there is a real `C`
such that for each tame character `𝔠` of weight `μ` some `c : ℂ` has `C * ‖c‖ ^ 2 = lValueProdInt 𝔠
(rk (V' ⊕ W₁) - rk X / 2) * equalRankThetaRatio W₁ 𝔠 v₁`, and for all integral `z` the theta
integral of `Φ` and the row datum of `z` is `c` times that of `Λ` and the column datum of `z`. With
`χ` the character of `𝔠` at its ramified places, these data are `x ↦ χ⁻¹ (det)` of the matrix with
the rows of `z` and `x` ordered by `e`, and `x ↦ χ⁻¹ (det (z * x))`. -/
theorem exists_rowColExchangeIdentity_sum (D : X.Splitting W₁ b) [IsBaseAdapted D] {t : a → ℤˣ}
    {t' : b → ℤˣ} {W : Space E a t} (D₁ : W₁.Splitting W Unit) [IsBaseAdapted D₁]
    (V' : Space E b t') (e : b ⊕ b ⊕ n ≃ m) (hn : 2 ∣ Fintype.card n) (μ : InfinitePlace E → ℤ)
    {v : PairFock E s t'} {v₁ : PairFock E s s} (hv : IsSchwartzVector v)
    (hv₁ : IsSchwartzVector v₁) :
    ∃ (Φ : fockSpace (realSigns E (homSigns r (t' ⊕ᵥ s)))) (Λ : PairFock E r t'),
      realSlice D.symm V' 0 Λ = v ∧
      RowColExchangeIdentity X (V'.sum W₁) V' μ e Φ Λ fun 𝔠 : SplitTameChar E μ ↦
        equalRankThetaRatio W₁ 𝔠 v₁ := by
  -- A smooth unitary `k y` moves the span of `x₀ = fromRows 1 0` onto that of a nearby frame `y`.
  -- The vectors have bump functions as slices, the one for `V' ⊕ W₁` twisted by `k`, and
  -- `rowColExchangeIdentity_of_periods` compares periods.
  obtain ⟨j, hj⟩ : ∃ j : ℕ, Fintype.card n = 2 * j := exists_eq_mul_right_of_dvd hn
  obtain ⟨γ, k, σ, hW⟩ := exists_contDiff_witt_and_bump (ι := InfinitePlace E)
    (J := signMatrix (t' ⊕ᵥ s)) (x₀ := fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) isHermitian
    (by simp [gram_signMatrix_fromRows_one_zero, IsHermitianInvolution.det_ne_zero])
  let z : Matrix (b ⊕ n) b ℂ → Matrix (b ⊕ n) b ℂ := frameProjection (t' := t') (s := s) γ
  have γ_smooth : ContDiff ℝ ∞ γ := hW.contDiff_inv
  have z_smooth : ContDiff ℝ ∞ z := by fun_prop [frameProjection]
  let M : InfinitePlace E → ℕ := Int.toNat ∘ μ
  obtain ⟨κ, Λ, hΛ, Λ_zero, Λ_slice⟩ :=
    exists_isSchwartzVector_realSlice_bump D V' (fun w ↦ j + M w)
      hW.contDiff_bump hW.hasCompactSupport_bump hW.bump_nonneg hW.bump_base hv
  obtain ⟨Φ, hΦ, Φ_slice⟩ := exists_isSchwartzVector_exchangeSection D V' hW.contDiff_bump
    hW.hasCompactSupport_bump hW.contDiff_unitary z_smooth j M κ hv hv₁
  -- Where the slice of `Φ` is nonzero, the frame is `k x₀ c`, and `c` represents its Gram matrix.
  have h_vanish : SlicesVanishOutside D (V'.sum W₁) t' Φ := fun x hx w ↦ by
    have hσ : σ (z ∘ atRealPlace x) ≠ 0 := fun h₀ ↦ hx (by simp [Φ_slice, exchangeSection, h₀])
    obtain ⟨c, -, hc⟩ := hW.exists_mul_fromRows_mul_eq_of_ne_zero hσ w
    exact ⟨c, hc.trans (gram_atRealPlace _ w)⟩
  let ρ (h : GInf E (t' ⊕ᵥ s)) : ℝ := σ (z ∘ fun w ↦
    (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * (fromRows 1 0 : Matrix (b ⊕ n) b ℂ))
  have h_period (𝔠 : SplitTameChar E μ) :
      IsPeriodIdentity X D V' 𝔠 Φ Λ ρ (thetaLarge W₁ W₁ 𝔠 v₁ (stdColDatum 𝔠.semilocalChar 1)
        1) := by
    lift μ to InfinitePlace E → ℕ using fun w ↦ (𝔠.weight_pos w).le
    exact hW.isPeriodIdentity D D₁ V' hj 𝔠 hv₁ Φ_slice Λ_slice
  exact ⟨Φ, Λ, Λ_zero, rowColExchangeIdentity_of_periods X D D₁ V' _ hn (fun _ ↦ hW.bump_nonneg _)
    hW.eventually_bump_frameProjection_ne_zero hΦ hΛ h_period (.inl h_vanish)⟩

end New.Exchange
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.VanishingDescends
attribute [-instance] _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Vanishing of theta integrals descends along hyperbolic planes

If the theta integral of `(W ⊕ H, V ⊕ H)` vanishes on all Schwartz vectors and standard data, so
does that of `(W, V)`, provided `W` has even rank and `rk V - rk W / 2 ≥ -k` for a natural number
`k ≤ min μ`. The constant term along the new isotropic line is a value of Tate's integral, and for
the vectors of `exists_thetaLarge_cone_eq_mul` this integral is, by analytic continuation, the theta
integral of `(W, V)` times factors that do not vanish at the value in question.

Notions from other files:
* `thetaLarge W V 𝔠 v Φ`: the theta integral over `[U(V)]` of `v ⊗ Φ`, a function on `G E s`;
* `stdRowDatum σ χ y`: the finite datum `x ↦ χ⁻¹ (det (y; x))`, supported where the square matrix
  `(y; x)`, with rows ordered by `σ`, is invertible and integral;
* `SplitTameChar E μ`: a tame character of weight `μ`, ramified at a finite set of split places;
* `negCount s`: the number of signs `-1` among `s`.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work.
-/

noncomputable section

namespace New.Exchange

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Fintype _root_.GRHReadable.New.Space _root_.GRHReadable.Set _root_.Set
open _root_.NumberField (InfinitePlace)

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' b : Type} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r']
  [DecidableEq r'] [Fintype b] [DecidableEq b] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ}
  {t' : r' → ℤˣ} {μ : InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ}

/-- Descent along one hyperbolic plane `H`. Let `A` and `X` be adapted splittings (orthonormal at
the infinite and integral at the finite places) `W' = W ⊕ H` and `V' = V ⊕ H` of hermitian spaces.
Let `W` be of even rank and `-k ≤ rk V - rk W / 2`, with `k ≤ μ w` at every infinite place `w`,
where `μ` is the weight of the split tame character `𝔠`.

If at every point of the unitary group of `W'` the theta integral of `(W', V')` vanishes on all
Schwartz vectors (finite weighted norms) and all data `stdRowDatum σ' 𝔠.semilocalChar y'`, then at
every point `g` of the unitary group of `W` that of `(W, V)` vanishes on all Schwartz vectors and
all data `stdRowDatum σ 𝔠.semilocalChar y`. Here `y'` and `y` are arbitrary integral matrices at
the ramified places of `𝔠`, with rows indexed by `b` and columns by the bases of `W'` and `W`; the
orderings `σ` and `σ'` of these rows and those indexed by the basis of `V`, respectively `V'`, into
a square matrix are arbitrary. -/
theorem ThetaLargeVanishes.of_add_plane {k : ℕ} {W : Space E n s} {W' : Space E n' s'}
    {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
    [IsBaseAdapted A] [IsBaseAdapted X] (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'} (hn_even : 2 ∣ card n)
    (hk_le : ∀ w : InfinitePlace E, k ≤ μ w) (h_range : -(k : ℤ) ≤ card r - card n / 2)
    (h_zero : ThetaLargeVanishes 𝔠 W' V' σ') : ThetaLargeVanishes 𝔠 W V σ := by
  intro v hv y hy g
  -- Tate's integral of a suitable vector `v'` of `(W', V')` is a product of simple factors and the
  -- theta integral of `(W, V)` at `v`. Its value at `e + 1`, for `e = rk V - rk W / 2`, where these
  -- factors are non-zero, is a constant term of the theta integral of `(W', V')`, hence zero.
  let I : ℂ := thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g
  obtain ⟨B, hB_pos, hB_analytic, h_image⟩ :=
    exists_thetaLarge_cone_eq_mul A X μ σ hn_even
  -- For `x > 0` the theta integral of `(W, V)` at the cone integral of `v'` is `B x * I`.
  obtain ⟨v', hv', h_cone⟩ := h_image v hv
  -- `Λ` continues the L-function `x ↦ 𝔠.character.L 𝔠.ramifiedPlaces x` analytically to `x > -k`.
  obtain ⟨Λ, hΛ_analytic, hΛ_eq, hΛ_ne⟩ := exists_analytic_extension_ne_zero hk_le 𝔠
  obtain ⟨a, ha_pos, h_zeta⟩ := exists_zetaIntegral A X σ' σ hn_even μ
  obtain ⟨ε, hε_norm, h_zeta_char⟩ := h_zeta 𝔠
  let P (x : ℝ) : ℝ :=
    ideleAbs (WeilData.scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ^ (x - 1 / 2)
  let e : ℤ := card r - card n / 2
  obtain ⟨𝒵, h𝒵_analytic, h_constantTerm_eq, h_tate_eq⟩ :
      ∃ 𝒵 : ℝ → ℂ, AnalyticOnNhd ℝ 𝒵 univ ∧ planeConstantTerm 𝔠 V' A σ' v' y 1 g = 𝒵 (e + 1) ∧
        ∀ (β : Bool) (x : ℝ), 1 ≤ x → 𝒵 (cond β x (1 - x)) =
          ε β * P x * 𝔠.character.L 𝔠.ramifiedPlaces x *
            thetaLarge W V 𝔠 (∫ p, coneIntegrand A X μ β x v' p ∂Measure.haar.prod Measure.haar)
              (stdRowDatum σ 𝔠.semilocalChar y) g :=
    h_zeta_char v' hv' y hy 1 g (Or.inl rfl)
  -- For `x ≥ 1`, hence for `x > -k`, Tate's integral of `v'` is `ε P(x) Λ(x) B(x) I`.
  let R (x : ℝ) : ℂ := ε true * P x * Λ x * (B x * I)
  have h_product : EqOn 𝒵 R (Ioi (-(k : ℝ))) := by
    have h_analytic : AnalyticOnNhd ℝ R (Ioi (-(k : ℝ))) := fun x hx ↦
      ((analyticAt_const.mul (analyticAt_ideleAbs_rpow_mul_prod_rpow 𝔠 x)).mul
        (hΛ_analytic x hx)).mul ((hB_analytic x (mem_univ x)).mul analyticAt_const)
    have h_two_mem : (2 : ℝ) ∈ Ioi (-(k : ℝ)) :=
      mem_Ioi.2 ((neg_nonpos.2 k.cast_nonneg).trans_lt two_pos)
    refine (h𝒵_analytic.mono (subset_univ _)).eqOn_of_preconnected_of_eventuallyEq h_analytic
      isPreconnected_Ioi h_two_mem ?_
    filter_upwards [Ici_mem_nhds one_lt_two] with x hx
    -- For `β = true`, `cond β x (1 - x)` is `x` and the integral of `coneIntegrand` is `cone`.
    simp only [R, I]
    rw [hΛ_eq x hx, ← h_cone x (one_pos.trans_le hx) 𝔠 y g]
    exact h_tate_eq true x hx
  -- At `e + 1` it is the constant term of a function that vanishes.
  have h_lower : -(k : ℤ) < e + 1 := by omega
  have h_tate_zero : 𝒵 (e + 1 : ℤ) = 0 := by
    have h_int := hy.mul (adaptedFrame 𝔠.readsAt A).blockRelations.isIntMatrix_dualI
    simp [← h_constantTerm_eq, planeConstantTerm, h_zero v' hv' _ h_int]
  -- Every factor other than `I` is non-zero there.
  have h_R_zero : R (e + 1 : ℤ) = 0 :=
    (h_product (mem_Ioi.2 (mod_cast h_lower))).symm.trans h_tate_zero
  have hε_ne : ε true ≠ 0 := norm_pos_iff.1 ((ha_pos true).trans_eq (hε_norm true).symm)
  have hP_pos : 0 < P (e + 1 : ℤ) := mul_pos (Real.rpow_pos_of_pos ideleAbs_pos _)
    (Finset.prod_pos fun w _ ↦ Real.rpow_pos_of_pos (by simp [FinPlace.q_bounds]) _)
  show I = 0
  simpa only [R, mul_eq_zero, Complex.ofReal_eq_zero, hε_ne, hP_pos.ne', hΛ_ne _ h_lower,
    (hB_pos _).ne', false_or] using h_R_zero

/-- Descent along any positive number `j` of hyperbolic planes `H`. Let the hermitian space `W'`
have the rank and number of negative signs of `W ⊕ H ^ j`, and let `V'` have the number of negative
signs of `V ⊕ H ^ j`; its rank is then that of `V ⊕ H ^ j` too, by `σ` and `σ'`. Let `W` be of even
rank and `-k ≤ rk V - rk W / 2`, where `k ≤ μ w` at every infinite place `w` and `μ` is the weight
of the split tame character `𝔠`.

If at every point of the unitary group of `W'` the theta integral of `(W', V')` vanishes on all
Schwartz vectors and all data `stdRowDatum σ' 𝔠.semilocalChar y'`, then at every point of the
unitary group of `W` that of `(W, V)` vanishes on all Schwartz vectors and all data
`stdRowDatum σ 𝔠.semilocalChar y`. Integrality at the ramified places of `𝔠` is the only condition
on the matrices `y'` and `y`; their rows are indexed by `b`, and `σ`, `σ'` order these rows and
those indexed by the basis of `V`, respectively `V'`, into a square matrix. -/
theorem ThetaLargeVanishes.of_add_planes {k : ℕ} {W' : Space E n' s'} {V' : Space E r' t'}
    {σ' : b ⊕ r' ≃ n'} (h_zero : ThetaLargeVanishes 𝔠 W' V' σ')
    (hk_le : ∀ w : InfinitePlace E, k ≤ μ w) {j : ℕ} (hj : 1 ≤ j) (W : Space E n s)
    (V : Space E r t) (σ : b ⊕ r ≃ n) (hn_even : 2 ∣ card n)
    (h_range : -(k : ℤ) ≤ card r - card n / 2) (h_rank : card n' = card n + 2 * j)
    (h_negCount_W : negCount s' = j + negCount s) (h_negCount_V : negCount t' = j + negCount t) :
    ThetaLargeVanishes 𝔠 W V σ := by
  induction j, hj using Nat.le_induction generalizing n r with
  | base =>
    have h_card_W : card b + card r = card n := card_sum.symm.trans (card_congr σ)
    have h_card_W' : card b + card r' = card n' := card_sum.symm.trans (card_congr σ')
    obtain ⟨W₁, A, _⟩ := exists_isBaseAdapted Unit W s' (by simp [h_rank]) (by simp [h_negCount_W])
    have h_rank_V : card r' = card r + 2 := by omega
    obtain ⟨V₁, X, _⟩ :=
      exists_isBaseAdapted Unit V t' (by simp [h_rank_V]) (by simp [h_negCount_V])
    exact (h_zero.congr_spaces W₁ V₁).of_add_plane A X σ hn_even hk_le h_range
  | succ j _ ih =>
    -- Descend to `(H ⊕ W, H ⊕ V)`, then remove the last plane.
    have h_card : card (b ⊕ r) = card n := card_congr σ
    let τ : b ⊕ (Unit ⊕ Unit) ⊕ r ≃ (Unit ⊕ Unit) ⊕ n := equivOfCardEq (by simp +arith [← h_card])
    -- One plane raises each rank by two and each number of negative signs by one.
    have h_card_W : card ((Unit ⊕ Unit) ⊕ n) = card n + 2 := by simp +arith
    have h_card_V : card ((Unit ⊕ Unit) ⊕ r) = card r + 2 := by simp +arith
    have h_neg_W : negCount (Sum.elim (hyperbolicSigns Unit) s) = negCount s + 1 :=
      negCount_sumElim_hyperbolicSigns_unit s
    have h_neg_V : negCount (Sum.elim (hyperbolicSigns Unit) t) = negCount t + 1 :=
      negCount_sumElim_hyperbolicSigns_unit t
    have h_above : ThetaLargeVanishes 𝔠 (hyperbolicSum Unit W) (hyperbolicSum Unit V) τ :=
      ih (hyperbolicSum Unit W) (hyperbolicSum Unit V) τ (by omega) (by omega) (by omega)
        (by omega) (by omega)
    exact h_above.of_add_plane (removePlanes Unit W) (removePlanes Unit V) σ hn_even hk_le h_range

end New.Exchange
end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.TheoremForPartners
attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instFiniteComplexSubtypeFormERowIndexTypeKernelParamWMemSubmodulePrincipalForms _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instFintypeCosets _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.IsSplitLevel.instIsLocalHomSubtypeLocProdMemSubringOForallFinPlaceFinsetZModRingHomReduction _root_.GRHReadable.New.IsSplitLevel.isSchwartzBruhat_liftFn _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHReadable.New.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RealPlace.isHermitianInvolution_J₁ _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instDiscreteTopologySubtypeMemSubmoduleIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsZLatticeRealClassLattice _root_.GRHReadable.New.Variety.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeStdClasses _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.CMLattice.monomialDeg _root_.GRHReadable.New.Data.chiMLocal_eq_one_of_not_isChosen _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DescentPair.fockDatum _root_.GRHReadable.New.DescentPair.tensorPoly_vecMulVec _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.gauge _root_.GRHReadable.New.Floors.IntegralPlace.volume_setOf_mul_mem _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.PlaceData.unipotentMass_ne_zero_and_ne_top _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.IsSplitLevel.atPlaces_embedGL _root_.GRHReadable.New.Kernel.integrand_mem_smoothInvariants _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Parameters.mem_asIdeal_smul_iff _root_.GRHReadable.New.Parameters.norm_map_selfDualAddChar _root_.GRHReadable.New.Parameters.phi_algebraMap _root_.GRHReadable.New.Parameters.star_zeta _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Rows.reductionGL_map_modulusResidue _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.IsScalarFrame _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.map_cmEmbedding_mulVec_apply _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.Variety.realVecAction_toRealVectors _root_.GRHReadable.New.Variety.toRealVectors_smul _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.constantCoeff_rescale _root_.GRHReadable.New.constantCoeff_subst_eq _root_.GRHReadable.New.constantCoeff_subst_of_constantCoeff_eq_zero _root_.GRHReadable.New.diagonalAtPlaces_eq _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.modDatum_vacVector _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.pderiv_subst _root_.GRHReadable.New.rescale_smul _root_.GRHReadable.New.residueOverN_apply _root_.GRHReadable.New.scalarFin_atPlace _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.subst_rescale_eq_subst_smul _root_.GRHReadable.New.torsionClass_eq_zero _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Fock.MixedModel end GRHReadable.New.Fock.MixedModel
namespace GRHReadable.New.Heisenberg end GRHReadable.New.Heisenberg
namespace GRHReadable.New.Heisenberg.OrthogonalSum end GRHReadable.New.Heisenberg.OrthogonalSum
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Seesaw end GRHReadable.New.Seesaw
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.RingHom end GRHReadable.RingHom
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Exchange of theta integrals for matched functions and for data modulo an ideal

The exchange identity compares the theta integrals to U(W) from two spaces of complementary ranks.
For matched functions at the ramified places of a tame character, it holds with a constant whose
absolute value is expressed, up to a factor free of the character, through L-values and the ratio
`New.Exchange.equalRankThetaRatio`. This ratio is the squared absolute value of the theta integral
in equal rank, divided by the product of L-values `L_*` at half the rank of the space. For a
suitable Schwartz vector it is a nonzero constant that does not depend on the character. Together
these give the exchange theorem for finite data given by functions on matrices over `O_E / 𝔪`.

## Main definitions and results

* `New.Exchange.exchange_of_matches`: the exchange identity, with the constant measured by
  `New.Exchange.lValueProdInt` and `New.Exchange.equalRankThetaRatio`.
* `New.Exchange.exists_equalRankThetaRatio_eq_const`: the value of that ratio on `H ⊕ W`, for `W` of
  rank `2 k + 2 q` with `q` negative signs and `k ≤ μ`.
* `New.Exchange.exchange_theorem`, `New.Exchange.exchange_identity`: the exchange theorem, for one
  choice and for all choices of splitting characters.

Notions from other files:
* `New.PairFock E s t` is the Fock space of real data for a pair of spaces with signs `s`, `t`. A
  vector is a Schwartz vector (`New.Exchange.IsSchwartzVector`) if all its moments `fockMoment N v`
  are finite.
* `New.Exchange.thetaIntegral S T a b f` is the function g ↦ ∫ θ^{S,T}_{a,b}(f)(g,h) dh on U(S), the
  integral of the theta kernel `New.pairTheta` over [U(T)]. `New.Exchange.thetaLarge` and
  `New.Exchange.thetaSmall` are its cases for a datum v ⊗ Φ: Φ is read at the ramified places of a
  tame character, or Φ of the transpose is read at their conjugates.
* `New.Exchange.SplitTameChar.semilocalChar` is the character t ↦ ν(t/t̄) of ∏_{w∈S} E_w, t read as
  an idele supported on S, extended by 0 to non-invertible elements.
* `New.Exchange.lValueProd` is the number `L_*(e)` = (∏_{w ∈ S} Nw)^(e²) · ∏_{z=1}^{e}
  |L^S(z, ν)|²; `New.Exchange.lValueProdInt` extends it to integers by `L_*(-e) = L_*(e)⁻¹`.
* `υ` is the splitting character of the Weil data, `upsilonU1` its restriction to the norm-one
  ideles, and `rankTwist a n` is the character `a υ ^ ⌊|n| / 2⌋` of [U(1)].
* `AreMatched O σ χ Φ Ψ` says that `Φ` and `Ψ` are supported on the last rows of `k⁻¹` and the first
  columns of `k`, for `k` invertible over `O` and split by `σ`, and differ there by `χ (det k)`.
* `stdRowDatum σ χ z` and `stdColDatum χ z` are the standard functions of an integral matrix `z`:
  they send `x` to `χ⁻¹` of the determinant of `z` stacked on `x`, respectively of `z * x`, and to
  zero where this is not defined over the integers.
* `localDatum S T v Φ r` is the vector with real part `v`, the function `Φ` at the places that `r`
  reads, and the vacuum elsewhere; `modDatum S T 𝔪 Φ v` is the same for a function `Φ` modulo `𝔪`.

## Relation to the literature

Let V and V' be hermitian spaces of type `New.Space` over a CM field with `New.WeilData` whose ranks
and negative signs add up to those of W, which has q negative signs, with 2q + 2 ≤ rk W and rk
V − rk V' = 2e ≥ 0, and let the weights μ satisfy rk W ≤ 2μ + 2q. Then theta integrals over U(V) and
U(V') agree on matched ramified data up to a nonzero constant c, so theta lifts can be exchanged.
Only |c|² is given, up to an uncomputed factor: it is sized by the conductor and the Hecke L-values
at 1,…,e. Equal theta lifts of characters of complementary groups are known for trivial characters
(Siegel–Weil) and for O(3), O(1) to Mp(2). Related work: Snitz, Theta correspondence of automorphic
characters, J. Number Theory 122 (2007), arXiv math/0509486; Erez, Morphisms of global theta lifts
of non-trivial automorphic characters of orthogonal groups, arXiv 2401.13469, 2024; Gan–Qiu–Takeda,
The regularized Siegel–Weil formula (second term identity) and the Rallis inner product formula,
2014.
-/

noncomputable section

namespace New.Exchange

/-!
## The exchange identity for matched functions

`New.Exchange.exchange_of_matches` compares the theta integrals to U(W) from two spaces V and U of
complementary ranks. The identity at the top of the tower descends by removing planes
(`exists_rowColExchangeIdentity_of_even_rank`), passes from standard data to all matched functions
(`thetaLarge_eq_smul_of_areMatched`), and is translated from `(W, U⁻)` back to `(U, W)`
(`exists_mul_thetaSmall_adjointDatum_eq_mul_integral`).
-/

section ExchangeCore

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.NumberField _root_.Fintype _root_.GRHReadable.New.Fock _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.Weil _root_.GRHReadable.New.Seesaw

variable {E : Type} [Field E] [CMType E] [WeilData E] {n r b : Type} [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r] [Fintype b] [DecidableEq b] {s : n → ℤˣ} {t : r → ℤˣ} {u : b → ℤˣ}

/-- Let `W₀ = H ⊕ W` with `H` a hyperbolic plane, and let `W` have even rank `rk U + rk V` (`σ`,
`h_even`) and as many negative signs (`negCount`) as `V ⊕ U⁻`, with `U⁻` the opposite space
(`h_signs`). For real Schwartz vectors `z` for `(W₀, W₀)` and `y` for `(W, U)` there is a vector `v`
for `(W, V)` with `RowColExchangeIdentity W V U μ σ v y`: `v` and `y` are Schwartz, and there is a
real `C` such that each tame character `𝔠` of weight `μ` has a number `c` with (a) and (b). (a)
`C |c| ^ 2` is `L_*(rk V - rk W / 2)` times the equal rank ratio `|I(z)(1)| ^ 2 / L_*(rk W₀ / 2)`,
where `I(z)` is the theta integral of `(W₀, W₀)` at `z` and `χ⁻¹(det)`, `χ = 𝔠.semilocalChar`. (b)
On the standard functions `stdRowDatum σ χ`, `stdColDatum χ` of each integral matrix (`χ⁻¹` of the
determinant that it completes), `thetaLarge` over `[U(V)]` at `v` is `c` times `thetaSmall` over
`[U(U)]` at `y`. -/
lemma exists_rowColExchangeIdentity_of_even_rank (W : Space E n s) (U : Space E b u)
    (μ : InfinitePlace E → ℤ) (V : Space E r t) (σ : b ⊕ r ≃ n)
    {z : PairFock E (hyperbolicSigns Unit ⊕ᵥ s) (hyperbolicSigns Unit ⊕ᵥ s)} {y : PairFock E s u}
    (hz : IsSchwartzVector z) (hy : IsSchwartzVector y)
    (h_signs : negCount u + negCount s = card b + negCount t) (h_even : 2 ∣ card n) :
    ∃ v : PairFock E s t, RowColExchangeIdentity W V U μ σ v y
      fun 𝔠 : SplitTameChar E μ ↦ equalRankThetaRatio (hyperbolicSum Unit W) 𝔠 z := by
  -- The tower is `W`, `W₀`, `W₀ ⊕ H ^ rk U`. Take `w` on `W₀` with zero term `y`, and on top the
  -- vectors `x`, `x'` of the large triple, where `x'` has zero term `w`.
  let A : (hyperbolicSum Unit W).Splitting W Unit := removePlanes Unit W
  obtain ⟨w, hw, hw_zero⟩ := exists_isSchwartzVector_realSlice_zero_eq A U hy
  have h_even₀ : 2 ∣ card ((Unit ⊕ Unit) ⊕ n) := by simpa using h_even.add (dvd_refl 2)
  let W₀ : Space E ((Unit ⊕ Unit) ⊕ n) (hyperbolicSigns Unit ⊕ᵥ s) := hyperbolicSum Unit W
  let σ' := (Equiv.sumAssoc b b ((Unit ⊕ Unit) ⊕ n)).symm
  obtain ⟨x, x', hx'_zero, h_top⟩ :=
    exists_rowColExchangeIdentity_sum (removePlanes b W₀) A U σ' h_even₀ μ hw hz
  -- Remove the `rk U + 1` planes; zero terms are taken in stages.
  have h_signs₀ : negCount (u ⊕ᵥ (hyperbolicSigns Unit ⊕ᵥ s)) = card (b ⊕ Unit) + negCount t := by
    simpa +arith [negCount_sumElim, negCount_one_and_neg_one] using h_signs
  have h_zero_term : realSlice ((removePlanes b W₀).symm.comp A) U 0 x' = y := by
    rw [realSlice_zero_comp U W (removePlanes b W₀).symm A x', hx'_zero, hw_zero]
  rw [← h_zero_term]
  exact exists_rowColExchangeIdentity_removing_planes U (U.sum W₀) ((removePlanes b W₀).symm.comp A)
    V σ h_signs₀ h_even h_top

/-- Let `W₀ = H ⊕ W` with `H` a hyperbolic plane, and let `W` have even rank `rk U + rk V` (`σ`,
`h_even`) and as many negative signs as `U` and `V` together (`h_signs`). Let `z` for `(W₀, W₀)` and
`y` for `(U, W)` be real Schwartz vectors. There are `C` and a Schwartz vector `v` for `(W, V)` such
that each tame character `𝔠` of weight `μ` has a number `c` with (a) and (b). Put `ν = 𝔠.character`,
`S = 𝔠.ramifiedPlaces`, `χ = 𝔠.semilocalChar` and `γ = ν⁻¹ υ ^ (rk W / 2)`, where `υ` is the
splitting character of the Weil data on norm-one ideles (`upsilonU1`). (a) `C |c| ^ 2` is
`L_*(rk V - rk W / 2)` times the equal rank ratio `|I(z)(1)| ^ 2 / L_*(rk W₀ / 2)`, where `I(z)` is
the theta integral of `(W₀, W₀)` at `z` and `χ⁻¹(det)`, `L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2)
∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2` and `L_*(-e) = L_*(e)⁻¹` (`lValueProdInt`). (b) For all matched
functions `Φ`, `Ψ` with `Ψ` locally constant, the integral over `[U(V)]` of the theta kernel of
`(W, V)` with characters `γ`, `1` at `(v, Φ)` is `c` times the integral over `[U(U)]` of the theta
kernel of `(U, W)` with characters `γ`, `γ` at `(y, Ψ)`, as functions on `U(W) = G E s`. -/
lemma exchange_of_matches (W : Space E n s) (U : Space E b u) (μ : InfinitePlace E → ℤ)
    (V : Space E r t) (σ : b ⊕ r ≃ n)
    {z : PairFock E (hyperbolicSigns Unit ⊕ᵥ s) (hyperbolicSigns Unit ⊕ᵥ s)} {y : PairFock E u s}
    (hz : IsSchwartzVector z) (hy : IsSchwartzVector y)
    (h_signs : negCount s = negCount t + negCount u) (h_even : 2 ∣ card n) :
    ∃ (C : ℝ) (v : PairFock E s t), IsSchwartzVector v ∧ ∀ 𝔠 : SplitTameChar E μ,
      let γ : AutChar E := rankTwist 𝔠.character⁻¹ n
      ∃ c : ℂ,
        -- (a) the modulus of the constant
        C * ‖c‖ ^ 2 =
          lValueProdInt 𝔠 (card r - card n / 2) * equalRankThetaRatio (hyperbolicSum Unit W) 𝔠 z ∧
        -- (b) the identity of theta integrals, for all matched functions
        ∀ (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ)
          (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
          IsLocallyConstant Ψ → AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ → ∀ g : G E s,
          thetaIntegral W V γ 1 (localDatum W V v Φ 𝔠.readsAt) g =
            c * ∫ h : G E u, pairTheta U W γ γ (localDatum U W y Ψ 𝔠.readsAt) (h, g)
              ∂U.quotMeasure := by
  -- Descend on standard data for `(W, V, U⁻)`, pass to all matched functions, and return to
  -- `(U, W)`.
  have h_signs_flip : negCount (-u) + negCount s = card b + negCount t := by
    linarith [negCount_neg_add u]
  obtain ⟨v, hv, -, C, h_std⟩ :=
    exists_rowColExchangeIdentity_of_even_rank W (flipSpace U) μ V σ hz hy.adjointDatum h_signs_flip
      h_even
  refine ⟨C, v, hv, fun 𝔠 ↦ ?_⟩
  obtain ⟨c, hc, h_std_data⟩ := h_std 𝔠
  obtain ⟨d, hd, h_form⟩ := exists_mul_thetaSmall_adjointDatum_eq_mul_integral W U σ h_even 𝔠 y
  refine ⟨c * d, by rw [norm_mul, hd, mul_one, hc], fun Φ Ψ hΨ hΦΨ g ↦ ?_⟩
  obtain ⟨hΨ_mem, h_eq⟩ := thetaLarge_eq_smul_of_areMatched W V (flipSpace U) σ h_even hv
    hy.adjointDatum h_std_data hΨ hΦΨ
  -- In `thetaLarge` the second character enters as its inverse at `det g`.
  calc thetaIntegral W V (rankTwist 𝔠.character⁻¹ n) 1 (localDatum W V v Φ 𝔠.readsAt) g
      = (rankTwist 𝔠.character⁻¹ n).val g.det * thetaLarge W V 𝔠 v Φ g := by
        rw [thetaLarge, thetaIntegral, thetaIntegral, ← integral_const_mul]
        congr with h
        simp [pairTheta, pairWeil, pairChar_apply, field]
    _ = c * ((rankTwist 𝔠.character⁻¹ n).val g.det *
          thetaSmall W (flipSpace U) 𝔠 (adjointDatum y) Ψ g) := by
        rw [h_eq, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    _ = c * d * ∫ h : G E u, pairTheta U W (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n)
          (localDatum U W y Ψ 𝔠.readsAt) (h, g) ∂U.quotMeasure := by
        rw [h_form Φ Ψ hΨ_mem hΦΨ g, mul_assoc]

end ExchangeCore

/-!
## The value of the equal rank theta integral

For `W₀ = H ⊕ W` of even rank and a Schwartz vector `v`, the theta integral of `(W₀, W₀)` on `v` and
the datum `χ⁻¹(det)` is a constant `I₀(v)`. Let `rk W = 2 k + 2 q`, where `q` is the number of
negative signs of `W`, and `k ≤ μ`. We find `v` with `|I₀(v)| ^ 2 = C L_*(rk W₀ / 2)`, where `C ≠ 0`
does not depend on the character (`exists_equalRankThetaRatio_eq_const`). The value for the standard
positive definite `W` (`exists_equalRankThetaRatio_const_ne_zero`) is carried up one hyperbolic
plane at a time; the ratio depends only on the signs of `W₀` (`equalRankThetaRatio_eq_of_signs_eq`).

Let `J` be positive definite of rank `2 k`, `k ≤ μ`, and `Y = H ⊕ J`. For a space `X` write
`r_X(v) = |I(v)(1)| ^ 2 / L_*(rk X / 2)` (`equalRankThetaRatio`), where `I(v)` is the theta integral
of `(X, X)`. Put `L_*(-k) = L_*(k)⁻¹`.

1. Non-vanishing (`exists_equalRankThetaRatio_ne_zero`). Fix the character, and suppose `r_Y(v) = 0`
   for all `v`. The periods that compute the Fourier coefficients for `(H ^ (2 k) ⊕ Y, J⁻ ⊕ Y)` are
   then zero, so this theta integral vanishes on standard data at every Schwartz vector
   (`thetaLargeVanishes_of_equalRankThetaRatio_eq_zero`). Vanishing descends along the `2 k + 1`
   planes to `(J, 0)` (`ThetaLargeVanishes.of_add_planes`, which uses the functional equation of
   `L`). But there the integral of the vacuum is a volume, not zero.
2. The identity used twice (`exists_equalRankThetaRatio_sq_eq`). Fix `v` for `(Y, Y)`. The identity
   for `(J, J, 0)` gives `y` such that `I(y)` is a constant `c₁` times a volume, with
   `B |c₁| ^ 2 = L_*(k) r_Y(v)`. The identity for `(J, 0, J)`, with `y` on the right, gives a number
   `ξ` and `c₂` with `C |c₂| ^ 2 = L_*(-k) r_Y(v)`. Integrating the theta kernel of `y` over both
   groups, in both orders, gives `ξ = c₁ c₂`. So `r_Y(v) ^ 2 = B C |ξ| ^ 2`, where `B`, `C`, `ξ` do
   not depend on the character.
3. The first floor (`exists_equalRankThetaRatio_const_ne_zero`). For the `v` that step 1 gives for
   one character, `r_Y(v) ≥ 0` is one nonzero number for all characters.
4. Adding a plane (`exists_equalRankThetaRatio_add_plane`). Let `W' = W ⊕ H` and `rk W = 2 d`. Given
   `v` for `(W, W)`, choose `v'` for `(W', W')` whose cone integral has the theta integrals of `v`.
   The constant function `I(v')` equals its constant term `κ I(v)(1)`, and `|κ| ^ 2` is a constant
   times `L_*(d + 1) / L_*(d)`.
-/

section EqualRankValue

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.NumberField _root_.Fintype _root_.GRHReadable.New.Space _root_.Equiv _root_.GRHReadable.New.Fock _root_.GRHReadable.New.Fock.MixedModel _root_.GRHReadable.New.Heisenberg _root_.GRHReadable.New.Heisenberg.OrthogonalSum

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}

variable {m : Type} [Fintype m] [DecidableEq m]

-- The index types of the spaces in the proof nest too deeply for the default instance size.
set_option synthInstance.maxSize 512 in
/-- Let `J = stdSpace E m` be positive definite of even rank `2 k`,
`Y = H ⊕ J = hyperbolicSum Unit J` with `H` a hyperbolic plane, and `𝔠` a tame character: a
character `ν = 𝔠.character` of `[U(1)]` of weight `μ`, tamely ramified exactly at a finite set
`S = 𝔠.ramifiedPlaces` of split places. Suppose that the equal rank ratio of `Y`, the normalised
square of the theta integral of `(Y, Y)` at `1`, is zero at every Schwartz vector. Then the theta
integral of the pair `(H ^ (2 k) ⊕ Y, J⁻ ⊕ Y)` vanishes at every Schwartz vector and every standard
datum: `𝔠.semilocalChar⁻¹` of the determinant of an integral `m`-row matrix completed by a variable
one, the rows being ordered by `sumAssoc`. -/
lemma thetaLargeVanishes_of_equalRankThetaRatio_eq_zero {μ : InfinitePlace E → ℤ}
    (hm : 2 ∣ card m) {𝔠 : SplitTameChar E μ}
    (h_zero : ∀ v : PairFock E (Sum.elim (hyperbolicSigns Unit) 1)
      (Sum.elim (hyperbolicSigns Unit) 1),
      IsSchwartzVector v → equalRankThetaRatio (hyperbolicSum Unit (stdSpace E m)) 𝔠 v = 0) :
    ThetaLargeVanishes 𝔠 (hyperbolicSum m (hyperbolicSum Unit (stdSpace E m)))
      ((stdSpace E m).neg.sum (hyperbolicSum Unit (stdSpace E m)))
      (sumAssoc m m ((Unit ⊕ Unit) ⊕ m)).symm := by
  -- The periods over `[U(Y)]` of a Schwartz `v` are values of the equal rank integral, so they are
  -- zero. This is the identity of periods with period `0`, whose factor `C` is then zero.
  let Y : Space E ((Unit ⊕ Unit) ⊕ m) (Sum.elim (hyperbolicSigns Unit) 1) :=
    hyperbolicSum Unit (stdSpace E m)
  have h_even : 2 ∣ card ((Unit ⊕ Unit) ⊕ m) := by simpa using hm.add (dvd_refl 2)
  have h_theta (v : PairFock E (Sum.elim (hyperbolicSigns Unit) 1)
    (Sum.elim (hyperbolicSigns Unit) 1))
      (hv : IsSchwartzVector v) (g : G E (Sum.elim (hyperbolicSigns Unit) 1)) :
      thetaLarge Y Y 𝔠 v (stdColDatum 𝔠.semilocalChar 1) g = 0 := by
    rw [thetaLarge_eq_apply_one_of_even_rank (removePlanes Unit (stdSpace E m)) _ h_even hv]
    simpa [equalRankThetaRatio, (lValueProdInt_pos 𝔠 _).ne'] using h_zero v hv
  intro v hv z hz g
  have h_period : IsPeriodIdentity (hyperbolicSum m Y) (removePlanes m Y) (stdSpace E m).neg 𝔠
      v vacVector 1 0 := by
    refine fun h ↦ ⟨1, fun B β f x g y ↦ ?_⟩
    rw [mul_zero, zero_div, zero_mul]
    exact integral_thetaOnRealData_eq_zero Y h_theta (stdSpace E m).neg
      (isSchwartzVector_realPairWeil _ _ _ (isSchwartzVector_slice _ _ hv)) β f x g y
  obtain ⟨K, -, h_identity⟩ :=
    exists_thetaLarge_eq_smul_of_isPeriodIdentity _ (removePlanes _ Y)
      (removePlanes Unit (stdSpace E m))
      (stdSpace E m).neg (σ' := (sumAssoc m m ((Unit ⊕ Unit) ⊕ m)).symm) h_even (ρ := 1)
      zero_le_one (by simp) hv isSchwartzVector_vacVector
      (.inr (by simp +arith [negCount_sumElim, negCount_one_and_neg_one]))
  obtain ⟨C, hC, h_eq⟩ := h_identity 𝔠 0 h_period
  obtain rfl : C = 0 := by simpa using hC
  rw [h_eq z hz, zero_smul, Pi.zero_apply]

/-- Non-vanishing: let `J = stdSpace E m` be the positive definite space of rank `2 k` and let
`k ≤ μ w` at every infinite place `w`. Let `𝔠` be a tame character: a character of `[U(1)]` of
weight `μ`, tamely ramified exactly at a finite set of split places. There is a Schwartz vector `v`
at which the equal rank ratio of `Y = H ⊕ J = hyperbolicSum Unit J`, the normalised square of the
theta integral of `(Y, Y)` at `1`, is not zero. -/
lemma exists_equalRankThetaRatio_ne_zero (μ : InfinitePlace E → ℤ) {k : ℕ}
    (hm : card m = 2 * k) (hμ : ∀ w : InfinitePlace E, k ≤ μ w) (𝔠 : SplitTameChar E μ) :
    ∃ v : PairFock E (Sum.elim (hyperbolicSigns Unit) 1) (Sum.elim (hyperbolicSigns Unit) 1),
      IsSchwartzVector v ∧ equalRankThetaRatio (hyperbolicSum Unit (stdSpace E m)) 𝔠 v ≠ 0 := by
  -- Otherwise the theta integral of `(H ^ (2 k) ⊕ Y, J⁻ ⊕ Y)`, `Y = H ⊕ J`, vanishes at every
  -- Schwartz vector and standard datum. Vanishing descends to `(J, 0)`, but there the integral of
  -- the vacuum is a volume, not zero.
  by_contra! h_zero
  have h_top : ThetaLargeVanishes 𝔠 (hyperbolicSum m (hyperbolicSum Unit (stdSpace E m)))
      ((stdSpace E m).neg.sum (hyperbolicSum Unit (stdSpace E m)))
      (sumAssoc m m ((Unit ⊕ Unit) ⊕ m)).symm :=
    thetaLargeVanishes_of_equalRankThetaRatio_eq_zero ⟨k, hm⟩ h_zero
  have h_bottom : ThetaLargeVanishes 𝔠 (stdSpace E m) (stdSpace E Empty) (sumEmpty m Empty) := by
    refine h_top.of_add_planes hμ (j := 2 * k + 1) (by simp) _ _ _ ⟨k, hm⟩ ?_ ?_ ?_ ?_
    all_goals simp +arith [hm, negCount_sumElim, negCount_one_and_neg_one]
  have h_vanish : thetaLarge (stdSpace E m) (stdSpace E Empty) 𝔠 vacVector
      (stdRowDatum (sumEmpty m Empty) 𝔠.semilocalChar 1) 1 = 0 :=
    h_bottom vacVector isSchwartzVector_vacVector 1 .one 1
  have h_value : stdRowDatum (sumEmpty m Empty) 𝔠.semilocalChar 1 0 = 1 := stdColDatum_one_one 𝔠
  rw [thetaLarge_stdSpace_empty_vacVector_one, h_value, mul_one, Complex.ofReal_eq_zero] at h_vanish
  have : SecondCountableTopology (G E (1 : Empty → ℤˣ)) := inferInstance
  exact measureReal_univ_ne_zero h_vanish

/-- The exchange identity for `(J, J, 0)`. Let `J` be positive definite of rank `2 k` and `v` a
Schwartz vector for `(H ⊕ J, H ⊕ J)`, with `H` a hyperbolic plane. There are `B` and a Schwartz `y`
for `(J, J)` such that, for each tame character `𝔠` of weight `μ`, the theta integral of `y` and the
finite datum `stdColDatum χ 1`, the function `χ⁻¹(det)` for `χ = 𝔠.semilocalChar`, is a constant `c`
times the volume of `[U(0)]`, where `B |c| ^ 2` is `L_*(k)` times the equal rank ratio
`|I(v)(1)| ^ 2 / L_*(k + 1)`. Here `I(v)` is the theta integral at `v` and `χ⁻¹(det)`, and
`L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2` for `ν = 𝔠.character` and
`S = 𝔠.ramifiedPlaces`. -/
lemma exists_thetaLarge_eq_mul_quotMeasure (μ : InfinitePlace E → ℤ) {k : ℕ} (hm : card m = 2 * k)
    (J : Space E m 1)
    {v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))}
    (hv : IsSchwartzVector v) :
    ∃ (B : ℝ) (y : PairFock E (1 : m → ℤˣ) 1), IsSchwartzVector y ∧
      ∀ 𝔠 : SplitTameChar E μ, ∃ c : ℂ,
        B * ‖c‖ ^ 2 = lValueProdInt 𝔠 k * equalRankThetaRatio (hyperbolicSum Unit J) 𝔠 v ∧
        ∀ g : G E (1 : m → ℤˣ), thetaLarge J J 𝔠 y (stdColDatum 𝔠.semilocalChar 1) g =
          c * (stdSpace E Empty).quotMeasure.real Set.univ := by
  let Z : Space E Empty 1 := stdSpace E Empty
  obtain ⟨B, y, hy, h_all⟩ := exchange_of_matches J Z μ J (emptySum Empty m) hv
    isSchwartzVector_vacVector (by simp [negCount_one_and_neg_one]) ⟨k, hm⟩
  refine ⟨B, y, hy, fun 𝔠 ↦ ?_⟩
  obtain ⟨c, hc, h_exchange⟩ := h_all 𝔠
  have h_rank : (card m - card m / 2 : ℤ) = k := by omega
  refine ⟨c, by rw [hc, h_rank], fun g ↦ ?_⟩
  let γ : AutChar E := rankTwist 𝔠.character⁻¹ m
  let f : 𝒮 (J.hom J) := localDatum J J y (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt
  have h_identity : thetaIntegral J J γ 1 f g = c * ∫ h, pairTheta Z J γ γ
      (localDatum Z J vacVector (stdColDatum 𝔠.semilocalChar 0) 𝔠.readsAt) (h, g) ∂Z.quotMeasure :=
    h_exchange (stdColDatum 𝔠.semilocalChar 1) (stdColDatum 𝔠.semilocalChar 0) (.of_discrete _)
      (areMatched_stdRowDatum_stdColDatum (emptySum Empty m) (s := 0) nofun) g
  -- The second character enters both sides as its inverse at `det g`.
  refine mul_left_cancel₀ (γ.val g.det).coe_ne_zero ?_
  calc γ.val g.det * thetaIntegral J J γ γ f g = thetaIntegral J J γ 1 f g := by
        rw [thetaIntegral, thetaIntegral, ← integral_const_mul]
        congr with h
        simp [pairTheta, pairWeil_apply, pairChar_apply, field]
    _ = γ.val g.det * (c * Z.quotMeasure.real Set.univ) := by
        rw [h_identity]
        simp [pairTheta_source_zero, stdColDatum, IsIntMatrix, invOnUnits, IsIntegralUnit, Z, γ,
          field]

/-- The exchange identity for `(J, 0, J)`. Let `J` be positive definite of rank `2 k`, and let `v`
for `(H ⊕ J, H ⊕ J)`, with `H` a hyperbolic plane, and `y` for `(J, J)` be Schwartz vectors. There
are `C` and a number `ξ` such that each tame character `𝔠` of weight `μ` has a number `c` as
follows. The volume of `[U(0)]` times `ξ` is `c` times the integral over the first `[U(J)]` of the
theta kernel of `(J, J)` with both characters `γ = ν⁻¹ υ ^ k` and datum `y` at the infinite places,
`χ⁻¹(det)` (`stdColDatum χ 1`) at `S` and the vacuum elsewhere (`localDatum`), and `C |c| ^ 2` is
`L_*(-k) = L_*(k)⁻¹` times the equal rank ratio `|I(v)(1)| ^ 2 / L_*(k + 1)`. Here
`ν = 𝔠.character`, `S = 𝔠.ramifiedPlaces`, `χ = 𝔠.semilocalChar`, `υ` is the splitting character of
the Weil data on norm-one ideles, `I(v)` is the theta integral at `v` and `χ⁻¹(det)`, and
`L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2`. -/
lemma exists_quotMeasure_mul_eq_mul_integral_pairTheta (μ : InfinitePlace E → ℤ) {k : ℕ}
    (hm : card m = 2 * k) (J : Space E m 1)
    {v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))}
    {y : PairFock E (1 : m → ℤˣ) 1} (hv : IsSchwartzVector v) (hy : IsSchwartzVector y) :
    ∃ (C : ℝ) (ξ : ℂ), ∀ 𝔠 : SplitTameChar E μ,
      let γ : AutChar E := rankTwist 𝔠.character⁻¹ m
      ∃ c : ℂ,
        C * ‖c‖ ^ 2 = lValueProdInt 𝔠 (-k) * equalRankThetaRatio (hyperbolicSum Unit J) 𝔠 v ∧
        ∀ g : G E (1 : m → ℤˣ), (stdSpace E Empty).quotMeasure.real Set.univ * ξ =
          c * ∫ h : G E (1 : m → ℤˣ), pairTheta J J γ γ
            (localDatum J J y (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt) (h, g) ∂J.quotMeasure := by
  let Z : Space E Empty 1 := stdSpace E Empty
  obtain ⟨C, x, -, h_all⟩ := exchange_of_matches J J μ Z
    (sumEmpty m Empty) hv hy (by simp [negCount_one_and_neg_one]) ⟨k, hm⟩
  -- The vector `x` lies in the Fock space `ℂ` of `(J, 0)`, and `ξ` is its value.
  refine ⟨C, θ (J.hom Z) (integrated (J.hom Z) x (J.hom Z).vacElem), fun 𝔠 ↦ ?_⟩
  obtain ⟨c, hc, h_exchange⟩ := h_all 𝔠
  have h_size :
      C * ‖c‖ ^ 2 = lValueProdInt 𝔠 (-k) * equalRankThetaRatio (hyperbolicSum Unit J) 𝔠 v := by
    simpa [hm] using hc
  refine ⟨c, h_size, fun g ↦ ?_⟩
  let γ : AutChar E := rankTwist 𝔠.character⁻¹ m
  let Φ : Matrix Empty m (LocProd 𝔠.ramifiedPlaces) → ℂ :=
    stdRowDatum (sumEmpty m Empty) 𝔠.semilocalChar 1
  let Ψ : Matrix m m (LocProd 𝔠.ramifiedPlaces) → ℂ := stdColDatum 𝔠.semilocalChar 1
  have h_locally_const : IsLocallyConstant Ψ :=
    (stdColDatum_mem_schwartzBruhat 𝔠.semilocalChar .one).1
  have h_matched : AreMatched SemilocalField.O (sumEmpty m Empty) 𝔠.semilocalChar Φ Ψ :=
    areMatched_stdRowDatum_stdColDatum (sumEmpty m Empty) .one
  have h_identity : thetaIntegral J Z γ 1 (localDatum J Z x Φ 𝔠.readsAt) g =
      c * ∫ h : G E (1 : m → ℤˣ), pairTheta J J γ γ (localDatum J J y Ψ 𝔠.readsAt) (h, g)
        ∂J.quotMeasure :=
    h_exchange Φ Ψ h_locally_const h_matched g
  -- On the zero space the theta kernel only reads `Φ 0`, which is `1`.
  have h_value : Φ 0 = 1 := stdColDatum_one_one 𝔠
  simpa [thetaIntegral, pairTheta_target_zero, Z, h_value] using h_identity

/-- The exchange identity used twice. Let `J` be positive definite of rank `2 k` and `v` a Schwartz
vector for `(H ⊕ J, H ⊕ J)`, with `H` a hyperbolic plane. As `𝔠` runs through the tame characters of
weight `μ`, the square of the equal rank ratio `|I(v)(1)| ^ 2 / L_*(k + 1)` is one number `D`. Here
`I(v)` is the theta integral `thetaLarge` with real part `v` and the function `χ⁻¹(det)` at the
ramified places, `χ = 𝔠.semilocalChar`, and `L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i,
ν)| ^ 2` for `ν = 𝔠.character` and `S = 𝔠.ramifiedPlaces`. -/
lemma exists_equalRankThetaRatio_sq_eq (μ : InfinitePlace E → ℤ) {k : ℕ} (hm : card m = 2 * k)
    (J : Space E m 1)
    {v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))}
    (hv : IsSchwartzVector v) :
    ∃ D : ℝ, ∀ 𝔠 : SplitTameChar E μ, equalRankThetaRatio (hyperbolicSum Unit J) 𝔠 v ^ 2 = D := by
  let ratio (𝔠 : SplitTameChar E μ) : ℝ := equalRankThetaRatio (hyperbolicSum Unit J) 𝔠 v
  let vol : ℝ := (stdSpace E Empty).quotMeasure.real Set.univ
  have : SecondCountableTopology (G E (1 : Empty → ℤˣ)) := inferInstance
  have h_vol : (vol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 measureReal_univ_ne_zero
  obtain ⟨B, y, hy, h_exch₁⟩ := exists_thetaLarge_eq_mul_quotMeasure μ hm J hv
  obtain ⟨C, ξ, h_exch₂⟩ := exists_quotMeasure_mul_eq_mul_integral_pairTheta μ hm J hv hy
  refine ⟨B * C * ‖ξ‖ ^ 2, fun 𝔠 ↦ ?_⟩
  -- Both identities concern the theta kernel of `f`, integrated once over each group.
  let γ : AutChar E := rankTwist 𝔠.character⁻¹ m
  let f : 𝒮 (J.hom J) := localDatum J J y (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt
  obtain ⟨c₁, hc₁, h_target⟩ : ∃ c₁ : ℂ, B * ‖c₁‖ ^ 2 = lValueProdInt 𝔠 k * ratio 𝔠 ∧
      ∀ g : G E 1, thetaLarge J J 𝔠 y (stdColDatum 𝔠.semilocalChar 1) g = c₁ * vol := h_exch₁ 𝔠
  obtain ⟨c₂, hc₂, h_source⟩ : ∃ c₂ : ℂ, C * ‖c₂‖ ^ 2 = lValueProdInt 𝔠 (-k) * ratio 𝔠 ∧
      ∀ g : G E 1, vol * ξ = c₂ * ∫ h, pairTheta J J γ γ f (h, g) ∂J.quotMeasure := h_exch₂ 𝔠
  have h_mean : vol * ξ = c₂ * (c₁ * vol) := eq_mul_of_integral_pairTheta J γ f h_target h_source
  have h_prod : ξ = c₂ * c₁ := mul_left_cancel₀ h_vol (by linear_combination h_mean)
  have h_inverse : lValueProdInt 𝔠 k * lValueProdInt 𝔠 (-k) = 1 := by
    simp [lValueProdInt_natCast, lValueProdInt_neg_natCast, (lValueProd_pos 𝔠 k).ne']
  calc ratio 𝔠 ^ 2 = (lValueProdInt 𝔠 k * ratio 𝔠) * (lValueProdInt 𝔠 (-k) * ratio 𝔠) := by
        rw [mul_mul_mul_comm, h_inverse, one_mul, sq]
    _ = B * C * ‖ξ‖ ^ 2 := by
        simp only [ratio, ← hc₁, ← hc₂, h_prod, norm_mul]
        ring

/-- The value on the first floor. Let `J` be the standard positive definite space of rank `2 k` and
`k ≤ μ` at every infinite place. Some Schwartz vector `v` for `(H ⊕ J, H ⊕ J)` has an equal rank
ratio that is one number `C ≠ 0` for all tame characters of weight `μ`. -/
lemma exists_equalRankThetaRatio_const_ne_zero (μ : InfinitePlace E → ℤ) {k : ℕ}
    (hm : card m = 2 * k) (hμ : ∀ w : InfinitePlace E, k ≤ μ w) :
    ∃ v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) 1),
      IsSchwartzVector v ∧ ∃ C ≠ (0 : ℝ),
        ∀ 𝔠 : SplitTameChar E μ, equalRankThetaRatio (hyperbolicSum Unit (stdSpace E m)) 𝔠 v =
          C := by
  obtain h_empty | ⟨⟨𝔠₀⟩⟩ := isEmpty_or_nonempty (SplitTameChar E μ)
  · exact ⟨vacVector, isSchwartzVector_vacVector, 1, one_ne_zero, h_empty.elim⟩
  obtain ⟨v, hv, h_ne⟩ := exists_equalRankThetaRatio_ne_zero μ hm hμ 𝔠₀
  -- The ratio of `v` is nonnegative and has constant square, so it is a nonzero constant.
  obtain ⟨D, h_sq⟩ := exists_equalRankThetaRatio_sq_eq μ hm _ hv
  have h_nonneg (𝔠 : SplitTameChar E μ) :
      0 ≤ equalRankThetaRatio (hyperbolicSum Unit (stdSpace E m)) 𝔠 v :=
    div_nonneg (sq_nonneg _) (lValueProdInt_pos 𝔠 _).le
  refine ⟨v, hv, _, h_ne, fun 𝔠 ↦ (sq_eq_sq₀ (h_nonneg 𝔠) (h_nonneg 𝔠₀)).1 ?_⟩
  rw [h_sq, h_sq]

/-- Adding a plane. Let `W` have even rank and let `A` be an adapted splitting `W' = W ⊕ H` with `H`
a hyperbolic plane (its frames are orthonormal at the infinite and integral at the finite places).
Each Schwartz vector `v` for `(W, W)` has a Schwartz vector `v'` for `(W', W')` whose equal rank
ratio is `C` times the ratio `|I(v)(1)| ^ 2 / L_*(rk W / 2)` of `v`. The constant `C > 0` is the
same for all tame characters `𝔠` of weight `μ`. Here `I(v)` is the theta integral `thetaLarge` with
real part `v` and the function `χ⁻¹(det)` at the ramified places, `χ = 𝔠.semilocalChar`, and
`L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2` for `ν = 𝔠.character` and
`S = 𝔠.ramifiedPlaces`. -/
lemma exists_equalRankThetaRatio_add_plane {W : Space E n s} (μ : InfinitePlace E → ℤ)
    {n' : Type} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}
    {W' : Space E n' s'} (A : W'.Splitting W Unit) [IsBaseAdapted A] (h_even : 2 ∣ card n)
    {v : PairFock E s s} (hv : IsSchwartzVector v) :
    ∃ v' : PairFock E s' s', IsSchwartzVector v' ∧ ∃ C > (0 : ℝ), ∀ 𝔠 : SplitTameChar E μ,
      equalRankThetaRatio W' 𝔠 v' = C * equalRankThetaRatio W 𝔠 v := by
  -- Choose `v'` whose cone integral has the theta integrals of `v`. On `W'` the theta integral is
  -- constant, so it equals its constant term.
  obtain ⟨d, hd⟩ : ∃ d : ℕ, card n = 2 * d := exists_eq_mul_right_of_dvd h_even
  have hd' : card n' = 2 * (d + 1) := by simp [A.card_eq, hd, mul_add, add_comm]
  obtain ⟨C, hC, h_plane⟩ := exists_planeConstantTerm_eq_thetaLarge_cone A A (emptySum Empty n')
    (emptySum Empty n) h_even μ (z := d) (by omega)
  obtain ⟨v', hv', h_cone⟩ :=
    exists_thetaLarge_cone_eq A A μ (emptySum Empty n) h_even (z := d + 1) (by positivity) hv
  refine ⟨v', hv', C ^ 2, by positivity, fun 𝔠 ↦ ?_⟩
  obtain ⟨κ, hκ, h_all⟩ := h_plane 𝔠
  have h_term : planeConstantTerm 𝔠 W' A (emptySum Empty n') v' 0 1 1 =
      κ * thetaLarge W W 𝔠 (cone A A μ (d + 1) v')
        (stdRowDatum (emptySum Empty n) 𝔠.semilocalChar 0) 1 :=
    h_all v' hv' 0 nofun 1 1 (.inl rfl)
  have h_const (g : G E s') : thetaLarge W' W' 𝔠 v' (stdColDatum 𝔠.semilocalChar 1) g =
      thetaLarge W' W' 𝔠 v' (stdColDatum 𝔠.semilocalChar 1) 1 :=
    thetaLarge_eq_apply_one_of_even_rank A 𝔠 ⟨d + 1, hd'⟩ hv' g
  -- With no extra rows, `stdRowDatum (emptySum Empty n) 𝔠.semilocalChar 0` unfolds to
  -- `stdColDatum 𝔠.semilocalChar 1`.
  have h_value : thetaLarge W' W' 𝔠 v' (stdColDatum 𝔠.semilocalChar 1) 1 =
      κ * thetaLarge W W 𝔠 v (stdColDatum 𝔠.semilocalChar 1) 1 := calc
    _ = ∫ q, thetaLarge W' W' 𝔠 v' (stdColDatum 𝔠.semilocalChar 1)
          (lineRadical A q * A.levi (Matrix.GeneralLinearGroup.scalar Unit 1, 1))
          ∂radicalMeasure := by
        simp_rw [h_const (_ * _)]
        simp
    _ = κ * thetaLarge W W 𝔠 (cone A A μ (d + 1) v')
          (stdRowDatum (emptySum Empty n) 𝔠.semilocalChar 0) 1 := h_term
    _ = κ * thetaLarge W W 𝔠 v (stdRowDatum (emptySum Empty n) 𝔠.semilocalChar 0) 1 := by
        rw [h_cone]
  have h_sharp : lSharp 𝔠 (d + 1) ≠ 0 := (lSharp_pos 𝔠 (by simp)).ne'
  rw [equalRankThetaRatio, equalRankThetaRatio, h_value, norm_mul, hκ,
    show (card n / 2 : ℤ) = d by omega, show (card n' / 2 : ℤ) = d + 1 by omega, lValueProdInt_succ]
  field_simp

/-- The value of the equal rank ratio. Let `rk W = 2 k + 2 q`, where `q` is the number of negative
signs of `W`, and `k ≤ μ` at every infinite place. There are a Schwartz vector (all Fock moments
finite) `v` for `(H ⊕ W, H ⊕ W)`, with `H` a hyperbolic plane, and `C ≠ 0` such that
`|I(v)(1)| ^ 2 / L_*(rk W / 2 + 1) = C` for every tame character `𝔠` of weight `μ`. Here `I(v)` is
the theta integral `thetaLarge` with real part `v` and the function `χ⁻¹(det)` at the ramified
places, `χ = 𝔠.semilocalChar`, and `L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2`
for `ν = 𝔠.character` and `S = 𝔠.ramifiedPlaces`. -/
lemma exists_equalRankThetaRatio_eq_const (W : Space E n s) (μ : InfinitePlace E → ℤ) (k : ℕ)
    (h_rank : card n = 2 * k + 2 * negCount s) (hμ : ∀ w : InfinitePlace E, k ≤ μ w) :
    ∃ v : PairFock E (Sum.elim (hyperbolicSigns Unit) s) (Sum.elim (hyperbolicSigns Unit) s),
      IsSchwartzVector v ∧ ∃ C ≠ (0 : ℝ),
        ∀ 𝔠 : SplitTameChar E μ, equalRankThetaRatio (hyperbolicSum Unit W) 𝔠 v = C := by
  -- The space `H ⊕ W` has the signs of `E ^ (2 k) ⊕ H ^ (q + 1)`: climb from the first floor.
  have h_even : 2 ∣ card ((Unit ⊕ Unit) ⊕ n) := ⟨1 + k + negCount s, by simp +arith [h_rank]⟩
  induction hq : negCount s generalizing n with
  | zero =>
    obtain rfl : s = 1 := funext fun i ↦ (Int.units_eq_one_or (s i)).resolve_right fun h ↦
      (card_eq_zero_iff.1 hq).false ⟨i, h⟩
    obtain ⟨v, hv, C, hC, h_first⟩ :=
      exists_equalRankThetaRatio_const_ne_zero μ (m := n) (by rw [h_rank, hq]; rfl) hμ
    refine ⟨v, hv, C, hC, fun 𝔠 ↦ ?_⟩
    rw [equalRankThetaRatio_eq_of_signs_eq (removePlanes Unit (stdSpace E n)) _ h_even 𝔠 hv,
      h_first]
  | succ q ih =>
    let W₀ := hyperbolicSum (Fin q) (stdSpace E (Fin (2 * k)))
    have h_neg : negCount (Sum.elim (hyperbolicSigns (Fin q)) (1 : Fin (2 * k) → ℤˣ)) = q := by
      simp [negCount_sumElim, negCount_one_and_neg_one]
    have h_even₀ : 2 ∣ card ((Unit ⊕ Unit) ⊕ (Fin q ⊕ Fin q) ⊕ Fin (2 * k)) :=
      ⟨1 + k + q, by simp +arith⟩
    obtain ⟨v, hv, C, hC, h_below⟩ := ih W₀ (by simp +arith [h_neg]) h_even₀ h_neg
    -- Add a plane to `H ⊕ W₀` so that the new space `Y` has the signs of `H ⊕ W`.
    obtain ⟨Y, A, _⟩ : ∃ (Y : Space E ((Unit ⊕ Unit) ⊕ n) (Sum.elim (hyperbolicSigns Unit) s))
        (A : Y.Splitting (hyperbolicSum Unit W₀) Unit), IsBaseAdapted A :=
      exists_isBaseAdapted Unit _ _ (by simp +arith [h_rank, hq])
        (by simp +arith [hq, negCount_sumElim, negCount_one_and_neg_one])
    obtain ⟨v', hv', C', hC', h_up⟩ := exists_equalRankThetaRatio_add_plane μ A h_even₀ hv
    refine ⟨v', hv', C' * C, mul_ne_zero hC'.ne' hC, fun 𝔠 ↦ ?_⟩
    rw [equalRankThetaRatio_eq_of_signs_eq A _ h_even 𝔠 hv', h_up, h_below]

end EqualRankValue

/-!
## The exchange theorem for data modulo an ideal

`New.Exchange.exchange_theorem` exchanges a theta integral over `[U(V)]` for one over `[U(V')]`, for
finite data given by functions on matrices over `O_E / 𝔪`. It is deduced from
`New.Exchange.exchange_of_matches`, the same exchange for data on the completions at the primes of
`𝔪`, and the value `New.Exchange.exists_equalRankThetaRatio_eq_const`.
-/

section ExchangeTheorem

open _root_.GRHReadable.RingHom _root_.RingHom _root_.Fintype _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Modulus _root_.IsLinearMap

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ}
  (W : Space E n s) (V : Space E a t) (V' : Space E b t')

/-- Let `W`, `V`, `V'` have ranks `|n| = |b| + |a|` (split by `σ`), `|a| = |b| + 2e` and `|b|`. Let
`W` have as many negative signs `q` as `V` and `V'` together, with `2q + 2 ≤ |n|`. Let the weights
satisfy `|n| ≤ 2 μ + 2q`, and let `v` be a real Schwartz vector for `(V', W)`. There are `C` and a
Schwartz `x` for `(W, V)` such that every character `ν` of `[U(1)]` of weight `μ` that is tame for
`(𝔪, χ)` (ramified exactly at the primes of `𝔪`, with residue character `χ`) has some `c ≠ 0` with
(a) and (b). (a) `‖c‖²` is `C` times `lValueProd 𝔪.places ν e`, a power of the norm of the primes of
`𝔪` times the product of the squares of the partial L-values `|L^S(z, ν)|` for `z = 1, …, e`, with
`S` the primes of `𝔪`; so `C > 0` as soon as such a `ν` exists. (b) For all matched functions `Φ`,
`Ψ` modulo `𝔪`, the theta integral of `(x, Φ)` over `[U(V)]` is `c` times that of `(v, Ψ)` over
`[U(V')]`, as functions on `U(W)`. The left side has the characters `γ` and `1`, the right side `γ`
and `γ`, with `γ = rankTwist ν⁻¹ n = ν⁻¹ υ ^ (|n| / 2)`. -/
lemma exchange_theorem (σ : b ⊕ a ≃ n) (h_signs : negCount s = negCount t + negCount t') {e : ℕ}
    (h_rank : card a = card b + 2 * e) (h_few_neg : 2 * negCount s + 2 ≤ card n)
    {μ : NumberField.InfinitePlace E → ℤ}
    (hμ : ∀ τ : NumberField.InfinitePlace E, card n ≤ 2 * μ τ + 2 * negCount s)
    {v : Fock.fockSpace (realSigns E (homSigns t' s))} (hv : IsSchwartzVector v) :
    ∃ (C : ℝ) (x : Fock.fockSpace (realSigns E (homSigns s t))),
      IsSchwartzVector x ∧
      ∀ (𝔪 : Modulus E) (ν : AutChar E) (χ : MulChar 𝔪.ResidueRing ℂ), IsTameFor 𝔪 ν μ χ →
        let γ : AutChar E := rankTwist ν⁻¹ n
        ∃ c ≠ (0 : ℂ),
          -- (a) the size of the constant
          ‖c‖ ^ 2 = C * lValueProd 𝔪.places ν e ∧
          -- (b) the exchange of the two theta integrals on matched functions modulo `𝔪`
          ∀ (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (Ψ : Matrix n b 𝔪.ResidueRing → ℂ),
            AreMatched ⊤ σ χ Φ Ψ →
            ∀ g : G E s,
            thetaIntegral W V γ 1 (modDatum W V 𝔪 Φ x) g =
              c *
                ∫ h : G E t', pairTheta V' W γ γ (modDatum V' W 𝔪 Ψ v) (h, g) ∂V'.quotMeasure := by
  -- Lift matched functions modulo `𝔪` to the completions at its primes and apply
  -- `exchange_of_matches`, at a `z` whose equal rank ratio is a nonzero constant.
  have h_card : card n = 2 * card b + 2 * e := by
    rw [← card_congr σ, card_sum, h_rank]
    ring
  have h_weight (w : NumberField.InfinitePlace E) : (card n / 2 - negCount s : ℕ) ≤ μ w := by
    have h_bound : (card n : ℤ) ≤ 2 * μ w + 2 * negCount s := hμ w
    omega
  obtain ⟨z, hz, C₀, hC₀, h_value⟩ :
      ∃ z : PairFock E (Sum.elim (hyperbolicSigns Unit) s) (Sum.elim (hyperbolicSigns Unit) s),
        IsSchwartzVector z ∧ ∃ C₀ ≠ (0 : ℝ),
          ∀ 𝔠 : SplitTameChar E μ, equalRankThetaRatio (hyperbolicSum Unit W) 𝔠 z = C₀ :=
    exists_equalRankThetaRatio_eq_const W μ (card n / 2 - negCount s) (by omega) h_weight
  obtain ⟨C, x, hx, h_core⟩ := exchange_of_matches W V' μ V σ hz hv h_signs (by omega)
  refine ⟨C₀ / C, x, hx, fun 𝔪 ν χ ⟨h_ne, ψ, hν, h_ram, hχ⟩ ↦ ?_⟩
  -- the tame character ramified at the primes of `𝔪`
  have h_places : 𝔪.places.toFinite.toFinset = 𝔪.places := 𝔪.places.toFinite.coe_toFinset
  let 𝔠 : SplitTameChar E μ :=
    { character := ν, tamePart := ψ, hasWeight := hν, ramifiedPlaces := 𝔪.places.toFinite.toFinset
      nonempty := 𝔪.places.toFinite.toFinset_nonempty.2 (Set.nonempty_coe_sort.1 h_ne)
      star_notMem := fun w hw hw' ↦ 𝔪.not_le_star w (h_places.le hw) (h_places.le hw')
      ne_one_iff := by simpa using h_ram
      weight_pos := fun w ↦ by linarith [hμ w] }
  obtain ⟨c, hc, h_exch⟩ := h_core 𝔠
  -- the size of `c`: the right side below is not zero, so neither `C` nor `c` is
  have hL : lValueProdInt 𝔠 e = lValueProd 𝔪.places ν e := by
    rw [lValueProdInt_natCast]
    exact congrArg (fun S : Set (FinPlace E) ↦ lValueProd S ν e) h_places
  replace hc : C * ‖c‖ ^ 2 = lValueProd 𝔪.places ν e * C₀ := by
    rw [hc, show (card a - card n / 2 : ℤ) = e by omega, hL, h_value]
  have hL_ne : lValueProd 𝔪.places ν e ≠ 0 := hL.symm.trans_ne (lValueProdInt_pos 𝔠 e).ne'
  obtain ⟨hC, hc_ne⟩ : C ≠ 0 ∧ c ≠ 0 := by simpa using hc.trans_ne (mul_ne_zero hL_ne hC₀)
  have h_size : ‖c‖ ^ 2 = C₀ / C * lValueProd 𝔪.places ν e := by
    field_simp
    linear_combination hc
  refine ⟨c, hc_ne, h_size, fun Φ Ψ h_matched ↦ ?_⟩
  -- matched functions modulo `𝔪` give the same data as matched functions on the completions
  obtain ⟨Φ', Ψ', h_locally_const, h_matched', hΦ, hΨ⟩ :
      ∃ (Φ' : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ)
        (Ψ' : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
        IsLocallyConstant Ψ' ∧ AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ' Ψ' ∧
        (∀ x, modDatum W V 𝔪 Φ x = localDatum W V x Φ' 𝔠.readsAt) ∧
        ∀ v, modDatum V' W 𝔪 Ψ v = localDatum V' W v Ψ' 𝔠.readsAt :=
    exists_areMatched_modDatum_eq W V V' σ 𝔪 𝔠 h_places (by rwa [hχ] at h_matched)
  rw [hΦ, hΨ]
  exact h_exch Φ' Ψ' h_locally_const h_matched'

/-- Let `W`, `V`, `V'` have ranks `|n| = |b| + |a|` (split by `σ`), `|a| = |b| + 2e`, `|b|`. Let `W`
have as many negative signs `q` as `V` and `V'` together, with `2q + 2 ≤ |n| ≤ 2 μ + 2q`, and let
`v` be a real Schwartz vector for `(V', W)`. There are `C > 0` and a Schwartz vector `x` for
`(W, V)`, chosen before `𝔪` and `ν`, such that every character `ν` of `[U(1)]` of weight `μ` that is
tame for `(𝔪, χ)` has a number `c` as follows. Its size is `‖c‖² = C * lValueProd 𝔪.places ν e ≠ 0`.
For all `α`, `α'` such that the characters `α.spaceChar |a|` of `V` and `α'.spaceChar |b|` of `V'`
have product inverse to the base change `x ↦ ν (x / x̄)`, and all matched functions `Φ`, `Ψ` modulo
`𝔪`, the theta integral of `(x, Φ)` over `[U(V)]` is `c` times that of `(v, Ψ)` over `[U(V')]`, as
functions on `U(W)`. The character of `W` is `rankTwist ν⁻¹ n = ν⁻¹ υ ^ (|n| / 2)`, and `modDatum`
puts a function modulo `𝔪` at the primes of `𝔪` and the vacuum at the other finite places. -/
theorem exchange_identity (σ : b ⊕ a ≃ n) (h_signs : negCount s = negCount t + negCount t')
    {e : ℕ} (h_rank : card a = card b + 2 * e) (h_few_neg : 2 * negCount s + 2 ≤ card n)
    {μ : NumberField.InfinitePlace E → ℤ}
    (hμ : ∀ τ : NumberField.InfinitePlace E, card n ≤ 2 * μ τ + 2 * negCount s)
    {v : PairFock E t' s} (hv : IsSchwartzVector v) :
    ∃ C : ℝ, 0 < C ∧ ∃ x : PairFock E s t, IsSchwartzVector x ∧
      ∀ (𝔪 : Modulus E) (ν : AutChar E) (χ : MulChar 𝔪.ResidueRing ℂ), IsTameFor 𝔪 ν μ χ →
      ∃ c : ℂ,
        ‖c‖ ^ 2 = C * lValueProd 𝔪.places ν e ∧
        C * lValueProd 𝔪.places ν e ≠ 0 ∧
        ∀ α α' : AutChar E,
          α.spaceChar (card a) * α'.spaceChar (card b) = ν.baseChange⁻¹ →
          ∀ (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (Ψ : Matrix n b 𝔪.ResidueRing → ℂ),
            AreMatched ⊤ σ χ Φ Ψ →
            ∀ g : G E s,
              thetaIntegral W V (rankTwist ν⁻¹ n) α (modDatum W V 𝔪 Φ x) g =
                c * ∫ h : G E t',
                  pairTheta V' W α' (rankTwist ν⁻¹ n) (modDatum V' W 𝔪 Ψ v) (h, g)
                  ∂V'.quotMeasure := by
  -- `exchange_theorem` is the case `α = 1`, `α' = rankTwist ν⁻¹ n`; other splitting characters
  -- multiply both sides by the same factor `α (det g)⁻¹`.
  obtain ⟨C, x, hx, h_exch⟩ := exchange_theorem W V V' σ h_signs h_rank h_few_neg hμ hv
  obtain hC | hC := le_or_gt C 0
  · -- If `C ≤ 0` there is no pair `(𝔪, ν)`: `‖c‖ ^ 2 > 0`, but `C` times the `L`-values is `≤ 0`.
    refine ⟨1, one_pos, x, hx, fun 𝔪 ν χ h_tame ↦ ?_⟩
    obtain ⟨c, hc, h_size, -⟩ := h_exch 𝔪 ν χ h_tame
    have h_L : 0 ≤ lValueProd 𝔪.places ν e := by
      unfold lValueProd
      positivity
    nlinarith [norm_pos_iff.mpr hc]
  refine ⟨C, hC, x, hx, fun 𝔪 ν χ h_tame ↦ ?_⟩
  obtain ⟨c, hc, h_size, h_base⟩ := h_exch 𝔪 ν χ h_tame
  refine ⟨c, h_size, by simp [← h_size, hc], fun α α' h_prod Φ Ψ h_matched g ↦ ?_⟩
  set γ : AutChar E := rankTwist ν⁻¹ n
  have h_card : card n = card a + card b := by rw [add_comm, ← card_sum, card_congr σ]
  -- The splitting characters determine `α * α' = γ`.
  have h_char : α * α' = γ :=
    (spaceChar_mul_spaceChar_eq_iff h_card ⟨card b + e, by omega⟩).1 h_prod
  have h_char' : γ * α⁻¹ = α' := by rw [← h_char, mul_inv_cancel_comm]
  -- The twist law on both kernels, with the factor `d = α (det g)⁻¹`.
  let d : ℂ := (α.val g.det : ℂ)⁻¹
  have h_left (h : G E t) : pairTheta W V γ α (modDatum W V 𝔪 Φ x) (g, h) =
      d * pairTheta W V γ 1 (modDatum W V 𝔪 Φ x) (g, h) := by
    simpa using pairTheta_twist W V γ 1 1 α (modDatum W V 𝔪 Φ x) g h
  have h_right (h : G E t') : pairTheta V' W α' γ (modDatum V' W 𝔪 Ψ v) (h, g) =
      d * pairTheta V' W γ γ (modDatum V' W 𝔪 Ψ v) (h, g) := by
    simpa [h_char', circleChar_inv_apply] using
      pairTheta_twist V' W γ γ α⁻¹ 1 (modDatum V' W 𝔪 Ψ v) h g
  calc thetaIntegral W V γ α (modDatum W V 𝔪 Φ x) g
      = d * thetaIntegral W V γ 1 (modDatum W V 𝔪 Φ x) g := by
        simp only [thetaIntegral, h_left, MeasureTheory.integral_const_mul]
    _ = c * ∫ h : G E t', pairTheta V' W α' γ (modDatum V' W 𝔪 Ψ v) (h, g) ∂V'.quotMeasure := by
        simp only [h_base Φ Ψ h_matched g, h_right, MeasureTheory.integral_const_mul, mul_left_comm]

end ExchangeTheorem

end New.Exchange

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.Determinant.Exchange.ExplicitMatching
attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGAscConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGDescConv _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.sigmaFinite_G₁ _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.PlaceData.floorMeasure_top _root_.GRHReadable.New.Floors.PlaceData.quotientMeasureFrom _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Explicit real data: the exchange identity for a definite space with determinant data

`New.Rows.exists_stdClassSum_eq_mul_integral_modKernel` follows from the identity
`New.Exchange.exchange_identity` for the positive definite standard space `I_a` of rank `card a`,
with the real data made explicit as products of determinants.

Its archimedean step, `New.Rows.exists_mul_apply_eq_apply_matchedPoly`, takes an identity between
functionals on two Fock spaces that holds for one polynomial and its translates, and moves it to
explicit products of determinants.

## Main definitions and results

* `New.Rows.matchedPoly`: the explicit polynomial for the pair of signs on `b` and on `n`.
* `New.Rows.realPairWeil_stackedDetProd`, `New.Rows.realPairWeil_matchedPoly`: the laws of
  `New.Rows.stackedDetProd` and `New.Rows.matchedPoly` under the real Weil representation
  `New.realPairWeil`.
* `New.Rows.exists_mul_apply_eq_apply_matchedPoly`: the matching of `New.Rows.stackedDetProd` with
  `New.Rows.matchedPoly`.
* `New.Rows.exists_stdClassSum_eq_mul_integral_modKernel`: a multiple, possibly zero, of the class
  sum equals a non-zero multiple of the integral over the group of the complementary space.
* `New.Rows.exists_mul_stdClassSum_eq_integral_modKernel`: the same identity divided by its non-zero
  constant, with the characters absorbed into the kernels and a free character for `I_a`.

Notions from other files:
* `New.GInf`: The archimedean unitary group G_∞ for signs s: one copy of the complex unitary group
  U(diag s) for each infinite place of E.
* `New.PairFock`, `New.Fock.polyVector`, `New.realPairWeil`: the Fock space of a pair of signs, the
  vector in it attached to a polynomial, and the real Weil representation of the pair on it.
* `New.Rows.stackedDetProd`: The product over τ and k of the determinants of M_{τk} stacked over the
  variable matrix x_τ (`New.Rows.stackedDet`), columns ordered by e.
* `New.AreMatched`: Φ lives on the rows `a` of k⁻¹ and Ψ on the columns `b` of k, for k in GL_n(O),
  and there the values differ by the factor χ(det k). Here the subring O is always `⊤`.
* `New.Exchange.lValueProd`: The number (∏_{w ∈ S} Nw)^(e²) · ∏_{z=1}^{e} |L^S(z, ν)|², for a
  natural number e.

## Relation to the literature

A multiple of a theta kernel summed over a definite unitary group equals a kernel integrated over a
unitary group of no larger rank, with explicit determinant polynomials on both sides. The size of
the multiple is given by Hecke L-values and the conductor up to one fixed factor, which may be zero.
The first term identity between theta integrals of complementary spaces and the harmonic polynomials
given by determinants are known in the literature. Related work: Gan–Qiu–Takeda, The regularized
Siegel–Weil formula, 2014 (after Kudla–Rallis, 1994; Ichino, 2004); Kashiwara–Vergne, On the
Segal–Shale–Weil representations and harmonic polynomials, 1978; Böcherer–Schulze-Pillot, Siegel
modular forms and theta series attached to quaternion algebras, 1991.
-/

noncomputable section

/-!
## Archimedean step for products of determinants in Fock space

Let the pair be U(signs on `n`) × U(`a`). As seen by functionals invariant under U(`a`), a mean over
a circle in the torus removes all variables but one square block, and averaging over U(`a`)
(`New.exists_forall_eq_mul_map_det_pow`) leaves a multiple of the product of determinants for the
standard frame `(1 0)`. Polarisation passes from the unitary translates of that frame to all
matrices, since the products of determinants lie in a module that is irreducible under the unitary
group (`New.exists_pairedDetProd_eq_sum_unitary`).
-/

section RealMatching

namespace New.Rows

open _root_.NumberField _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.Sum _root_.GRHReadable.New.Fock _root_.Fintype _root_.GRHReadable.Function _root_.Function _root_.Real _root_.ComplexOrder

variable {E n m a b p l : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [Fintype a] [DecidableEq a] [Fintype b] [Fintype p] [DecidableEq p] [Fintype l]
  [DecidableEq l]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `γ τ = card l - card (ι τ)` and let `y` lie in `PairFock`, the Fock space of the pair
U(signs on `n`) × U(`a`), on which `(x, u)` acts by the real Weil representation `realPairWeil γ 0`,
twisted by `∏_τ (det u_τ) ^ γ τ` and not by `det x`.

For `|z| = 1`, `frameTorus E e z` is the diagonal point of U(`m`) with entries `z⁻²` on `p` and
`z⁻¹` on `a`, put by `posBlockEmb j` in the positive block, and `diagTorus 1 t` is the diagonal
matrix with entries `t`. The vector `Ω z` is `y` moved by the pair of this point and the scalar
`z⁻¹` in U(`a`), times `z⁻¹ ^ (card a * ∑ τ, card (ι τ))`. There is a number `κ` such that, for
every functional `ℓ` invariant under U(`a`), the mean of `ℓ (Ω z)` over the circle is `κ` times `ℓ`
at the Fock vector (`posFockVector`) of `stackedDetProd e` for the standard frame. -/
lemma exists_mul_eq_circle_mean (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)] {γ : InfinitePlace E → ℤ}
    (hγ : γ = fun τ : InfinitePlace E ↦ (Fintype.card l - Fintype.card (ι τ) : ℤ))
    (y : PairFock E (blockSigns j) (1 : a → ℤˣ))
    {Ω : Circle → PairFock E (blockSigns j) (1 : a → ℤˣ)}
    (hΩ : ∀ z : Circle, Ω z = (z⁻¹ : ℂ) ^ (card a * ∑ τ : InfinitePlace E, card (ι τ)) •
      realPairWeil γ 0 (posBlockEmb j (frameTorus E e z),
        fun _ : InfinitePlace E ↦ diagTorus 1 (const a z⁻¹)) y) :
    ∃ κ : ℂ, ∀ ℓ : PairFock E (blockSigns j) (1 : a → ℤˣ) →L[ℂ] ℂ,
      (∀ (u : GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns j) (1 : a → ℤˣ)),
        ℓ (realPairWeil γ 0 (1, u) w) = ℓ w) →
      κ * ℓ (posFockVector j
          (stackedDetProd e fun (τ : InfinitePlace E) (_ : ι τ) ↦ standardFrame e)) =
        (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π, ℓ (Ω (Circle.exp θ)) := by
  -- `orbit y` is `Ω`, with the scalar written through determinants; `mean y ℓ` is the right side.
  let η (τ : InfinitePlace E) (_ : ι τ) : Matrix p m ℂ := standardFrame e
  let orbit (y : PairFock E (blockSigns j) (1 : a → ℤˣ)) (z : Circle) :
      PairFock E (blockSigns j) 1 :=
    (∏ τ : InfinitePlace E, (diagTorus 1 (const a z⁻¹) : Matrix a a ℂ).det ^ card (ι τ)) •
      realPairWeil γ 0 (posBlockEmb j (frameTorus E e z), fun _ ↦ diagTorus 1 (const a z⁻¹)) y
  obtain rfl : Ω = orbit y := by
    funext z
    simp [hΩ, orbit, diagTorus, pow_mul, prod_pow_eq_pow_sum]
  let cols : a → n := j ∘ inl ∘ e ∘ inr
  let mean (y : PairFock E (blockSigns j) 1)
      (ℓ : {ℓ : PairFock E (blockSigns j) 1 →L[ℂ] ℂ //
        ∀ u w, ℓ (realPairWeil γ 0 (1, u) w) = ℓ w}) : ℂ :=
    (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π, ℓ.val (orbit y (Circle.exp θ))
  suffices h_mem : mean y ∈
      Set.range fun κ : ℂ ↦ κ • fun ℓ ↦ ℓ.val (posFockVector j (stackedDetProd e η)) by
    exact h_mem.imp fun κ hκ ℓ hℓ ↦ congrFun hκ ⟨ℓ, hℓ⟩
  -- A line of functions of `ℓ` is closed and `mean` is continuous, so it is enough to treat Fock
  -- vectors of polynomials.
  have h_cont := continuous_posBlockEmb (E := E) j
  have h_cont_torus : Continuous (frameTorus E e) := by fun_prop [frameTorus]
  refine isClosed_property denseRange_polyVector
    ((isClosedMap_smul_left _).isClosed_range.preimage_of_continuous (f := mean)) (fun P ↦ ?_) y
  -- `P₀` is `P` with variables outside the columns `cols` set to zero. Averaged over U(`a`) with
  -- the weight `∏ τ, det (u τ) ^ (-card (ι τ))`, it is `κ` times `∏ τ, det ^ card (ι τ)`.
  let P₀ : MvPolynomial (InfinitePlace E × a × a) ℂ :=
    P.bind₁ fun (τ, i, k) ↦ extend cols (fun k' ↦ X (τ, i, k')) 0 k
  obtain ⟨κ, hκ⟩ := exists_forall_eq_mul_map_det_pow (fun τ ↦ card (ι τ)) P₀
  refine ⟨κ, funext fun ⟨ℓ, hℓ⟩ ↦ ?_⟩
  -- The torus scales the variables outside the columns `cols` by `z`; the result is polynomial in
  -- `z`, so its circle mean is the value `scaled 0`.
  let scaled (s : ℂ) : ℂ :=
    ℓ (polyVector _ (P.bind₁ fun (τ, i, k) ↦ s ^ extend cols 0 1 k • X (τ, i, k)))
  have h_torus (z : Circle) : ℓ (orbit (polyVector _ P) z) = scaled z := by
    simp [orbit, hγ, principalMinor_of_forall, DiscreteSeries.principalMinor_of_forall_not,
      ↓coe_inv_posBlockEmb, ↓posBlockEmb_mem_blockDiagAlg, ↓principalMinor_posBlockEmb_eq_det,
      ↓principalMinor_posBlockEmb_eq_one, ↓realPairWeil_polyVector, ↓prod_pair,
      ↓Nat.card_eq_fintype_card, ↓val_posBlockEmb_apply_coe, ↓prod_ne_zero_iff,
      GeneralLinearGroup.det_ne_zero]
    -- The scalars cancel; it remains to compare the substitutions variable by variable.
    congr
    simp [cols, frameTorus, extend, reindex_equiv j, reindex_equiv e, inv_diagonal, Ring.inverse,
      Pi.isUnit_iff, sq, ↓_root_.funext_iff, ↓diagTorus, ↓diagonal_apply, Matrix.one_apply]
  have h_diff : Differentiable ℂ scaled :=
    differentiable_apply_bind₁_pow_smul (ℓ.toLinearMap ∘ₗ polyVector _) _ P
  have mean_eq : mean (polyVector _ P) ⟨ℓ, hℓ⟩ = scaled 0 := by
    simp [mean, h_torus, ← h_diff.diffContOnCl.circleAverage (c := 0) (R := 1), circleAverage,
      circleMap]
  -- `evalCols` reads a polynomial in square matrices in the columns `cols` and applies `ℓ`. As `ℓ`
  -- is invariant, its value at the translate of `P₀` by `u` is `scaled 0` times powers of `det u`.
  let evalCols : MvPolynomial (InfinitePlace E × a × a) ℂ →ₗ[ℂ] ℂ :=
    ℓ.toLinearMap ∘ₗ polyVector _ ∘ₗ (renameRowsCols id cols).toLinearMap
  have h_average : scaled 0 = κ * evalCols (∏ τ, variableMinor τ id id ^ card (ι τ)) := by
    refine hκ evalCols (scaled 0) fun u ↦ ?_
    unfold scaled
    rw [← hℓ u]
    have h_det : ∏ τ, (u τ : Matrix a a ℂ).det ^ card (ι τ) ≠ 0 :=
      prod_ne_zero_iff.2 fun τ _ ↦ pow_ne_zero _ (GeneralLinearGroup.det_ne_zero _)
    simp [hγ, field, rename_eq_aeval, evalCols, P₀, principalMinor_of_forall,
      DiscreteSeries.principalMinor_of_forall_not, ↓bind₁_bind₁, ↓realPairWeil_polyVector,
      ↓prod_pair, ↓Nat.card_eq_fintype_card, Matrix.one_apply]
    -- Both substitutions keep the columns `cols`, mixed by `u`, and kill the other variables.
    congr
    simp [reindex_equiv j, reindex_equiv e, cols, extend, ↓_root_.funext_iff]
  -- For the standard frame, `det (η; x)` is the minor of `x` in the columns `e ∘ inr`.
  simpa [mean_eq, η, stackedDet_standardFrame, stackedDetProd, det_apply', evalCols, cols,
    ↓variableMinor] using h_average.symm

/-- Let `a` be non-empty, fix `f : p ⊕ l ≃ b`, `j : m ⊕ l ≃ n`, which give signs `+1` on `p`, `m`
and `-1` on `l` (`blockSigns`), and `e : p ⊕ a ≃ m`, and let `γ τ = card l - card (ι τ)`.

There is a polynomial `Q₀` such that every vector `v` has a number `κ` with the following property.
Let `ℓ g` be continuous functionals and `ℓ'` a linear form on polynomials such that (a)
`ℓ g (realPairWeil γ 0 (x₁, x₂) w) = ℓ (g x₁) w`; (b) `ℓ x v = ℓ' Q` whenever `x` carries the Fock
vector of `Q₀` to that of a polynomial `Q`. Then `κ * ℓ 1` at the Fock vector of
`stackedDetProd e η` is `ℓ' (matchedPoly f j η)` for all matrices `η`. -/
lemma exists_mul_apply_eq_apply_matchedPoly (f : p ⊕ l ≃ b) (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)] {γ : InfinitePlace E → ℤ}
    (hγ : γ = fun τ : InfinitePlace E ↦ (Fintype.card l - Fintype.card (ι τ) : ℤ))
    [DecidableEq b] [Nonempty a] :
    ∃ Q₀ : MvPolynomial (InfinitePlace E × n × b) ℂ, ∀ v : PairFock E (blockSigns j) (1 : a → ℤˣ),
      ∃ κ : ℂ,
      ∀ (ℓ : GInf E (blockSigns j) → PairFock E (blockSigns j) (1 : a → ℤˣ) →L[ℂ] ℂ)
        (ℓ' : MvPolynomial (InfinitePlace E × n × b) ℂ →ₗ[ℂ] ℂ),
      -- (a) `ℓ` is equivariant under the first group and invariant under the second
      (∀ (g : GInf E (blockSigns j)) (x : GInf E (blockSigns j) × GInf E (1 : a → ℤˣ))
          (w : PairFock E (blockSigns j) 1),
        ℓ g (realPairWeil γ 0 x w) = ℓ (g * x.1) w) →
      -- (b) `ℓ` at `v` matches `ℓ'` on the polynomial translates of `Q₀`
      (∀ (x : GInf E (blockSigns j)) (Q : MvPolynomial (InfinitePlace E × n × b) ℂ),
        realPairWeil (s := blockSigns f) γ 0 (1, x)
            (polyVector (realSigns E (homSigns (blockSigns f) (blockSigns j))) Q₀) =
          polyVector (realSigns E (homSigns (blockSigns f) (blockSigns j))) Q →
        ℓ x v = ℓ' Q) →
      ∀ η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ,
        κ * ℓ 1 (posFockVector j (stackedDetProd e η)) = ℓ' (matchedPoly (ι := ι) f j η) := by
  -- Take `Q₀ = matchedPoly η` for the standard frame `η`. On functionals invariant under the second
  -- group, the circle mean of `Ω v` is a multiple `κ` of the value at `stackedDetProd η`. This
  -- gives the identity for the unitary translates of `η`, and polarisation
  -- (`exists_stackedDetProd_eq_sum_unitary`) extends it to all matrices.
  let η (τ : InfinitePlace E) (_ : ι τ) : Matrix p m ℂ := standardFrame e
  let t : Circle → GInf E (1 : m → ℤˣ) := frameTorus E e
  let Ω (y : PairFock E (blockSigns j) (1 : a → ℤˣ)) (z : Circle) : PairFock E (blockSigns j) 1 :=
    (z⁻¹ : ℂ) ^ (card a * ∑ τ, card (ι τ)) •
      realPairWeil γ 0 (posBlockEmb j (t z), fun _ ↦ diagTorus 1 (const a z⁻¹)) y
  let c (τ : InfinitePlace E) : ℕ := card (ι τ)
  refine ⟨matchedPoly f j η, fun v ↦
    (exists_mul_eq_circle_mean j e hγ v (Ω := Ω v) fun _ ↦ rfl).imp
      fun κ hκ ℓ ℓ' hℓ h_match ↦ ?_⟩
  -- The identity for the translate of `η` by a unitary `k`.
  have h_unitary (k : GInf E (1 : m → ℤˣ)) :
      let ξ (τ : InfinitePlace E) (i : ι τ) : Matrix p m ℂ := η τ i * (k τ : Matrix m m ℂ)ᵀ
      κ * ℓ 1 (posFockVector j (stackedDetProd e ξ)) = ℓ' (matchedPoly f j ξ) := by
    intro ξ
    -- By `realPairWeil_matchedPoly`, `posBlockEmb j (k * t z)` carries `matchedPoly η` to a
    -- multiple of `matchedPoly (z⁻¹ ^ 2 • ξ)`, so `h_match` applies.
    have h_frame (z : Circle) (τ : InfinitePlace E) (i : ι τ) :
        η τ i * ((k * t z) τ : Matrix m m ℂ)ᵀ = (z⁻¹ : Circle).val ^ 2 • ξ τ i := by
      simp [η, ξ, ← ext_iff, Matrix.mul_apply, t, standardFrame, frameTorus, mul_comm, ↓diagTorus,
        Matrix.one_apply, ↓diagonal_apply]
    have h_transl (z : Circle) : ℓ (posBlockEmb j (k * t z)) v =
        ℓ' ((∏ τ, ((k * t z) τ : Matrix m m ℂ).det ^ c τ)⁻¹ •
          matchedPoly f j fun τ i ↦ (z⁻¹ : Circle).val ^ 2 • ξ τ i) := by
      exact h_match _ _ (by simp only [realPairWeil_matchedPoly f j hγ, h_frame, map_smul, c])
    calc
      _ = κ * ((∏ τ, (k τ : Matrix m m ℂ).det ^ c τ) • ℓ (posBlockEmb j k))
            (posFockVector j (stackedDetProd e η)) := by
        simpa [hℓ, c] using congrArg (fun w ↦ κ * ℓ (posBlockEmb j k) w)
          (realPairWeil_stackedDetProd j e hγ η k⁻¹ 1)
      _ = (2 * π)⁻¹ • ∫ θ in 0..2 * π,
            ((∏ τ, (k τ : Matrix m m ℂ).det ^ c τ) • ℓ (posBlockEmb j k)) (Ω v (.exp θ)) :=
        hκ _ (by simp [hℓ])
      _ = ℓ' (matchedPoly f j ξ) := by
        -- The integrand is constant: the powers of `z` and of `det k` cancel.
        have h_integrand (z : Circle) :
            ((∏ τ, (k τ : Matrix m m ℂ).det ^ c τ) • ℓ (posBlockEmb j k)) (Ω v z) =
              ℓ' (matchedPoly f j ξ) := by
          simp [Ω, hℓ, h_transl, matchedPoly_smul, t, det_frameTorus, c, pow_mul,
            ← prod_pow_eq_pow_sum, ← map_mul, mul_pow, prod_mul_distrib]
          -- What is left is an equation between powers of `z` and of `det k τ ≠ 0`.
          field_simp [↓prod_ne_zero_iff, GeneralLinearGroup.det_ne_zero]
          simp [pow_add, ← pow_mul, mul_pow, prod_mul_distrib, mul_comm, mul_left_comm, mul_assoc]
        simp [field, h_integrand]
  -- Both sides are linear in the polynomials, so the identity passes to combinations.
  intro ξ
  obtain ⟨w, h_stacked, h_matched⟩ := exists_stackedDetProd_eq_sum_unitary f j e ξ
  simp only [h_stacked, h_matched, map_finsuppSum, map_smul, Finsupp.mul_sum, mul_smul_comm]
  exact Finsupp.sum_congr fun k _ ↦ congrArg (w k • ·) (h_unitary k)

end New.Rows

end RealMatching

section ExplicitMatching

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.New _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.Fock _root_.Fintype _root_.GRHReadable.New.Space _root_.NumberField

namespace New.Rows

variable {E : Type} [Field E] [CMType E] [WeilData E] {n m a b p l : Type}
  [Fintype n] [DecidableEq n] [Fintype m] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype p] [DecidableEq p] [Fintype l] [DecidableEq l]

/-- Let `W` and `V'` both have `card l` negative signs (`j` and `f` split their bases by sign), let
`I_a` be the positive definite standard space `stdSpace E a` with `a` non-empty, and let `σ` give
`n = b ⊕ a`; `e` orders the columns of the determinants, of which `ι τ` indexes those at the place
`τ`. There is a polynomial `Q₀` such that every real datum `v`, a vector in the Fock space
`PairFock` of `(W, I_a)`, has a number `c'` with the following property. Let the character `α` be
tame for `(𝔪, χ)` of weight `card l - card (ι τ)`, let `Φ`, `Ψ` be matched functions for `χ⁻¹`, and
suppose that at every point the theta integral over `U(I_a)` with datum `Φ`, `v` is `c` times the
integral over `U(V')` of the kernel with data `Ψ`, `Q₀`. Then `c'` times the class sum for `Φ`,
`stackedDetProd e η` is `c` times the integral for `Ψ`, `matchedPoly f j η`. Here
`stackedDetProd e η` is the product of the determinants of the `p × m` matrices `η τ i` stacked over
the variables `a × m`, and `matchedPoly f j η` the product of the `det (η τ i * y_τ)`, with `y_τ`
the block of `n × b` variables with both signs `+1`, and of powers of the determinants of the blocks
with both signs `-1`. The class sum `stdClassSum` runs over the double cosets of the finite points
of `U(I_a)` by the rational points and the integral points `stdLevel E a`, each weighted by the
inverse of its number of automorphisms. -/
lemma exists_stdClassSum_eq_of_exchange (f : p ⊕ l ≃ b) (V' : Space E b (blockSigns f))
    (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m) (j : m ⊕ l ≃ n) (W : Space E n (blockSigns j))
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)] [Nonempty a] :
    ∃ Q₀ : MvPolynomial (InfinitePlace E × n × b) ℂ,
      ∀ v : PairFock E (blockSigns j) (1 : a → ℤˣ), ∃ c' : ℂ,
      ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ →
      ∀ {Φ : Matrix a n 𝔪.ResidueRing → ℂ} {Ψ : Matrix n b 𝔪.ResidueRing → ℂ},
        AreMatched ⊤ σ χ⁻¹ Φ Ψ →
      ∀ c : ℂ,
        (∀ y : G E (blockSigns j),
          thetaIntegral W (stdSpace E a) α 1 (modDatum W (stdSpace E a) 𝔪 Φ v) y =
            c * ∫ x : G E (blockSigns f), modKernel V' W α α 𝔪 Ψ Q₀ x y ∂V'.quotMeasure) →
        ∀ (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (g : G E (blockSigns j)),
          c' * stdClassSum (stdLevel E a) (fun h : Gf E a ↦
              modKernelStdSpace W α 1 𝔪 Φ (renameRowsCols id (j ∘ Sum.inl) (stackedDetProd e η)) g
                h) =
            c * ∫ x : G E (blockSigns f),
              modKernel V' W α α 𝔪 Ψ (matchedPoly f j η) x g ∂V'.quotMeasure := by
  -- Both sides of the hypothesis are functionals of the real datum, so
  -- `exists_mul_apply_eq_apply_matchedPoly` moves it from `v`, `Q₀` to the products of
  -- determinants. The integral over `U(I_a)` is then a class sum.
  classical
  obtain ⟨Q₀, h_match_real⟩ := exists_mul_apply_eq_apply_matchedPoly f j e (ι := ι) rfl
  refine ⟨Q₀, fun v ↦ (h_match_real v).imp fun c' hc' ↦ ?_⟩
  intro 𝔪 α χ h_tame Φ Ψ h_matched c h_exchange η g
  -- The two functionals: `L (g * (y, 1))` of the real datum on the left and `ℓ'` of the polynomial
  -- on the right. `h_weight` is the instance that `pairWeil_integrated` reads.
  obtain ⟨ψ, (h_weight : α.HasWeight _ ψ), -⟩ := h_tame.2
  obtain ⟨L, hL⟩ := exists_clm_eq_thetaIntegral_modDatum (a := a) W α 1 Φ
  obtain ⟨ℓ', hℓ'⟩ := exists_linearMap_eq_integral_modKernel V' W α α h_tame.1 h_matched g
  have h_equivariant (y : GInf E (blockSigns j))
      (z : GInf E (blockSigns j) × GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns j) 1) :
      L (g * (y, 1)) (realPairWeil (fun τ ↦ card l - card (ι τ)) 0 z w) =
        L (g * (y * z.1, 1)) w := by
    simp [hL, modDatum, ← pairWeil_integrated W (stdSpace E a) α 1, thetaIntegral_pairWeil,
      mul_assoc]
  have h_match : c' * L (g * (1, 1)) (posFockVector j (stackedDetProd e η)) =
      (c • ℓ') (matchedPoly f j η) := by
    refine hc' (fun y ↦ L (g * (y, 1))) (c • ℓ') h_equivariant (fun y Q hQ ↦ ?_) η
    -- If `y` carries `Q₀` to `Q`, this is the hypothesis at `g * (y, 1)`.
    have h_translate (x : G E (blockSigns f)) :
        modKernel V' W α α 𝔪 Ψ Q₀ x (g * (y, 1)) = modKernel V' W α α 𝔪 Ψ Q x g := by
      simp [modKernel, modDatum, ← hQ, ← pairWeil_integrated_right α α, ← pairTheta_mul]
    show L (g * (y, 1)) v = c * ℓ' Q
    rw [hL, h_exchange, hℓ']
    simp only [h_translate]
  rw [← integral_modKernel_stackedDetProd j W σ e h_tame η h_matched g, ← hℓ']
  rw [hL, Prod.mk_one_one, mul_one] at h_match
  exact h_match

/-- Explicit exchange of theta kernels. Index types stand for their cardinalities. Let `W` of rank
`n` and `V'` of rank `b` both have `l` negative signs (`j : m ⊕ l ≃ n` and `f : p ⊕ l ≃ b` split
their bases by sign), let `I_a` be the positive definite standard space, and let `n = b + a` (by
`σ`), `a = b + 2 d` and `n = 2 l + 2 s₀` with `s₀ ≥ 1`; `e : p ⊕ a ≃ m` orders the columns of the
determinants, of which `ι τ` indexes those at the place `τ`. The kernels carry the standard
characters: `υ ^ l` for `W` and `V'`, and `1` for `I_a`, where `υ` is `upsilonU1`, the character of
the Weil data on `U(1)`.

There are numbers `C > 0` and `c'`, possibly `c' = 0`, such that every character `α` of weight
`-card (ι τ)` that is tamely ramified exactly at the places of `𝔪 ≠ 1`, with character `χ` of the
residue ring, has a number `c` with (a) and (b). (a) `‖c‖² = C * lValueProd 𝔪.places ν⁻¹ d ≠ 0` for
`ν = α / υ ^ s₀`. Here `lValueProd 𝔪.places μ d`, for a character `μ`, is the norm factor
`(∏_{w ∣ 𝔪} Nw) ^ (d ^ 2)` times `∏_{1 ≤ z ≤ d} |L^S(z, μ)| ^ 2`, where `L^S(z, μ)` is the Euler
product at `z` of the base change of `μ` outside the places `S` of `𝔪` and their conjugates.
(b) For all matrices `η`, all `g` and all matched functions `Φ`, `Ψ` for `χ⁻¹` (`AreMatched`: for
invertible `k` modulo `𝔪` they vanish off the rows `a` of `k⁻¹` and the columns `b` of `k`
respectively, with `Φ = χ⁻¹ (det k) Ψ` there), the number `c'` times the class sum at the level
`stdLevel E a` over finite points `h` of `U(I_a)` of `α (det h)` times the kernel of `(W, I_a)` with
data `Φ`, `stackedDetProd e η` (read in the variables `a × n` through `j`) equals `c α (det g)`
times the integral over `x` in `U(V')` of `α (det x)⁻¹` times the kernel of `(V', W)` with data `Ψ`,
`matchedPoly f j η`. The first polynomial is the product of the determinants of `η τ k` stacked over
the `a × m` matrix of variables; the second is the product of the `det (η τ k * y_τ)`, for `y_τ` the
`m × p` block of variables with positive signs, and of powers of the determinants of the `l × l`
blocks with negative signs. -/
theorem exists_stdClassSum_eq_mul_integral_modKernel (j : m ⊕ l ≃ n) (W : Space E n (blockSigns j))
    (f : p ⊕ l ≃ b) (V' : Space E b (blockSigns f)) (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m)
    {d s₀ : ℕ} (hd : card a = card b + 2 * d)
    (hs₀ : card n = 2 * card l + 2 * s₀) (hs₀_pos : 1 ≤ s₀)
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)] :
    ∃ C : ℝ, 0 < C ∧ ∃ c' : ℂ,
      ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ -card (ι τ)) χ →
      ∃ c : ℂ,
        -- (a) the size of `c`
        ‖c‖ ^ 2 = C * lValueProd 𝔪.places (α / upsilonU1 ^ s₀)⁻¹ d ∧
        C * lValueProd 𝔪.places (α / upsilonU1 ^ s₀)⁻¹ d ≠ 0 ∧
        -- (b) the class sum for `I_a` against the integral over the group of `V'`
        ∀ (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (g : G E (blockSigns j))
          (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (Ψ : Matrix n b 𝔪.ResidueRing → ℂ),
            AreMatched ⊤ σ χ⁻¹ Φ Ψ →
          c' * stdClassSum (stdLevel E a) (fun h : Gf E a ↦
              α.val (detFin (1 : a → ℤˣ) h) *
                modKernelStdSpace W (upsilonU1 ^ card l) 1 𝔪 Φ
                  (renameRowsCols id (j ∘ Sum.inl) (stackedDetProd e η)) g h) =
            c * α.val g.det *
              ∫ x : G E (blockSigns f),
                (α.val x.det : ℂ)⁻¹ *
                  modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 Ψ
                    (matchedPoly f j η) x g ∂V'.quotMeasure := by
  -- The exchange identity for the polynomial `Q₀` of `exists_stdClassSum_eq_of_exchange` gives `C`,
  -- a real datum `v` and `c`. That lemma moves it from `v`, `Q₀` to the products of determinants,
  -- at the cost of the factor `c'`.
  classical
  have h_card : card n = card b + card a := by rw [← card_congr σ, card_sum]
  have h_neg : negCount (blockSigns j) = card l := by simp [negCount]
  have h_nonempty : Nonempty a := card_pos_iff.1 (by omega)
  obtain ⟨Q₀, h_transfer⟩ := exists_stdClassSum_eq_of_exchange f V' σ e j W ι
  obtain ⟨C, hC, v, -, h_exch⟩ :=
    exchange_identity W (stdSpace E a) V' σ (by simp [negCount]) hd
      (μ := fun τ : InfinitePlace E ↦ card (ι τ) + s₀) (by omega) (fun τ ↦ by omega)
      fun k : ℕ ↦ fockMoment_polyVector_ne_top k Q₀
  obtain ⟨c', hc'⟩ := h_transfer v
  refine ⟨C, hC, c', fun {𝔪 α χ} hα ↦ ?_⟩
  set ν : AutChar E := α / upsilonU1 ^ s₀ with hν
  have h_tame_inv : IsTameFor 𝔪 ν⁻¹ (fun τ : InfinitePlace E ↦ card (ι τ) + s₀) χ⁻¹ := by
    rw [hν, inv_div, div_eq_inv_mul]
    simpa [Pi.add_def, Pi.neg_def] using hα.inv.mul (hasWeight_upsilonU1_pow s₀)
  obtain ⟨c, hc_norm, h_size_ne, hc⟩ := h_exch 𝔪 ν⁻¹ χ⁻¹ h_tame_inv
  refine ⟨c, hc_norm, h_size_ne, fun η g Φ Ψ h_matched ↦ ?_⟩
  -- In the exchange identity `W` and `V'` have the character `γ = υ ^ l α`, and `I_a` has `1`.
  set γ : AutChar E := upsilonU1 ^ card l * α with hγ
  have h_tame : IsTameFor 𝔪 γ (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ := by
    rw [hγ, mul_comm]
    simpa [Pi.add_def, neg_add_eq_sub] using hα.mul (hasWeight_upsilonU1_pow (card l))
  have h_rank : rankTwist ν⁻¹⁻¹ n = γ := by
    rw [inv_inv, rankTwist, show card n / 2 = s₀ + card l by omega, pow_add, ← mul_assoc, hν,
      div_mul_cancel, mul_comm]
  have h_split : (1 : AutChar E).spaceChar (card a) * γ.spaceChar (card b) = ν⁻¹.baseChange⁻¹ := by
    rw [← map_inv, ← spaceChar_rankTwist (n := n) ⟨card l + s₀, by omega⟩, h_rank, h_card]
    simp [AutChar.spaceChar, pow_add, mul_comm (υ ^ card a)⁻¹, mul_assoc]
  have h_exchange (y : G E (blockSigns j)) :
      thetaIntegral W (stdSpace E a) γ 1 (modDatum W (stdSpace E a) 𝔪 Φ v) y =
        c * ∫ x : G E (blockSigns f), modKernel V' W γ γ 𝔪 Ψ Q₀ x y ∂V'.quotMeasure := by
    simpa only [h_rank, modKernel] using hc 1 γ h_split Φ Ψ h_matched y
  -- Twisting the standard characters by `α` multiplies the kernels by values of `α`.
  have h_left (Q : MvPolynomial (InfinitePlace E × a × n) ℂ) (h : Gf E a) :
      α.val (detFin (1 : a → ℤˣ) h) * modKernelStdSpace W (upsilonU1 ^ card l) 1 𝔪 Φ Q g h =
        modKernelStdSpace W γ 1 𝔪 Φ Q g h := by
    simpa using (modKernel_twist W (stdSpace E a) (upsilonU1 ^ card l) 1 𝔪 α 1 Φ Q g (1, h)).symm
  have h_right (Q : MvPolynomial (InfinitePlace E × n × b) ℂ) (x : G E (blockSigns f)) :
      α.val g.det * ((α.val x.det : ℂ)⁻¹ *
          modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 Ψ Q x g) =
        modKernel V' W γ γ 𝔪 Ψ Q x g := by
    rw [modKernel_twist, div_eq_mul_inv, mul_assoc]
  rw [mul_assoc c, ← integral_const_mul]
  simp only [h_left, h_right]
  exact hc' h_tame h_matched c h_exchange η g

/-- Index types stand for their cardinalities. Let `W` of rank `n` and `V'` of rank `b` both have
`l` negative signs, let `I_a` be the positive definite standard space, and let `n = b + a` (by `σ`),
`a = b + 2 d` and `2 l + 2 ≤ n`; `e : p ⊕ a ≃ m` orders the columns of the determinants. The finite
sets `ι τ` index the determinants at the infinite place `τ`, and `η` gives one `p × m` matrix for
each of them.

There is a number `C`, which may be `0`, with the following property. Every character `α` of weight
`l - card (ι τ)` that is tame for `(𝔪, χ)` has a number `c` with (a) and (b). (a)
`‖c‖² = C / lValueProd 𝔪.places μ d` for `μ = α⁻¹ υ ^ (b + d)`, where `υ` is `upsilonU1`, the
character of the Weil data on `U(1)`, and the denominator, which is non-zero here, is `(∏_{w ∣ 𝔪}
Nw) ^ (d ^ 2) * ∏_{1 ≤ z ≤ d} |L^S(z, μ)| ^ 2`, with `L^S` the Euler product of the base change of
`μ` outside the places `S` of `𝔪` and their conjugates. (b) Let `η`, `β`, `g` be given and let `Φ`,
`Ψ` be matched functions for `χ⁻¹` (`AreMatched`: for invertible `k` modulo `𝔪` they vanish off the
rows `a` of `k⁻¹` and the columns `b` of `k` respectively, with `Φ = χ⁻¹ (det k) Ψ` there). Then `c`
times the class sum over `U(I_a)` of the kernel of `(W, I_a)` with characters `α`, `β` and data `Φ`,
`stackedDetProd e η` equals the integral over `U(V')` of the kernel of `(V', W)` with characters
`α / β`, `α` and data `Ψ`, `matchedPoly f j η`. -/
lemma exists_mul_stdClassSum_eq_integral_modKernel {s : n → ℤˣ} (W : Space E n s) (f : p ⊕ l ≃ b)
    (V' : Space E b (blockSigns f)) (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m) (j : m ⊕ l ≃ n)
    (hj : s = blockSigns j) {d : ℕ} (hd : card a = card b + 2 * d) (hn : 2 * card l + 2 ≤ card n)
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)] :
    ∃ C : ℝ,
      ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ →
      ∃ c : ℂ,
        -- (a) the size of the constant
        ‖c‖ ^ 2 = C / lValueProd 𝔪.places (α⁻¹ * upsilonU1 ^ (card b + d)) d ∧
        -- (b) `c` times the class sum for `I_a` is the integral over the group of `V'`
        ∀ (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ)
          {Φ : Matrix a n 𝔪.ResidueRing → ℂ} {Ψ : Matrix n b 𝔪.ResidueRing → ℂ},
            AreMatched ⊤ σ χ⁻¹ Φ Ψ →
          ∀ (β : AutChar E) (g : G E s),
          c * stdClassSum (stdLevel E a) (fun h : Gf E a ↦
              modKernelStdSpace W α β 𝔪 Φ (renameRowsCols id (j ∘ Sum.inl) (stackedDetProd e η)) g
                h) =
            ∫ x : G E (blockSigns f),
              modKernel V' W (α / β) α 𝔪 Ψ (matchedPoly f j η) x g ∂V'.quotMeasure := by
  -- Apply `exists_stdClassSum_eq_mul_integral_modKernel` to `α₀ = α / υ ^ l` and divide by `c₀`;
  -- both kernels differ from the standard ones by values of `α₀` and by `β (det g)⁻¹`.
  subst hj
  have h_card : card n = card b + card a := by rw [← card_congr σ, card_sum]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, card b + d = s₀ + card l := ⟨card b + d - card l, by omega⟩
  obtain ⟨C, -, c', h_data⟩ :=
    exists_stdClassSum_eq_mul_integral_modKernel j W f V' σ e hd (s₀ := s₀) (by omega) (by omega) ι
  refine ⟨‖c'‖ ^ 2 / C, fun {𝔪 α χ} hα ↦ ?_⟩
  obtain ⟨α₀, rfl⟩ : ∃ α₀, α = upsilonU1 ^ card l * α₀ := ⟨_, (mul_inv_cancel_left _ α).symm⟩
  have h_tame : IsTameFor 𝔪 α₀ (fun τ : InfinitePlace E ↦ -card (ι τ)) χ := by
    -- Multiplying `α` by `υ ^ (-l)` lowers its weight by `l` and leaves the tame part.
    simpa [Pi.add_def, sub_add_eq_add_sub, zpow_neg, mul_comm (upsilonU1 ^ card l) α₀] using
      hα.mul (hasWeight_upsilonU1_zpow (-card l))
  obtain ⟨c₀, hc₀_norm, h_size_ne, hc₀⟩ := h_data h_tame
  have h_char : (upsilonU1 ^ card l * α₀)⁻¹ * upsilonU1 ^ (card b + d) =
      (α₀ / upsilonU1 ^ s₀)⁻¹ := by
    rw [hs₀, pow_add, inv_div, mul_inv, mul_comm (upsilonU1 ^ s₀), mul_mul_mul_comm,
      inv_mul_cancel, one_mul, div_eq_inv_mul]
  have hc₀_ne : c₀ ≠ 0 := fun h_zero ↦ h_size_ne (hc₀_norm.symm.trans (by simp [h_zero]))
  refine ⟨c' / c₀, ?_, fun η Φ Ψ h_matched β g ↦ ?_⟩
  · rw [norm_div, div_pow, hc₀_norm, div_div, h_char]
  have h_left (Q : MvPolynomial (InfinitePlace E × a × n) ℂ) (h : Gf E a) :
      modKernelStdSpace W (upsilonU1 ^ card l * α₀) β 𝔪 Φ Q g h =
        (β.val g.det : ℂ)⁻¹ *
          (α₀.val (detFin (1 : a → ℤˣ) h) * modKernelStdSpace W (upsilonU1 ^ card l) 1 𝔪 Φ Q g
            h) := by
    simpa [div_eq_inv_mul, mul_assoc] using
      modKernel_twist W (stdSpace E a) (upsilonU1 ^ card l) 1 𝔪 α₀ β Φ Q g (1, h)
  have h_right (Q : MvPolynomial (InfinitePlace E × n × b) ℂ) (x : G E (blockSigns f)) :
      modKernel V' W (upsilonU1 ^ card l * α₀ / β) (upsilonU1 ^ card l * α₀) 𝔪 Ψ Q x g =
        (β.val g.det : ℂ)⁻¹ * α₀.val g.det * ((α₀.val x.det : ℂ)⁻¹ *
          modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 Ψ Q x g) := by
    rw [mul_div_assoc, modKernel_twist, div_eq_mul_inv]
    simp [div_eq_inv_mul, mul_assoc]
  simp only [h_left, h_right, ← mul_classSum, integral_const_mul]
  -- By `hc₀` the class sum, times `c'`, is `c₀ α₀ (det g)` times the integral, and `c₀` cancels.
  calc
    _ = (β.val g.det : ℂ)⁻¹ / c₀ * (c' * classSum (stdSpace E a).Γf (stdLevel E a) fun h : Gf E a ↦
          α₀.val (detFin (1 : a → ℤˣ) h) * modKernelStdSpace W (upsilonU1 ^ card l) 1 𝔪 Φ
            (renameRowsCols id (j ∘ Sum.inl) (stackedDetProd e η)) g h) := by ring
    _ = (β.val g.det : ℂ)⁻¹ / c₀ * (c₀ * α₀.val g.det * ∫ x : G E (blockSigns f),
          (α₀.val x.det : ℂ)⁻¹ * modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 Ψ
            (matchedPoly f j η) x g ∂V'.quotMeasure) := by rw [hc₀ η g Φ Ψ h_matched]
    _ = _ := by field_simp

end New.Rows

end ExplicitMatching

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.OneLift.ComparisonOperator.ThreeExchanges
attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Seesaw.arrowProduct_vacElem _root_.GRHReadable.New.Seesaw.ratCoordMatrix_flipSpace _root_.GRHReadable.New.Seesaw.ratCoordMatrix_onHom _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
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

/-- The invariant trace character `ψ^inv_Λ = invariantTraceChar ϑ j Λ` is invariant under right
multiplication of its argument `x` by an invertible matrix `γ` over the residue ring of
`D.twistModulus ϑ 2`. -/
lemma invariantTraceChar_mul
    (Λ : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
    (x : Matrix (FirstFactorIndex j) D.CarrierIndex (D.twistModulus ϑ 2).ResidueRing)
    (γ : GL D.CarrierIndex (D.twistModulus ϑ 2).ResidueRing) :
    invariantTraceChar ϑ j Λ (x * γ.val) = invariantTraceChar ϑ j Λ x :=
  Finset.sum_equiv (.mulLeft (γ.map (forgetTwist ϑ.toTameChar))) (by simp)
    (by simp [Matrix.mul_assoc])

/-- The identity `ν″ υ ^ m = χ' (ν♭ υ ^ m)` of characters, with `ν″ = firstFactorChar ϑ j`,
`χ' = twistedChiMPow ϑ j` and `ν♭ υ ^ m = carrierChar j`, a character that does not depend on
`ϑ`. -/
lemma firstFactorChar_mul_upsilonU1_pow :
    firstFactorChar ϑ j * upsilonU1 ^ D.m = twistedChiMPow ϑ j * carrierChar j := by
  apply_fun ofMul
  simp [firstFactorChar, liftChar, twistedChiMPow, carrierChar, untwistedLiftChar]
  -- compare the exponents of each character
  match_scalars <;> grind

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
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.EdgePairEvaluation
attribute [-instance] _root_.GRHReadable.New.Data.instNeZeroTriangleExponent _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupUSplitGramHeisenbergMeasure _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Data.diagonalPeriodForm _root_.GRHReadable.New.DiscreteSeries.besselGraph_fst_mem_besselS _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.Floors.heisenbergMeasure_eq_dirac_one _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.ThetaTori.sizeAt_mul _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.holMinorsPi_one _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.toBesselH_mem _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# Finite zero terms and the evaluation of pairs of edges in the tower of spaces `Y_k`

For a splitting `D` of a hermitian space `V`, the zero term `D.zeroTerm` along its isotropic frame
is split into a real and a finite part, `New.Seesaw.zeroTermFin D`. For spaces presented by
`New.Grading` as a definite part plus a string of basis vectors, the part of grade zero gives
splittings. On `V⁻ ⊕ V''` this leads to a splitting down to `Hom (X', X⁻ ⊕ X'')` and an evaluation
of finite data, and both are equivariant for `New.Seesaw.tripleWeil`. This evaluation is then
applied to the tower `New.Data.spaceY k`, `k ≤ m = 2 ϱ + 2`, two lifts at a time; here `m` and `ϱ`
are the natural numbers `New.Data.m` and `New.Data.ϱ`.

## Main definitions and results

Throughout, a *string* of a grading is the block of basis vectors outside the definite part, and
`DoubleLiftData` records two successive steps `Y → Y' → Y''` where the first step makes the string
one shorter and the second, unless the string is already empty, makes it shorter by one.

* `New.Seesaw.zeroTermFin`: the finite part of the zero term. It obeys the law of the zero term for
  finite points of the parabolic subgroup (`New.Seesaw.zeroTermFin_omega`) and is not zero at the
  vacuum (`New.Seesaw.zeroTermFin_vacElem_ne_zero`).
* `New.Seesaw.GradeZeroPart`, `New.Seesaw.GradeZeroPart.splitting`: the part of grade zero, and the
  splitting it gives.
* `New.Seesaw.DoubleLiftData`: the part of grade zero of `V⁻ ⊕ V''` is `X⁻ ⊕ X''` plus hyperbolic
  planes. `New.Seesaw.middleDoubleLift` (one plane) and `New.Seesaw.lastDoubleLift` (none) are the
  two instances.
* `New.Seesaw.DoubleLiftData.splitting`, `New.Seesaw.DoubleLiftData.finEval`: the splitting down to
  `Hom (X', X⁻ ⊕ X'')` and the evaluation of finite data.
  `New.Seesaw.DoubleLiftData.zeroTerm_splitting_tripleWeil` and
  `New.Seesaw.DoubleLiftData.finEval_arrowProduct_equivariant` show that both are equivariant.
* `New.Data.doubleLiftEvalY`: the evaluation of the pair `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, by
  `New.Seesaw.middleDoubleLift` for `i < ϱ` and `New.Seesaw.lastDoubleLift` for `i = ϱ`.
* `New.Data.translatedPointDatumY`, `New.Data.evaluatedDatum`: the data `New.Data.pointDatumY` moved
  by finite adelic points of the unitary groups, and their evaluation.

Notions from other files:
* `New.Space E n s`: a hermitian space with a point, given by a matrix `J` over `E` and `x` in
  `GL_n(𝔸)` with `xᴴ J x` equal to `diag s` at the infinite places and `1` at the finite places.
  `𝒮 V` is its space of data, with the Weil operators `V.ω g` and the Heisenberg operators `V.ϱ y`.
* `New.Space.Splitting`: dual isotropic frames `l`, `k` with columns indexed by `p` and an isometry
  `i : V₀ → V` onto their orthogonal complement.
* `New.Space.Splitting.zeroTerm`: the bounded map `𝒮 V → 𝒮 V₀` that sends `f` to the function whose
  value at `y` is the mean of `f (i y + k b)` over `b` in `𝔸 ^ p` modulo `E ^ p`.
* `New.Space.finHeisenbergOp`: the Heisenberg operator of a finite adelic vector `x` on `𝒮 V`; it
  translates by `α x`, with `α` the finite idele of `New.WeilData`.
* `New.Data.spaceY`: the hermitian space `Y_k` with its adelic frame, chosen as in
  `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See `Lib.Weil.MixedModel.ZeroTerm` for
sources.
-/

noncomputable section

namespace New.Seesaw

/-!
## The finite part of the zero term and the support of its translates

* `New.Seesaw.zeroTermFin_mem_finitePart`, `New.Seesaw.exists_zeroTerm_rho_integrated_eq`:
  `zeroTermFin D` preserves the finite parts and computes `D.zeroTerm` on pure tensors.
* `New.Seesaw.exists_zeroTermFin_finHeisenbergOp_add`: its values on the finite translates of the
  vacuum.
* `New.Seesaw.mem_zeroTermLattice_iff_selfDualAddChar`,
  `New.Seesaw.exists_zeroTermFin_vacElem_eq_sum`: the lattice `New.Seesaw.zeroTermLattice D` is
  unimodular, and the value at the vacuum is a multiple of a sum of translates of the vacuum by
  vectors of this lattice.

`V.integrated v f` is the tensor of a real Fock vector `v` with `f`, `V.finHeisenbergOp x` the
Heisenberg operator of a finite adelic vector `x`, `V.finitePart` the span of the
`V.finHeisenbergOp x`-translates of the vacuum, and `New.stdLattice` the standard lattice `Ô ^ n`.
-/

section FiniteZeroTerm

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Prod _root_.GRHReadable.New.Space _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.stdLattice _root_.GRHReadable.New.Fock

variable {E n n₀ p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n₀]
  [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : Space E n s}
  {V₀ : Space E n₀ s₀} [WeilData E]

attribute [local simp] _root_.GRHReadable.New.Seesaw.zeroTermFin
/-- Let `D` be a splitting of `V` over `V₀`: dual isotropic frames `k`, `l` with columns indexed by
`p` and an isometry of `V₀` onto their orthogonal complement. The finite part
`zeroTermFin D : 𝒮 V → 𝒮 V₀` of the zero term along `k` does not vanish on `V.finitePart`, the span
of the finite Heisenberg translates of the vacuum. -/
lemma exists_zeroTermFin_ne_zero (D : V.Splitting V₀ p) :
    ∃ f ∈ V.finitePart, zeroTermFin D f ≠ 0 := by
  -- At `ω (1, g_f) vacElem` it is the zero term of `ω g vacElem`, a nonzero multiple of the vacuum.
  set g : G E s := (D.exists_isAdapted_and_frame_eq 1).choose with hg_def
  have hg : D.IsAdapted g 1 := (D.exists_isAdapted_and_frame_eq 1).choose_spec.1
  obtain ⟨c, hc_ne, hc⟩ : ∃ c ≠ (0 : ℂ), ∀ x : p → 𝔸 E,
      D.slice x (V.ω g V.vacElem) = (c * ‖vacuumFn x‖ ^ 2) • V₀.vacElem := by
    simpa using hg.slice_omega_vacElem
  refine ⟨V.ω (1, g.2) V.vacElem, omega_mem_finitePart _ vacElem_mem_finitePart, fun h_zero ↦ ?_⟩
  have h_value : zeroTermFin D (V.ω (1, g.2) V.vacElem) = c • V₀.vacElem := by
    rw [zeroTermFin_eq D hg_def, rep_apply_apply, ← slice_zero]
    simp [mk_one_one, hc, vacuumFn]
  have h_vac : V₀.vacElem = 0 := (smul_eq_zero.1 (h_value.symm.trans h_zero)).resolve_left hc_ne
  simpa [h_vac] using V₀.dataInner_vacElem_vacElem

/-- Let `D` be a splitting of `V` over `V₀`, with finite parts `i = D.iFin` of the embedding of `V₀`
and `k = D.isotropicBasisFin` of the isotropic frame, whose columns are indexed by `p`. There are a
finite point `g` of the unitary group of `V₀` and a matrix `c` such that `i g + k c` has entries in
`Ô`. -/
lemma exists_isIntMatrix_iFin_mul_add_isotropicBasisFin_mul (D : V.Splitting V₀ p) :
    ∃ (g : Gf E n₀) (c : Matrix p n₀ (𝔸f E)),
      IsIntMatrix (Ô E) (D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c) := by
  -- Take `h` adapted to the splitting with `h⁻¹` a radical element times a Levi element. The lift
  -- is the finite part of `h⁻¹ i`, a block of the adapted frame.
  obtain ⟨c, b, a, g, h, h_adapted, h_one⟩ : ∃ (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E))
      (a : GL p (𝔸 E)) (g : G E s₀) (h : G E s),
      D.IsAdapted h 1 ∧ 1 = D.radicalElement c b * D.levi (a, g) * h :=
    D.exists_eq_radicalElement_mul_levi_mul_isAdapted 1
  have h_inv : D.radicalElement c b * D.levi (a, g) = h⁻¹ := eq_inv_of_mul_eq_one_left h_one.symm
  set c' : Matrix p n₀ (𝔸 E) := cᴴ * stdForm E s₀ * g.adeleMatrix with hc'
  have h_col : h⁻¹.adeleMatrix * D.iAdelic = D.iAdelic * g.adeleMatrix + D.kAdelic * c' := by
    rw [← h_inv, G.adeleMatrix_mul, Matrix.mul_assoc, levi_mul_iAdelic,
      ← Matrix.mul_assoc, radicalElement_mul_iAdelic, Matrix.add_mul, hc',
        Matrix.mul_assoc D.kAdelic]
  refine ⟨g.2, c'.map snd, fun i j ↦ ?_⟩
  have h_entry : (D.iFin * (g.2 : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c'.map snd) i j =
      ((h⁻¹.adeleMatrix * D.iAdelic) i j).2 := by
    rw [h_col]
    simp [Matrix.mul_apply, Prod.snd_sum]
  simpa [h_entry, frameAt, Matrix.mul_fromCols] using h_adapted.2 i (Sum.inr j)

end FiniteZeroTerm

/-!
## Grade zero parts and equivariant splittings of the seesaw

Three hermitian spaces `V, V', V''` are each presented (`New.Grading`) as a definite part `X`, `X'`,
`X₀` plus a string of basis vectors. They are graded by `New.Grading.gradeOf`, which is zero on the
definite part. The three unitary groups act on data on `Hom (V', V⁻ ⊕ V'')` by
`New.Seesaw.tripleWeil`. For a splitting `D` of a space (`New.Space.Splitting`), `D.zeroTerm` is the
constant term along its isotropic frame, and `New.Seesaw.zeroTermFin D` is its finite part.
-/

end New.Seesaw

/-! ## Gradings of the Y_k and evaluation of consecutive pairs of edges -/

end
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.NeighbourLattice
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instHasPrimitiveRoot5040SubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
attribute [-simp] _root_.GRHReadable.New.Exchange.adeleMatrix_closurePart _root_.GRHReadable.New.Exchange.idemAdele_conjClosure_mul_self _root_.GRHReadable.New.Exchange.scaleIdele_fst_apply_ne_zero _root_.GRHReadable.New.Exchange.star_idemAdele_conjClosure _root_.GRHReadable.New.Filling.basisScale_ne_zero _root_.GRHReadable.New.Filling.conjColumnsAtInfinity_apply _root_.GRHReadable.New.Filling.deltaE_ne_zero _root_.GRHReadable.New.Filling.finAdeleMatrix_smul _root_.GRHReadable.New.Filling.frameScaleSq_pos _root_.GRHReadable.New.Filling.norm_selfDualChar _root_.GRHReadable.New.Filling.ratToFin_mem_besselU_iff _root_.GRHReadable.New.Filling.ratToInf_apply _root_.GRHReadable.New.Filling.realFrameGram_ratToInf _root_.GRHReadable.New.Filling.realM_ne_zero _root_.GRHReadable.New.Filling.simpleRootSum_ratToAdelic _root_.GRHReadable.New.Filling.unipotentChar_one _root_.GRHReadable.New.Floors.FloorGroups.inverse_star_unit _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.LValueData.conjWeylRep_eq_one _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.improvedOrders _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.shiftedOrders _root_.GRHReadable.New.RelationSetting.mem_relations _root_.GRHReadable.New.Selmer.star_mem_placesAboveM _root_.GRHReadable.New.Selmer.tameCharOfAuxiliary _root_.GRHReadable.New.SiegelWeil.graphSplitting _root_.GRHReadable.New.SiegelWeil.normalisedTorus_zero _root_.GRHReadable.New.ThetaTori.PeriodMap.mem_latticeOver _root_.GRHReadable.New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHReadable.New.ThetaTori.PeriodMap.torsionLift_zero _root_.GRHReadable.New.ThetaTori.frameTorsionClass_ratLift _root_.GRHReadable.New.Variety.conjAtSplit_mem_GU _root_.GRHReadable.New.Variety.conjAtSplit_unitary _root_.GRHReadable.New.Variety.dualComponent_conjAtSplit _root_.GRHReadable.New.Variety.evalAt_conjAtSplit _root_.GRHReadable.New.Variety.levelGU_inf_one _root_.GRHReadable.New.Variety.polarisationForm_toRealVectors _root_.GRHReadable.New.adicFiltration _root_.GRHReadable.New.atPlace_offPlace _root_.GRHReadable.New.intAdeleMap_iterate _root_.GRHReadable.New.iwahoriDegree _root_.GRHReadable.New.mul_mem_partialCosets_iff _root_.GRHReadable.New.mvPowerSeries_constantCoeff_eq _root_.GRHReadable.New.partialHecke_top_eq_zero _root_.GRHReadable.New.piUnits_val_apply_ne_zero _root_.GRHReadable.New.star_mem_placesAbove _root_.GRHReadable.New.twoPowDiagConj
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The neighbour lattice of a pair of edges

Take definite spaces with bases indexed by `X ⊕ Unit`, `X'` and `X'' ⊕ Unit`, written `X`, `X'`,
`X''` for short, and let `e` and `e''` be the last basis vectors of the first and of the third. An
explicit unitary carries the standard lattice of `Hom (X', X⁻ ⊕ X'')` to `neighbourLattice`. Away
from `N` this lattice is the standard one with scaled rows. Above `N` it is a neighbour of the
standard lattice, and the translations `neighbourTranslation` represent it modulo its integral
points. The sums `neighbourCosetRep` of these and of scaled rows away from `N` represent the whole
lattice modulo its integral points.

Notions from other files:
* `𝔸f E` is the ring of finite adeles of the CM field `E` and `Ô E` its subring of integral adeles;
  `star` is complex conjugation and `idem S` is the adele that is `1` on `S` and `0` off it.
* `IsSplitLevel P N`: the places above the prime `N` are those in `P` and their conjugates, all
  split of degree one and unramified.
* `IsSplitSquarefree P N π`: the idele `π` is a uniformiser on `P` and a unit elsewhere,
  `N = π π̄`, and `P` does not meet its conjugate.
* `stdLattice E ι` consists of the vectors with integral entries, `integralBox ι S` of those whose
  entries are integral at the places of `S`; `S.conjClosure` is `S` with its conjugate places.
* `residueOverN y` is the adele `y / N` at `P`, for residues `y` modulo `N` at the places of `P`.
* `Gf E ι` is the group of unitary matrices over `𝔸f E` with rows and columns indexed by `ι`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

namespace New.Seesaw

noncomputable section

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.WeilData _root_.Kronecker _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Weil _root_.Valued _root_.GRHReadable.New.stdLattice

section Neighbour

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E]

variable [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']

variable (X X'') (P : Finset (FinPlace E)) (π : (𝔸f E)ˣ)

/-- The translation `n y` attached to residues `y` at `P`: the matrix with row `η ȳ / N` at `e`,
row `-ȳ / N` at `e''` and zero elsewhere. It is supported at the places conjugate to `P`. -/
def neighbourTranslation {P : Finset (FinPlace E)} {N : ℕ} (y : X' → P → ZMod N)
    (i : PairIndex X X'' × X') : 𝔸f E :=
  Sum.elim (0 ⊕ᵥ fun _ ↦ (normNegOne (E := E) : 𝔸f E) * star (residueOverN (y i.2)))
    (0 ⊕ᵥ fun _ ↦ -star (residueOverN (y i.2))) i.1

end Neighbour

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] {N : ℕ} {P : Finset (FinPlace E)}

section Unitary

variable {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}

variable [DecidableEq X] [DecidableEq X'']

/-- Let the prime `N` be split as `P` and its conjugate, let `π` be split squarefree for `N` at `P`,
let `η = normNegOne` have norm `-1` and, for residues `y` modulo `N` at the places of `P`, let
`residueOverN y` be the adele `y / N` at `P` and `0` elsewhere. Multiplication by the conjugate of
`idem P` keeps only the places conjugate to `P`. If `t` is integral there, then `π̄⁻¹ t + η ȳ / N`
is integral there for exactly one family of residues `y`, and otherwise for none. -/
lemma exists_class_star_idem_mul_mem_iff [Fact N.Prime] (hP : IsSplitLevel P N)
    (hπ : IsSplitSquarefree P (N : E) π) (t : 𝔸f E) :
    ∃ y₀ : P → ZMod N, ∀ y : P → ZMod N,
      star (idem P) * (star (↑π⁻¹ : 𝔸f E) * t +
        (normNegOne (E := E) : 𝔸f E) * star (residueOverN y)) ∈ Ô E ↔
      star (idem P) * t ∈ Ô E ∧ y₀ = y := by
  set η : 𝔸f E := ↑(normNegOne (E := E))
  have hη_norm : star η * η = -1 := star_normNegOne_mul_self
  have hη_mem : η ∈ Ô E := normNegOne_mem
  -- The map `w ↦ η w̄` preserves integrality in both directions.
  have h_twist (w : 𝔸f E) : η * star w ∈ Ô E ↔ w ∈ Ô E := by
    refine ⟨fun h ↦ ?_, fun h ↦ mul_mem hη_mem (star_mem_Ô h)⟩
    have h_inv : η * star (η * star w) = -w := by grind [star_mul', star_star]
    simpa only [h_inv, neg_mem_iff] using mul_mem hη_mem (star_mem_Ô h)
  -- It turns the left side into `z - y / N` at `P`.
  set z : 𝔸f E := η * ↑π⁻¹ * star t with hz
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : P → ZMod N, ∀ y : P → ZMod N,
      idem P * (z - residueOverN y) ∈ Ô E ↔ idem P * ((N : 𝔸f E) * z) ∈ Ô E ∧ y₀ = y :=
    hP.exists_sub_residueOverN_mem_iff z
  refine ⟨y₀, fun y ↦ ?_⟩
  have h_sub : η * star (star (idem P) * (star (↑π⁻¹ : 𝔸f E) * t + η * star (residueOverN y))) =
      idem P * (z - residueOverN y) := by
    simp only [hz, star_mul', star_add, star_star]
    grind
  -- `N z = η π̄ t̄`, and `π̄` is a unit at `P`.
  have h_mul : idem P * ((N : 𝔸f E) * z) = star (π : 𝔸f E) * (η * star (star (idem P) * t)) := by
    simp only [hz, hπ.natCast_eq_mul_star, star_mul', star_star]
    grind [π.mul_inv]
  have h_div : η * star (star (idem P) * t) =
      star ((1 - idem P) * (↑π⁻¹ : 𝔸f E)) * (idem P * ((N : 𝔸f E) * z)) := by
    simp only [h_mul, star_sub, star_one, star_mul', star_star]
    grind [idem_mul_star hπ.isConjDisjoint, star_mul_star_inv π]
  rw [← h_twist, h_sub, hy₀, ← h_twist (star (idem (P : Set (FinPlace E))) * t)]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h_div]
    exact mul_mem (star_mem_Ô hπ.one_sub_idem_mul_inv_mem) h
  · rw [h_mul]
    exact mul_mem hπ.star_mem_integralAdeles h

omit [Fintype X] [Fintype X'] [Fintype X''] [DecidableEq X] [DecidableEq X'] [DecidableEq X''] in
/-- The translation `n y = neighbourTranslation X X'' y` is supported at the places conjugate to
`P`: multiplication by `star (idem P)`, the idempotent `j̄` of these places, fixes it. -/
lemma star_idem_smul_neighbourTranslation [Fact N.Prime] (y : X' → P → ZMod N) :
    star (idem P : 𝔸f E) • neighbourTranslation X X'' y = neighbourTranslation X X'' y := by
  ext1 ⟨i, a⟩
  rcases i with (i | i) | (i | i) <;>
    simp [neighbourTranslation, mul_left_comm _ (normNegOne (E := E) : 𝔸f E),
      star_idem_mul_star_residueOverN (y a)]

end Unitary

omit [Fintype X] [Fintype X'] [Fintype X''] [DecidableEq X'] in
/-- Under `hπ`, the translations `n y = neighbourTranslation X X'' y` are supported above `N`:
multiplication by the idempotent `idem` of `P` and its conjugate places fixes them. -/
lemma idem_conjClosure_smul_neighbourTranslation {π : (𝔸f E)ˣ} [Fact N.Prime]
    (hπ : IsSplitSquarefree P (N : E) π) (y : X' → P → ZMod N) :
    (idem (P : Set (FinPlace E)).conjClosure : 𝔸f E) • neighbourTranslation X X'' y =
      neighbourTranslation X X'' y := by
  rw [← star_idem_smul_neighbourTranslation, smul_smul,
    idem_conjClosure_eq_add_star hπ.isConjDisjoint,
    add_mul, idem_mul_star hπ.isConjDisjoint, star_idem_mul_self, zero_add]

end

end New.Seesaw
end GRHReadable
end

section
-- module Solutions.GRHReadable.New.UpperBound.Seesaw.NeighbourVacuum
attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.LValueData.charV_hasWeight _root_.GRHReadable.New.LValueData.charW_hasWeight _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.Space.Splitting end GRHReadable.New.Space.Splitting
namespace GRHReadable.New.Weil end GRHReadable.New.Weil
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.New.stdLattice end GRHReadable.New.stdLattice
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# The vacuum of the neighbour lattice

The sum of the translates of the vacuum by the representatives of the neighbour lattice is computed
on the two edges of the pair. A representative is `neighbourTranslation X X'' y + t`, for residues
`y` and a vector `t` that vanishes above `N`. The translations by the `neighbourTranslation X X'' y`
add up to `doubleLiftGluing`, and they commute with the translations that vanish above `N`. So a
translate of the sum by such a vector is a sum of roots of unity times vectors `gluedTranslate`,
one for each class of the `t`. The result is
`isAdmissibleCombination_finHeisenbergOp_sum_neighbourCosetRep`.

Notions from other files:
* `PairIndex X X''`: the indices of a basis of `X⁻ ⊕ X''`, where each of the two definite spaces
  has a last basis vector.
* `neighbourTranslation X X'' y`: the matrix attached to residues `y` modulo `N` at the places of
  `P`, with `η ȳ / N` (`η` the unit of norm `-1`) in the row of the last basis vector of `X`,
  `-ȳ / N` in that of `X''`, and zero elsewhere. It is supported at the places conjugate to `P`.
* `vanishingAbove ι P`: the vectors that vanish at the places of `P` and their conjugates (for
  split `N`, the places above `N`).
* `AwayLatticeQuotient`, `neighbourCosetRep`: the classes, modulo the integral ones, of the
  elements of the neighbour lattice that vanish above `N`, and the sum
  `neighbourTranslation X X'' y + t` for a chosen representative `t` of such a class.
* `Z.finHeisenbergOp x`, `Z.vacElem`: the translation by a finite adelic vector `x` and the vacuum
  in the space `𝒮 Z`.
* `IsAdmissibleCombination v A n d p B z`: `z` is a finite combination of the `v x` with `x ∈ A`,
  whose coefficients times `d` are integral away from `n` and, if `p` holds, have absolute sum at
  most `B` under every automorphism of `ℂ`.
* `arrowTensor`: the map that joins data on `Hom(V, V')` and `Hom(V', V'')` to one datum on
  `Hom(V', V⁻ ⊕ V'')`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

namespace New.Seesaw

noncomputable section

open _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.Space _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Exchange _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.Weil _root_.Valued _root_.GRHReadable.New.Space.Splitting _root_.GRHReadable.New.stdLattice _root_.GRHReadable.TensorProduct _root_.TensorProduct

section Translations

variable {E X X' X'' : Type} [Field E] [CMType E] [WeilData E] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] {N : ℕ} {P : Finset (FinPlace E)}
  {π : (𝔸f E)ˣ} {β : Ô E} {δ : 𝔸f E} {κ : PairIndex X X'' → 𝔸f E}

/-! ### Translations above `N` and away from `N` -/

/-- Let `N = π π̄` with no place of `P` conjugate to one in `P` (`hπ`). A vector `x` fixed by
multiplication by the conjugate of `idem P` (the adele with component `1` on `P` and `0` elsewhere)
is supported at the places conjugate to `P`, so `x* x = 0`. Hence `semichar x`, an additive
character of a multiple of `x* x`, is `1`. -/
lemma semichar_eq_one_of_smul_eq (hπ : IsSplitSquarefree P (N : E) π) {ι : Type} [Fintype ι]
    {x : ι → 𝔸f E} (hx : star (idem P : 𝔸f E) • x = x) : semichar x = 1 := by
  apply semichar_eq_one_of_dotProduct_self_eq_zero
  rw [← hx, star_smul, star_star, smul_dotProduct, dotProduct_smul, smul_smul,
    idem_mul_star hπ.isConjDisjoint, zero_smul]

section Commute

variable [Fact N.Prime] {s : PairIndex X X'' × X' → ℤˣ} (Z : Space E (PairIndex X X'' × X') s)
  {x : PairIndex X X'' × X' → 𝔸f E}

omit [DecidableEq X] [DecidableEq X'] [DecidableEq X''] in
/-- Let `N = π π̄` with `π` a uniformiser at the places of `P`, none conjugate to another, and a
unit elsewhere (`hπ`). The matrix `neighbourTranslation X X'' y`, whose only nonzero rows are
multiples of `ȳ / N` at the two last basis vectors and which is supported at the places conjugate
to `P`, is orthogonal to every matrix `x` that vanishes at the places of `P` and their
conjugates. -/
lemma star_neighbourTranslation_dotProduct_eq_zero (hπ : IsSplitSquarefree P (N : E) π)
    (y : X' → P → ZMod N) (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) :
    star (neighbourTranslation X X'' y) ⬝ᵥ x = 0 := by
  rw [← idem_conjClosure_smul_neighbourTranslation hπ, star_smul, star_idem_conjClosure,
    smul_dotProduct,
    ← dotProduct_smul, mem_vanishingAbove.1 hx, dotProduct_zero]

/-- Let `N = π π̄` with `π` a uniformiser at the places of `P`, none conjugate to another, and a
unit elsewhere (`hπ`). The matrix `neighbourTranslation X X'' y`, made from residues `y` modulo
`N`, is supported at the conjugates of these places. So if `x` vanishes at the places of `P` and
their conjugates, the translation of `f ∈ 𝒮 Z` by `neighbourTranslation X X'' y + x` is the
product of the translations by the two summands. -/
lemma finHeisenbergOp_neighbourTranslation_add (hπ : IsSplitSquarefree P (N : E) π)
    (y : X' → P → ZMod N) (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) (f : 𝒮 Z) :
    Z.finHeisenbergOp (neighbourTranslation X X'' y + x) f =
      Z.finHeisenbergOp (neighbourTranslation X X'' y) (Z.finHeisenbergOp x f) := by
  rw [finHeisenbergOp_finHeisenbergOp, star_dotProduct,
    star_neighbourTranslation_dotProduct_eq_zero hπ y hx, star_zero, mul_zero,
    AddChar.map_zero_eq_one, one_smul]

/-- Let `N = π π̄` with `π` a uniformiser at the places of `P`, none conjugate to another, and a
unit elsewhere (`hπ`). The matrix `neighbourTranslation X X'' y`, made from residues `y` modulo
`N`, is supported at the conjugates of these places. So the translation of `𝒮 Z` by it commutes
with the translation by any `x` that vanishes at the places of `P` and their conjugates. -/
lemma finHeisenbergOp_comm_neighbourTranslation (hπ : IsSplitSquarefree P (N : E) π)
    (y : X' → P → ZMod N) (hx : x ∈ vanishingAbove (PairIndex X X'' × X') P) (f : 𝒮 Z) :
    Z.finHeisenbergOp x (Z.finHeisenbergOp (neighbourTranslation X X'' y) f) =
      Z.finHeisenbergOp (neighbourTranslation X X'' y) (Z.finHeisenbergOp x f) := by
  rw [finHeisenbergOp_comm, star_neighbourTranslation_dotProduct_eq_zero hπ y hx,
    AddChar.map_zero_eq_one, one_smul]

end Commute

end Translations

/-! ### The two edges of the pair -/

/-! ### The sum over the neighbour lattice -/

end

end New.Seesaw
end GRHReadable
end


